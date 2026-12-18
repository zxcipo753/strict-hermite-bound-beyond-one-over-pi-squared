#!/usr/bin/env python3
"""Offline checks for the sphere packing preprint. Python 3.8+.

The default includes Decimal regressions and binary64 diagnostics.
Use --mpmath for a 30-point subset of the 231 strip samples and --arb for
selected 300-bit ball checks. Working precision is not certified accuracy.
"""

import argparse
import cmath
import math
from collections import Counter
from decimal import Decimal, localcontext
from functools import lru_cache
from itertools import product
from math import cos, exp, fsum, log, pi, sin, sqrt, tanh


T = pi / 2
P_CRIT = 1 / T
SIGMA = 0.1
ARC = (2.5, 3.0)
LATTICES = {
    "Z7": (7, 1, 1, 1, 14),
    "A2": (2, 3, 2, 3, 6),
    "D4": (4, 4, 2, 2, 24),
    "E8": (8, 1, 2, 1, 240),
    "Leech": (24, 1, 4, 1, 196560),
}
BALL = None
CHECKS = Counter()


def require(condition, label, *details):
    if not condition:
        raise AssertionError((label, *details))
    CHECKS[label] += 1


def close(actual, expected, label, tol=3e-11):
    error = abs(actual - expected) / max(1, abs(actual), abs(expected))
    require(error < tol, label, actual, expected, error)
    return error


def relative_match(actual, expected, label, tol):
    require(abs(expected) > 0, "nonzero relative reference", label, expected)
    error = abs(actual - expected) / abs(expected)
    require(error < tol, label, actual, expected, error)
    return float(error.upper() if BALL and isinstance(error, BALL.arb) else error)


def bisect(function, lower, upper):
    require(function(lower) <= 0 <= function(upper), "bracket", lower, upper)
    for _ in range(65):
        middle = (lower + upper) / 2
        if function(middle) < 0:
            lower = middle
        else:
            upper = middle
    return (lower + upper) / 2


@lru_cache(None)
def gauss(order):
    nodes = []
    for index in range(order):
        root = cos(pi * (index + 0.75) / (order + 0.5))
        for _ in range(15):
            previous, value = 0, 1
            for degree in range(1, order + 1):
                previous, value = value, ((2 * degree - 1) * root * value
                                          - (degree - 1) * previous) / degree
            slope = order * (previous - root * value) / (1 - root**2)
            if abs(value / slope) < 2e-16:
                break
            root -= value / slope
        nodes.append((root, 2 / ((1 - root**2) * slope**2)))
    return nodes


def integrate(function, lower, upper, panels=1, order=20):
    half = (upper - lower) / (2 * panels)
    values = [weight * function(lower + half * (2 * panel + 1 + node))
              for panel in range(panels) for node, weight in gauss(order)]
    if any(isinstance(value, complex) for value in values):
        return half * complex(fsum(value.real for value in values),
                              fsum(value.imag for value in values))
    return half * fsum(values)


def constants():
    def stationarity(angle):
        return sin(angle) * (1 + 1 / cos(angle)) - 2 * math.atanh(sin(angle))

    def kl_log_density(angle):
        ratio = (1 - sin(angle)) / (2 * sin(angle))
        entropy = (1 + ratio) * math.log2(1 + ratio) - ratio * math.log2(ratio)
        return math.log2(sin(angle / 2)) + entropy

    angle = bisect(stationarity, pi / 3, 1.56)
    kl = -kl_log_density(angle)
    endpoint = P_CRIT / (2 * pi)
    rate = -math.log2(2 * pi * math.e * endpoint / 4) / 2
    close(kl, 0.599055766860311, "KL variational value", 2e-14)
    close(rate, 0.604400544291678, "(48) exponent", 2e-14)
    close(endpoint, pi**-2, "(46) endpoint", 1e-15)
    require(0 < kl < rate and -kl < kl_log_density(angle + .001), "KL comparison")
    if BALL:
        circle = BALL.arb.pi()

        def derivative_sign(point):
            sine = point.sin()
            return sine * (1 + 1 / point.cos()) - ((1 + sine) / (1 - sine)).log()

        lower, upper = real('1.099512400201482'), real('1.099512400201484')
        require(derivative_sign(lower) < 0 < derivative_sign(upper), "KL stationary point bracket")
        enclosure = lower.union(upper)
        sine = enclosure.sin()
        ratio = (1 - sine) / (2 * sine)
        kl_ball = (ratio * ratio.log() - (1 + ratio) * (1 + ratio).log()
                   - (enclosure / 2).sin().log()) / real(2).log()
        rate_ball = ((2 * circle).log() - 1) / (2 * real(2).log())
        require(real('.599055766860') < kl_ball < real('.599055766861') < real('.604400544291')
                < rate_ball < real('.604400544292'), "KL and proposed exponent intervals")
    for dimension in (2, 7, 24, 101, 10000, 10000000):
        mass = dimension / 2
        log_volume = mass * log(pi) - math.lgamma(mass + 1)
        density, distance = 1.37, 0.92
        log_pack = log(density) + log_volume + dimension * log(distance / 2)
        hermite = distance**2 * density**(1 / mass) / dimension
        close(exp(log_pack / mass), dimension * exp(log_volume / mass) * hermite / 4,
              "ball volume / packing radius")
    close(dimension * exp(log_volume / mass), 2 * pi * math.e, "Stirling", 2e-6)
    print(f"KL angle={angle:.12f}  KL={kl:.12f}  exponent={rate:.12f}  "
          f"gain={rate-kl:.12f}  non-strict endpoint={endpoint:.12f}")


def fourier_and_periodic():
    def transform(precision, frequency, shift=0, modulation=0):
        def integrand(point):
            return cmath.exp(-pi * precision * (point + shift)**2
                             - 2j * pi * (frequency * point + modulation * (point + shift)))
        return integrate(integrand, -10, 10, 40)

    for precision in (0.4, 0.37 + 0.997j, 1.3 - 0.7j):
        frequencies = (.171, -.263, .126, .082, -.15, .201, .03)
        direct = math.prod(transform(precision, freq) for freq in frequencies)
        predicted = cmath.exp(-3.5 * cmath.log(precision)
                              - pi * sum(freq**2 for freq in frequencies) / precision)
        close(direct, predicted, "(1) odd dimension FT", 2e-13)
    for vector in (-1.73, .91):
        freq, modulation = .343, .81 * vector
        direct = transform(.74, freq, vector / 2, modulation)
        predicted = cmath.exp(1j * pi * freq * vector - pi * (freq + modulation)**2 / .74)
        close(direct, predicted / sqrt(.74), "shifted modulated FT", 2e-13)

    width, shear, height = 1.4, .21, 1.18
    area = width * height
    sites = [0j, .28 + .36j, .7 - .21j]
    indices = list(product(range(-11, 12), repeat=2))
    primal = [complex(width * row + shear * col, height * col) for row, col in indices]
    dual = [complex(row / width, (col - shear * row / width) / height) for row, col in indices]
    weights = [abs(sum(cmath.exp(2j * pi * (freq.conjugate() * site).real)
                       for site in sites))**2 / (len(sites) * area) for freq in dual]
    close(weights[dual.index(0)], len(sites) / area, "(4) zero atom")
    require(min(weights) >= 0, "nonnegative structure factors")
    for precision in (.47 + .89j, 1.1, .8 - .7j):
        direct = sum(cmath.exp(-pi * precision * abs(point + left - right)**2)
                     for point in primal for left in sites for right in sites) / len(sites)
        reciprocal = sum(weight * cmath.exp(-pi * abs(freq)**2 / precision)
                         for weight, freq in zip(weights, dual)) / precision
        close(direct, reciprocal, "periodic Poisson", 2e-13)

    mass, gap, slow, fast = 3.5, .52, .25, 12
    lower, upper = exp(-mass * (fast - slow) * gap), (slow / fast)**mass
    factor = sqrt(lower * upper)
    require(lower < factor < upper, "(50) dual cone witness")
    for position in (0, gap, gap + .01, 1, 12, 40):
        radial = exp(-mass * (fast - slow) * position) - factor
        spectral = fast**-mass - factor * slow**-mass * exp(-mass * (1 / slow - 1 / fast) * position)
        require(spectral >= fast**-mass - factor * slow**-mass > 0, "strict Fourier sign")
        if position >= gap:
            require(radial <= lower - factor < 0, "strict radial sign")
    for freq in (0, .04, .12):
        ft = transform(fast, freq) ** 7 - factor * transform(slow, freq) ** 7
        predicted = (fast**-mass * exp(-7 * pi * freq**2 / fast)
                     - factor * slow**-mass * exp(-7 * pi * freq**2 / slow))
        close(ft, predicted, "two Gaussian transform", 2e-14)
    print("Fourier quadrature, skew periodic Poisson and radial LP signs: OK")


def split_contraction():
    spacing, real, imag, delta, coarse = sqrt(1.25), .39, .791, .04, 1.05
    scale, fine, mass = real / 2, 1 / (2 * real), .5
    gap = pi * spacing**2 / mass
    indices = range(-22, 23)

    def dual(precision, shift=0):
        return fsum(exp(-pi * precision * (index / spacing - shift)**2)
                    for index in indices) / spacing

    require(fsum(exp(-pi * index**2) for index in indices) < spacing, "scaled Z normalization")
    groups = [0., 0., 0.]
    near = set()
    signed = 0.
    for row, col in product(indices, repeat=2):
        point, freq = row * spacing, col / spacing
        separation = abs(freq - imag * point)
        term = scale**mass / spacing * exp(-pi * (scale * point**2 + fine * separation**2))
        signed += (-1)**(row * col) * term
        if row == 0:
            groups[0] += term
        elif separation < delta * spacing:
            require(col not in near and abs(freq) < (imag + delta) * abs(point), "(55) injection")
            near.add(col)
            groups[1] += term
        else:
            groups[2] += term
    close(groups[0], scale**mass * dual(fine), "(54) zero group")
    bound = scale**mass * dual(scale / (imag + delta)**2)
    require(0 < groups[1] < bound <= scale**mass + (imag + delta)**(2 * mass), "(55) near")
    for shift in (.13, .37, .79):
        require(dual(coarse, shift) < dual(coarse), "(56) shifted maximum")
    far = (1 + scale**mass) * dual(coarse) * exp(-mass * gap * (fine - coarse) * delta**2)
    require(0 < groups[2] < far, "(57) far")
    original = sum(cmath.exp(-pi * complex(real, imag) * (index * spacing)**2) for index in indices)
    close(signed, real**(2 * mass) * abs(original)**2, "(53) direct nonunit signed")
    require(signed < sum(groups), "unsigned negative control")


@lru_cache(None)
def golay():
    polynomial = sum(1 << bit for bit in (0, 1, 5, 6, 7, 9, 11))
    basis = [(polynomial << bit) | (1 << 23) for bit in range(12)]
    require(all(bin(first & second).count('1') % 2 == 0
                for first, second in product(basis, repeat=2)), "Golay orthogonal")
    code = [0]
    for generator in basis:
        code.extend([word ^ generator for word in code])
    weights = [bin(word).count('1') for word in code]
    require(len(set(code)) == 4096 and Counter(weights) == {0: 1, 8: 759, 12: 2576, 16: 759, 24: 1},
            "Golay dimension and enumerator")
    histogram = [0] * 25**3
    offsets = [25 * weight for weight in weights]
    for first, weight in enumerate(weights):
        base = 625 * weight
        for second, offset in enumerate(offsets):
            histogram[base + offset + weights[first ^ second]] += 1
    counts = {}
    for index, count in enumerate(histogram):
        if count:
            first, second, distance = index // 625, index // 25 % 25, index % 25
            common = (first + second - distance) // 2
            key = (24 - first - second + common, second - common, first - common, common)
            require(common % 2 == 0 and min(key) >= 0, "Golay joint counts")
            counts[key] = count
    require(sum(counts.values()) == 4096**2, "Golay pair total")
    return counts


def first_shells():
    def jacobi(multiplier=1, shift=0, alternating=False):
        terms = Counter()
        for index in range(-3, 4):
            power = multiplier * (2 * index + shift)**2
            if power <= 16:
                terms[power] += -1 if alternating and index % 2 else 1
        return terms

    def multiply(*polynomials):
        result = {0: 1}
        for polynomial in polynomials:
            combined = Counter()
            for degree, value in result.items():
                for power, coeff in polynomial.items():
                    if degree + power <= 16:
                        combined[degree + power] += value * coeff
            result = combined
        return result

    def combine(terms, denominator=1):
        result = Counter()
        for scalar, polynomial in terms:
            for degree, value in polynomial.items():
                result[degree] += scalar * value
        require(all(value % denominator == 0 for value in result.values()), "integral shells")
        return {degree: value // denominator for degree, value in result.items() if value}

    plain, half, odd = jacobi(), jacobi(shift=1), jacobi(alternating=True)
    eighth = combine([(1, multiply(*([poly] * 8))) for poly in (plain, half, odd)], 2)
    polynomials = {
        "Z7": multiply(*([plain] * 7)),
        "A2": combine([(1, multiply(jacobi(2, shift), jacobi(6, shift))) for shift in (0, 1)]),
        "D4": combine([(1, multiply(*([poly] * 4))) for poly in (plain, odd)], 2),
        "E8": eighth,
        "Leech": combine([(256, multiply(eighth, eighth, eighth)),
                          (-720, multiply(*([plain, half, odd] * 8)))], 256),
    }
    for name, polynomial in polynomials.items():
        dimension, determinant, norm, duality, kissing = LATTICES[name]
        first = min(degree for degree, value in polynomial.items() if degree and value)
        require(polynomial[0] == 1 and first == 4 * norm and polynomial[first] == kissing,
                "minimum and kissing number", name)
        require(determinant**2 == duality**dimension, "dual scale vs covolume", name)
        close(norm / duality, {"Z7": 1, "A2": 2/3, "D4": 1, "E8": 2, "Leech": 4}[name],
              "dual minimum")
        close(2 * pi * norm / dimension, pi * {"Z7": 2/7, "A2": 2, "D4": 1, "E8": .5,
                                               "Leech": 1/3}[name], "raw q")
    require(4 * math.comb(24, 2) + 759 * 128 + 4096 * 24 == 196560, "Leech coset shell")
    enumerator = Counter()
    for (_, right_only, _, both), count in golay().items():
        enumerator[right_only + both] += count
    for variable in range(25):
        plain_sq, half_sq, odd_sq = 1 + variable**2, 2 * variable, 1 - variable**2
        eighth = (plain_sq**4 + half_sq**4 + odd_sq**4) // 2
        twice_cosets = (sum(count * variable**weight for weight, count in enumerator.items()) // 4096
                        + (1 - variable**4)**6 + half_sq**6 * (plain_sq**6 - odd_sq**6))
        require(128 * twice_cosets == 256 * eighth**3 - 720 * (plain_sq * half_sq * odd_sq)**4,
                "Leech degree-24 polynomial identity")


def real(value):
    return BALL.arb(str(value)) if BALL else float(value)


def root(value):
    return value.sqrt() if BALL or isinstance(value, Decimal) else sqrt(value)


def exponential(value):
    if BALL or isinstance(value, Decimal):
        return value.exp()
    return cmath.exp(value) if isinstance(value, complex) else exp(value)


def half_power(value, dimension):
    result = value**(dimension // 2)
    if dimension % 2:
        result *= cmath.sqrt(value) if isinstance(value, complex) else root(value)
    return result


def enclosed(total, radius):
    if not BALL:
        return total
    padding = BALL.arb(0, radius.abs_upper())
    return total + BALL.acb(padding, padding)


def finite_match(first, second, label):
    if not BALL:
        return close(first, second, label, 3e-9)
    difference = first - second
    error = abs(difference).upper() / (1 + abs(second))
    require(difference.contains(0) and error < real('1e-35'), label, difference, error)
    return float(error)


def theta(name, argument):
    circle = BALL.arb.pi() if BALL else decimal_pi() if isinstance(argument, Decimal) else pi
    cutoff = 32

    def jacobi(multiplier=1, shift=0, alternating=False):
        precision = circle * multiplier * argument
        total = 0
        for index in range(-cutoff, cutoff + 1):
            sign = -1 if alternating and index % 2 else 1
            total += sign * exponential(-precision * (2 * index + shift)**2 / 4)
        if not BALL:
            return total
        decay = precision.real
        tail = 2 * exponential(-decay * cutoff**2) / (1 - exponential(-decay * (2 * cutoff + 1)))
        return enclosed(total, tail)

    if name == 'A2':
        return sum(jacobi(2, shift) * jacobi(6, shift) for shift in (0, 1))
    plain = jacobi()
    if name == 'Z7':
        return plain**7
    alternating = jacobi(alternating=True)
    if name == 'D4':
        return (plain**4 + alternating**4) / 2
    half = jacobi(shift=1)
    eighth = (plain**8 + alternating**8 + half**8) / 2
    if name == 'E8':
        return eighth
    return eighth**3 - 720 * (plain * half * alternating / 2)**8


def mixed(name, damping, frequency):
    """Evaluate the parity sum without calling theta. Shifts are in quarters."""
    circle = BALL.arb.pi() if BALL else pi
    unit = BALL.acb(0, 1) if BALL else 1j
    cutoff = 32
    phases = [exponential(unit * circle * index / 16) for index in range(32)]

    @lru_cache(None)
    def blocks(square, pairing, left, right):
        alpha, beta = root(real(square)), pairing / root(real(square))
        decay = circle * damping * min(square, beta**2) / (2 * (1 + damping**2 + frequency**2))
        threshold = damping / (2 * (1 + damping**2 + frequency**2))
        diagonal = (damping**2 + frequency**2) / (2 * damping)
        require(diagonal > threshold and (diagonal - threshold) * (1 / (2 * damping) - threshold)
                > (frequency / (2 * damping))**2, "(86) quadratic minorant")
        dimension, determinant, *_ = LATTICES[name]
        weight = {'Z7': 1, 'A2': 4, 'D4': 2, 'E8': 4, 'Leech': 4 * 4096**2}[name]
        common = circle * damping * (real(2) / 3 if name == 'A2' else real(square))
        common /= 2 * (1 + damping**2 + frequency**2)
        envelope = 1 + root(circle / common)
        if BALL:
            tail = (4 * (1 + root(circle / decay)) * exponential(-decay * cutoff**2)
                    / (1 - exponential(-decay * (2 * cutoff + 1))))
            aggregate = (4 * weight * dimension * envelope**(2 * dimension - 1)
                         * exponential(-common * cutoff**2) / (1 - exponential(-common * (2 * cutoff + 1)))
                         / (root(real(determinant)) * half_power(2 * damping, dimension)))
            require(0 < aggregate < real('1e-40'), "(87) propagated truncation", name, aggregate)
        else:
            tail = None
            log_tail = (log(4 * weight * dimension) + (2 * dimension - 1) * log(envelope)
                        - common * cutoff**2 - log(-math.expm1(-common * (2 * cutoff + 1)))
                        - (log(determinant) + dimension * log(2 * damping)) / 2)
            require(math.isfinite(log_tail) and log_tail < log(1e-40),
                    "(87) log truncation estimate", name, log_tail)
        sums = [0] * 4
        indices = range(-cutoff, cutoff + 1)
        second = [(col, beta * (4 * col + right) / 4) for col in indices]
        for row in indices:
            point = alpha * (4 * row + left) / 4
            displacement = frequency * point
            base = -circle * damping * point**2 / 2
            for col, dual in second:
                phase = phases[pairing * (4 * row + left) * (4 * col + right) % 32]
                residual = dual - displacement
                sums[2 * (row % 2) + col % 2] += phase * exponential(
                    base - circle * residual * residual / (2 * damping))
        return [enclosed(sum((-1 if (row * first + col * second_bit) % 2 else 1)
                             * sums[2 * row + col] for row, col in product(range(2), repeat=2)), tail)
                for first, second_bit in product(range(2), repeat=2)]

    if name == 'Z7':
        return blocks(1, 1, 0, 0)[0]**7
    if name == 'A2':
        return sum(blocks(2, 2, left, right)[0] * blocks(6, 2, left, right)[0]
                   for left, right in product((0, 2), repeat=2))
    if name == 'D4':
        return sum(blocks(1, 1, 0, shift)[index]**4
                   for shift, index in product((0, 2), repeat=2)) / 2
    if name == 'E8':
        return sum(value**8 for left, right in product((0, 2), repeat=2)
                   for value in blocks(1, 1, left, right)) / 4
    total = 0
    for left, right, first, second in product(range(2), repeat=4):
        factors = [blocks(2, 2, left + row, right + col)[2 * first + second]
                   for row, col in product((0, 2), repeat=2)]
        sign = (-1)**(first * left + second * right)
        for powers, count in golay().items():
            total += sign * count * math.prod(factor**power for factor, power in zip(factors, powers)
                                              if power)
    return total / 4


def scaling_tests(name):
    """Keep both subtractions and the dilation in the same high-precision arithmetic."""
    dimension, determinant, norm, duality, _ = LATTICES[name]
    with localcontext() as context:
        context.prec = 60
        number = real if BALL else Decimal
        circle = BALL.arb.pi() if BALL else decimal_pi()
        volume = root(number(determinant))
        gap = 2 * circle * norm / dimension
        at_one = theta(name, number(1)).real
        factor = exponential((gap - 1) * dimension / 2) / half_power(gap, dimension) if gap < 1 else 1
        upper = max(at_one, (at_one - 1) * factor)
        dilation = upper**(number(2) / dimension)

        def dual(precision):
            return theta(name, precision / (duality * dilation)).real / (volume * upper)

        relative_errors = []
        for parameter in map(number, ('.21', '.6', '1', '1.8', '3')):
            power = half_power(parameter, dimension)
            envelope = power * (theta(name, dilation * parameter).real - 1)
            reciprocal = dual(1 / parameter) - power
            product_gap = gap * dilation * parameter
            limit = (half_power(product_gap, dimension) * exponential((1 - product_gap) * dimension / 2)
                     if product_gap > 1 else 1)
            require(0 <= envelope < limit and 0 <= reciprocal < limit,
                    "(7),(9) scaled gap", name, parameter, envelope, reciprocal, limit)
            require(0 <= dual(parameter) < 1 + 1 / power, "(7) dual", name, parameter)
            if BALL:
                finite_match(envelope, reciprocal, "(5) dilation enclosure")
            relative_errors.append(relative_match(reciprocal, envelope, "(5) relative dilation", number('1e-35')))
            if name == 'Leech' and parameter == 3:
                shell = exponential(-2 * circle * dilation * parameter)
                first_two = power * shell**2 * (196560 + 16773120 * shell)
                error = relative_match(first_two, envelope, "Leech two shells", number('2e-14'))
                print(f"Leech t=3: R={float(envelope):.15e}, two-shell relative error={error:.2e}")
        print(f"{name:5}  max relative dilation discrepancy={max(relative_errors):.2e}")
        return (dilation, upper) if BALL else (float(dilation), float(upper))


def benchmarks():
    circle = BALL.arb.pi() if BALL else pi
    unit = BALL.acb(0, 1) if BALL else 1j
    arcs = []
    for height in (2.5, 2.75, 3):
        argument = circle * real(height) / 2
        frequency = argument.tanh() if BALL else tanh(argument)
        arcs.append((frequency / real(height), frequency))
    for name, (dimension, determinant, norm, duality, _) in LATTICES.items():
        volume = root(real(determinant))
        errors = []
        for damping, frequency in ((.4, 0), (.4, 1), (.37, .997), (1, .35), (1.3, -.7)):
            argument = real(damping) + unit * real(frequency)
            direct = theta(name, argument)
            reciprocal = theta(name, 1 / (duality * argument)) / (volume * half_power(argument, dimension))
            errors.append(finite_match(direct, reciprocal, "(85) " + name))
            if determinant != 1 and not frequency:
                require(abs(direct - determinant * reciprocal) > real(.1), "wrong covolume rejected")
        unsigned = (theta(name, real(.2)) * theta(name, real(.8))).real
        for damping, frequency in [(real(.4), real(0)), (real(.4), real(1)), arcs[1]]:
            direct = theta(name, damping + unit * frequency)
            paired = mixed(name, damping, frequency) / (volume * half_power(2 * damping, dimension))
            errors.append(finite_match(paired, abs(direct)**2, "(53) " + name))
            if frequency == 0 or frequency == 1:
                require(abs(direct)**2 < unsigned, "strict odd-pair gap " + name)
            if frequency == 1:
                if name == 'Z7':
                    decay = circle * damping
                    alt = sum((-1 if index % 2 else 1) * exponential(-decay * index**2)
                              for index in range(-32, 33))
                    expected = enclosed(alt, 2 * exponential(-decay * 32**2) / (1 - exponential(-decay)))**7
                else:
                    expected = theta(name, damping)
                errors.append(finite_match(direct, expected, "b=1 parity"))
        dilation, upper = scaling_tests(name)

        def primal(precision):
            return theta(name, dilation * precision)

        def dual(precision):
            return theta(name, precision / (duality * dilation)).real / (volume * upper)

        for damping, frequency in arcs:
            scale, fine = damping / 2, 1 / (2 * damping)
            for delta, coarse in [((1 - frequency) / 3, (1 + fine) / 2), (real('1e-5'), real('1.05'))]:
                require(0 < damping < real(.4) and real(.999) < frequency < 1 and 1 < coarse < fine
                        and 2 * delta < frequency and frequency + delta < 1, "arc margins")
                power = half_power(scale, dimension)
                direct = damping**dimension * abs(primal(damping + unit * frequency))**2
                far = exponential(-circle * norm * dilation * (fine - coarse) * delta**2)
                upper_bound = (power * dual(fine) + power + (frequency + delta)**dimension
                               + (1 + power) * dual(coarse) * far)
                require(direct < upper_bound, "(58) scaled contraction", name, direct, upper_bound)
        print(f"{name:5}  Poisson, signed, parity, contraction: OK  "
              f"max scaled {'ball bound' if BALL else 'error'}={max(errors):.2e}")


def strip(point):
    if point == 0:
        return P_CRIT
    if point == 1:
        return T
    if point.real > .5:
        return point * cmath.tan(T * (1 - point)) / (1 - point)
    return point / ((1 - point) * cmath.tan(T * point))


def log_derivative(point):
    offset = 1 - point if point.real > .5 else point
    if abs(offset) < .01:
        square = (pi * offset)**2
        correction = pi**2 * offset * (1/6 + square * (7/360 + square * (31/15120 + square * 127/604800)))
        return 1 / (1 - offset) - correction
    return 1 / offset + 1 / (1 - offset) - pi / cmath.sin(pi * offset)


@lru_cache(None)
def decimal_pi():
    with localcontext() as context:
        context.prec = 120

        def arctangent_reciprocal(divisor):
            term = Decimal(1) / divisor
            total = term
            for index in range(1, context.prec):
                term /= -(divisor**2)
                total += term / (2 * index + 1)
            return total

        return 16 * arctangent_reciprocal(5) - 4 * arctangent_reciprocal(239)


def decimal_regression():
    """Integrate the regular series of ell' on [0,1/2] and reflect the other half."""
    with localcontext() as context:
        context.prec = 120
        circle = decimal_pi()
        height = Decimal('0.01')
        sinc, inverse = [Decimal(1)], [Decimal(1)]
        endpoint = Decimal(2).ln()
        change = Decimal(0)
        for index in range(1, 221):
            degree = 2 * index
            sinc.append(-sinc[-1] * circle**2 / (degree * (degree + 1)))
            coefficient = -sum(sinc[term] * inverse[index - term] for term in range(1, index + 1))
            inverse.append(coefficient)
            endpoint -= coefficient / (degree * 2**degree)
            change += coefficient * (-height**2)**index / degree

        exponential = (circle * height).exp()
        boundary = (exponential - 1) / ((exponential + 1) * height)
        ratio = 2 * boundary / circle
        drop = (endpoint - 1) - (endpoint + change - ratio)
        error = abs(endpoint - (circle / 2).ln())
        tolerance = Decimal('1e-110')
        require(error < tolerance, 'reflected D(1)', error)
        require(abs(endpoint + change - boundary.ln()) < tolerance, 'reflected right boundary')
        require(abs(drop - (ratio - 1 - ratio.ln())) < tolerance, 'endpoint drop identity')
        require(Decimal('3.3817779832716e-9') < drop < Decimal('3.3817779832717e-9'),
                'positive endpoint drop', drop)
        print(f'Section 19, {context.prec} digits: D(1)={endpoint:.32f}, error={error:.2E}, '
              f'drop={drop:.18E}')


def precision_grid(mp):
    """Use direct quadrature on a 5 by 6 subset of the 21 by 11 strip grid."""
    with mp.workdps(110):
        half_pi = mp.pi / 2
        critical = 1 / half_pi
        tolerance = mp.mpf('1e-95')

        def match(first, second, label):
            require(abs(first - second) < tolerance, label, first, second)

        def image(point):
            if point == 0:
                return critical
            if point == 1:
                return half_pi
            if mp.re(point) > .5:
                return point * mp.tan(half_pi * (1 - point)) / (1 - point)
            return point * mp.cot(half_pi * point) / (1 - point)

        def ellprime(point):
            offset = 1 - point if mp.re(point) > .5 else point
            if abs(offset) < mp.mpf('1e-15'):
                square = (mp.pi * offset)**2
                series = 1 + square * (7 + square * (31 + square * 127 / 40) / 42) / 60
                return 1 / (1 - offset) - mp.pi**2 * offset * series / 6
            return 1 / offset + 1 / (1 - offset) - mp.pi / mp.sinpi(offset)

        @lru_cache(None)
        def integral(point):
            return mp.quad(lambda fraction: point**2 * fraction * ellprime(fraction * point),
                           [0, mp.mpf('0.5'), 1])

        def level(position):
            return position / image(position)

        step = mp.mpf('1e-50')
        match(2 * image(step) - image(2 * step), image(0), 'Z(0) interior limit')
        match(2 * image(1 - step) - image(1 - 2 * step), image(1), 'Z(1) interior limit')
        match(integral(1), mp.log(half_pi), 'D(1) quadrature')
        for position in map(mp.mpf, ('0', '.1', '.5', '.9', '1')):
            for height in map(mp.mpf, ('.01', '.1', '.5', '1', '2.75', '5')):
                point = position + mp.j * height
                value, phase = image(point), integral(point)
                match(value * image(1 - point), 1, 'high-precision reciprocity')
                match(phase - integral(1 - point), mp.log(value), 'high-precision reflection')
                derivative = value * ellprime(point)
                require(derivative.real > 0 and derivative.imag > 0, 'high-precision derivative')
                drop = integral(position) - position - mp.re(phase - level(position) * value)
                require(drop > 0, 'high-precision vertical drop', point, drop)
                if position == 0:
                    match(phase.real, -mp.log1p(height**2) / 2, 'left boundary')
                if position == 1:
                    boundary = mp.tanh(half_pi * height) / height
                    match(phase.real, mp.log(boundary), 'right boundary')
                    ratio = boundary / half_pi
                    match(drop, ratio - 1 - mp.log(ratio), 'quartic endpoint drop')
        for power in range(2, 10):
            gap = mp.mpf(10)**-power
            target = critical - gap
            lower, upper = mp.mpf(0), mp.mpf(1)
            for _ in range(mp.prec):
                middle = (lower + upper) / 2
                if level(middle) < target:
                    lower = middle
                else:
                    upper = middle
            position = (lower + upper) / 2
            match(level(position), target, 'high-precision saddle')
            difference = position - integral(position) - 1 - mp.log(target)
            require(difference > 0, 'high-precision tangency', target)
        print(f'Section 19, mpmath {mp.dps} working digits: 30/231 strip points; '
              '8 tangency inversions and signs OK')


def strip_prime(point):
    return strip(point) * log_derivative(point)


@lru_cache(32768)
def primitive(point):
    return point**2 * integrate(lambda fraction: fraction * log_derivative(fraction * point),
                                0, 1, 1 + int(abs(point) / 1.5))


def energy(point):
    if point == 1:
        return P_CRIT
    if point.real > .5:
        return (1 - point) / cmath.tan(T * (1 - point))
    return (1 - point) * cmath.tan(T * point)


def energy_prime(point):
    return (1 - point * log_derivative(point)) / strip(point)


def saddle(level):
    if level in (0, P_CRIT):
        return float(level == P_CRIT)
    return bisect(lambda point: energy(point).real - level, 0, 1)


def rate(level):
    position = saddle(level)
    return position - primitive(position).real


def excess(position):
    return integrate(lambda point: (1 - point) * (energy_prime(point) / energy(point)).real,
                     position, 1)


def window(point):
    return cmath.exp(point**2)


def vertical(position, function, panels=28):
    breaks = (0, 2, 2.5, 2.65, 2.71, 2.735, 2.75, 2.765, 2.79, 2.85, 3, 3.5, 9)
    return fsum(integrate(lambda height: function(position + 1j * height).real, left, right,
                          math.ceil((right - left) * panels / 9), 16)
                for left, right in zip(breaks, breaks[1:])) / pi


def boundary_delta(height):
    argument = T * height
    if abs(argument) < .02:
        square = argument**2
        return square * (-1/3 + square * (2/15 + square * (-17/315 + square * 62/2835)))
    return tanh(argument) / argument - 1


def boundary_drop(height):
    delta = boundary_delta(height)
    if abs(delta) < .001:
        return fsum((-delta)**degree / degree for degree in range(2, 8))
    return delta - math.log1p(delta)


def strip_geometry():
    close(primitive(0), 0, "D(0)")
    close(primitive(1), log(T), "D(1)")
    witness = 1 + .01j
    direct = primitive(1).real - 1 - (primitive(witness) - P_CRIT * strip(witness)).real
    drop, tiny = boundary_drop(.01), boundary_drop(1e-4)
    close(direct, drop, "section 19 cancellation regression", 3e-15)
    relative_match(drop, 3.381777983271616670e-9, "section 19 rate series", 2e-14)
    relative_match(tiny, 3.38226005713e-17, "tiny positive drop", 3e-12)
    print(f"Section 19: D(1)={primitive(1).real:.15f}, drops at y=.01, .0001: {drop:.12g}, {tiny:.12g}")
    close(rate(0), 0, "B(0)")
    close(rate(P_CRIT), 1 + log(P_CRIT), "B(p)")
    for position in [index / 20 for index in range(21)]:
        level = energy(position).real
        close(saddle(level), position, "inverse P")
        close(level * strip(position) - primitive(position), rate(level), "(23) B")
        require(energy_prime(position).real > 0 if position < 1 else energy_prime(position) == 0,
                "P monotonicity and turning point")
        if 0 < position < 1:
            close((rate(level + 1e-6) - rate(level - 1e-6)) / 2e-6, strip(position), "(24) B'", 2e-8)
        for height in (.003, .01, .05, .1, .5, 1, 1.33, 2.5, 2.75, 3, 5):
            point = position + 1j * height
            value, derivative = strip(point), strip_prime(point)
            close(value * strip(1 - point), 1, "(12) reciprocity")
            close(primitive(point) - primitive(1 - point), cmath.log(value), "(14) primitive")
            close((strip(point + 1e-5) - strip(point - 1e-5)) / 2e-5, derivative, "strip derivative", 1e-8)
            close(energy(point) * value, point, "(21) PZ")
            require(value.real > 0 and derivative.real > 0 and derivative.imag > 0, "(18)-(19) derivative signs")
            difference = energy(point) - level
            slope = (difference * derivative).imag
            require(difference.real > 0 and slope > 0, "(26) vertical derivative")
            decrease = (boundary_drop(height) if position == 1 else
                        primitive(position).real - position - (primitive(point) - level * value).real)
            require(decrease > 0, "(26) strict vertical drop", point)
            if position < 1 and height <= 1:
                require(min(slope, difference.imag) > .01 * (1 - position) * height, "(78)-(79)")
            boundary = tanh(T * height) / height
            if position == 1:
                close(value, boundary * point, "(15) right Z")
                close(primitive(point).real, log(boundary), "(17) right D")
            if position == 0:
                close(value, (1 + point) / (boundary * (1 + height**2)), "(16) left Z")
                close(primitive(point).real, -math.log1p(height**2) / 2, "(17) left D")
    for position in (-.01, 0, .5, 1, 1.01):
        for height in (0, .1, 1, 5, 50, 500):
            point = position + 1j * height
            require(strip(point).real > 0, "(20) enlarged strip")
            if height >= 50:
                close(strip(point), 1j * (1 + 1 / (point - 1)), "(20) expansion")
    coefficient = 2 * sqrt(3 / T) / (3 * P_CRIT)
    for power in range(2, 10):
        gap = 10.**-power
        level = P_CRIT - gap
        position = saddle(level)
        if gap < 1e-5:
            def turning_loss(offset):
                square = (T * offset)**2
                return P_CRIT * square * (1/3 + square * (1/45 + 2 * square / 945))

            position = 1 - bisect(lambda offset: turning_loss(offset) - gap, 0, .01)
            close(energy(position), level, "stable inverse near p", 2e-15)
        difference = excess(position)
        close(difference, rate(level) - 1 - log(level), "(25) integrated excess", 2e-14)
        require(difference > 0, "positive tangency excess")
        ratio = difference / gap**1.5
    close(ratio, coefficient, "3/2 coefficient", 5e-7)
    losses = []
    for count in (4, 16, 64, 256):
        step = (1 - P_CRIT) / count
        loss = 0
        for index in range(count):
            top = 1 - index * step
            dilation = (top + step) / P_CRIT
            require(top / dilation < P_CRIT and dilation > 1, "(36) compact interval")
            edge = (top - step) / dilation
            cost = log(dilation) + rate(edge) - 1 - log(top - step)
            require(0 < cost < 6 * step**1.5, "(37) local cost", cost, step)
            loss += cost
        losses.append(loss)
    require(all(after < .55 * before for before, after in zip(losses, losses[1:])), "grid loss decay")
    print(f"Strip signs, turning point: excess/gap^1.5={ratio:.8f}; grid losses="
          + ', '.join(f'{loss:.5f}' for loss in losses))


def radial_density(mass, gap):
    angular = integrate(lambda angle: sin(angle)**(int(2 * mass) - 2), 0, pi, 3, 32)
    normal = mass**mass / math.gamma(mass)

    def spectral(level):
        argument = 2 * mass * sqrt(gap * level)
        average = integrate(lambda angle: sin(angle)**(int(2 * mass) - 2) * cos(argument * cos(angle)),
                            0, pi, 3, 32) / angular
        require(-1 <= average <= 1, "nonnegative continuous dual")
        return normal * level**(mass - 1) * (1 + average)

    return spectral


def square_integral(function, upper, panels=3, order=20):
    return integrate(lambda radius: 2 * radius * function(radius**2), 0, sqrt(upper), panels, order)


def continuous_pair():
    """One primal atom at 1/e and absolutely continuous positive dual (spherical average)."""
    gap = exp(-1)
    residuals = []
    for mass in (1.5, 4, 12, 32):
        normal = mass**mass / math.gamma(mass)
        spectral = radial_density(mass, gap)
        close((1 / gap)**mass * exp(-mass), 1, "(6) attained normalization")
        for precision in (.4, 1, 1 / gap, 4, 8):
            primal = cmath.exp(-mass * gap * (precision + .7j))
            product_gap = gap * precision
            penalty = product_gap - 1 - log(product_gap) if product_gap > 1 else 0
            require(precision**mass * abs(primal) <= exp(-mass * penalty) * (1 + 1e-13), "(8)-(9) atom")

        def laplace(precision):
            return (1 + exp(-mass * gap / precision)) * precision**-mass

        def partial_laplace(precision, upper, panels=5):
            return square_integral(lambda level: spectral(level) * exp(-mass * precision * level), upper, panels)

        def weighted(position):
            level = energy(position).real
            return exp(mass * (primitive(position).real - position)) * spectral(level) * energy_prime(position).real

        low = square_integral(weighted, 1)
        if mass == 1.5:
            close(low, .84277085392066, "square-substituted low integral", 2e-13)
        middle = integrate(lambda level: spectral(level) * exp(-mass * (1 + log(level))), P_CRIT, 1, 2)
        require(0 < low + middle < 2 * normal * exp(-mass) * (1 + 1 / mass), "(30) continuous envelope")
        step = (1 - P_CRIT) / 4
        previous = 0
        for index in range(4):
            top = 1 - index * step
            dilation = (top + step) / P_CRIT
            maximum = saddle(top / dilation)

            def rescaled(position):
                level = dilation * energy(position).real
                return (dilation**(1 - mass) * spectral(level) * energy_prime(position).real
                        * exp(mass * (primitive(position).real - position)))

            weighted_sum = square_integral(rescaled, maximum)
            block = integrate(lambda level: spectral(level) * (math.e * level)**-mass, top - step, top)
            loss = excess(saddle((top - step) / dilation))
            require(0 < weighted_sum < 4 * sqrt(mass) * (1 + previous), "(36) sampled constant 4")
            require(0 < block < exp(mass * loss) * weighted_sum, "(37) block comparison")
            previous += block
        close(previous, middle, "(38) H(p) from all blocks")
        for precision in (.65, 1, 1.4):
            top = .82
            dilation = 1.4
            boundary = precision / dilation
            below = partial_laplace(boundary, top)
            continuum = integrate(lambda level: spectral(level) * (math.e * level)**-mass, top, 1)
            require(boundary**mass * (laplace(boundary) - below) < 2 + continuum, "(35) absolute integrand")
        for precision in (.62, 1, 1.4):
            partial = partial_laplace(precision, 1)
            tail = (laplace(precision) - partial) * precision**mass
            require(-1e-10 < tail < 2, "(31) continuous tail")
            if mass == 1.5:
                full = partial_laplace(precision, 81, 18)
                close(full, laplace(precision), "(3) continuous pair")
        for position in (.21, .43, .76):
            precision = strip(position).real
            cutoff = energy(position).real
            fraction = partial_laplace(precision, cutoff, 4)
            envelope = precision**-mass * exp(-mass * gap / precision)
            residual = abs(fraction - envelope) * exp(mass * primitive(position).real)
            require(residual < 2, "(39) sampled scaled reconstruction residual", mass, position, residual)
            residuals.append(residual)
            for level in (cutoff / 3, cutoff * .95):
                require(rate(level) - level * precision < -primitive(saddle(level)).real < 0, "(43) exponent sign")
    print(f"Continuous dual with no gap: max sampled exp(mD) reconstruction error={max(residuals):.5g}")


def cauchy_test():
    mass, pole, gap = 6, .43, exp(-1)
    for position in (0, .19, pole - 1e-5, pole, pole + 1e-5, .76, .97):
        level = energy(position).real
        shifted = max(0, position - 1 / mass) if position < pole else min(1, position + 1 / mass)

        def kernel(point):
            return window(point) * cmath.exp(mass * (primitive(point) - level * strip(point)))

        def integrand(point):
            return kernel(point) / (point - pole)

        difference = vertical(1, integrand) - vertical(shifted, integrand)
        close(difference, kernel(pole) if position < pole else 0, "(39) residue side", 2e-10)
        if position == pole:
            close(vertical(shifted, integrand) - vertical(pole - 1 / mass, integrand), kernel(pole),
                  "(39) cutoff atom, opposite indentation", 2e-10)

    def analytic(point):
        return window(point) * cmath.exp(mass * (primitive(1 - point) - gap * strip(1 - point)))

    def cauchy(point):
        return analytic(point) / (point - pole)

    close(vertical(1, cauchy) - vertical(0, cauchy), analytic(pole), "(40) strip orientation")
    close(analytic(pole), window(pole) * cmath.exp(mass * primitive(pole)) * strip(pole)**-mass
          * cmath.exp(-mass * gap / strip(pole)), "(40) reconstruction scale")
    print("Moving pole: below, at, above, both indentation directions and Cauchy orientation: OK")


def profile(height):
    square = height**2
    return (-square / (1 + square) + square * (square - ARC[0]**2) * (ARC[1]**2 - square)
            / ((square - 2.75**2)**2 + SIGMA**2)**2)


def profile_integral(function):
    bounds = (0, 1, 2, 2.5, 2.65, 2.71, 2.75, 2.79, 2.85, 3, 3.5, 6, 10, 18)
    return fsum(integrate(function, left, right, 2, 24) for left, right in zip(bounds, bounds[1:]))


@lru_cache(None)
def kappa():
    slope = pi * profile_integral(lambda height: profile(height) / (2 * math.sinh(T * height)**2)) - 1
    require(slope > 0, "positive tilt derivative")
    return 1 / slope


def principal_parts(pole, center, low, high, offset):
    square = center + offset
    numerator = square * (square - low) * (high - square)
    derivative = 2 * pole * ((square - low) * (high - square) + square * (low + high - 2 * square))
    slope = 4 * pole * offset
    second = 12 * square - 4 * center
    return (derivative - numerator * second / slope) / slope**2, numerator / slope**2


@lru_cache(None)
def tilt_terms(center):
    """Shift the cotangent Poisson integral to Im t=1/2, adding the two double poles."""
    step = 1 / 16
    terms = []
    for index in range(-280, 281):
        point = center + index * step + .5j
        terms.append((-1j * point, step * (profile(point) + 1) / 2, 0))
    pole = cmath.sqrt(2.75**2 + 1j * SIGMA)
    for point, sign in ((pole, 1), (-pole.conjugate(), -1)):
        simple, double = principal_parts(point, 2.75**2, ARC[0]**2, ARC[1]**2, sign * 1j * SIGMA)
        terms.append((-1j * point, pi * 1j * simple, -pi * T * double))
    return [(offset, linear, quadratic, 1 / cmath.tan(T * offset))
            for offset, linear, quadratic in terms]


@lru_cache(16384)
def tilt(point, derivative=False):
    total = 0j
    center = round(point.imag) if derivative and abs(point.imag) > 9 else 0
    for offset, linear, quadratic, initial in tilt_terms(center):
        cotangent = 1 / cmath.tan(T * (point + offset))
        if derivative:
            total -= T * (1 + cotangent**2) * (linear + 2 * quadratic * cotangent)
        else:
            total += (cotangent - initial) * (linear + quadratic * (cotangent + initial))
    return kappa() * total


def tilt_tests():
    close(tilt(0, True), 1, "(60) slope")
    for position, height in ((.24, 0), (.37, .8), (.5, 2.75), (.88, 3.1)):
        def poisson(offset):
            return sin(pi * position) / (2 * (math.cosh(pi * offset) - cos(pi * position)))

        integral = profile_integral(lambda offset: profile(offset) * (poisson(height - offset)
                                                                     + poisson(height + offset)))
        close(tilt(position + 1j * height).real, kappa() * (integral - position), "strip Poisson profile")
    for height in (0, .03, .5, 1, 2.49, 2.5, 2.75, 3, 3.1, 6, 9):
        close(tilt(1 + 1j * height).real, -kappa(), "(61) right tilt")
        close(tilt(1j * height).real, kappa() * profile(height), "(62) left tilt")
        if not ARC[0] <= height <= ARC[1]:
            require(profile(height) <= -height**2 / (1 + height**2), "outside arc penalty")
    print(f"Tilt sigma={SIGMA}: d*={1/kappa():.10f}  kappa={kappa():.10f}  "
          f"Re psi(2.75i)={tilt(2.75j).real:.3f}")


def crossing_tests():
    mass, gap = 3.5, exp(-1)
    spectral = radial_density(mass, gap)
    errors = []

    @lru_cache(None)
    def integrated_dual(precision):
        return square_integral(lambda level: spectral(level) * cmath.exp(-mass * precision * level),
                               64 / (mass * precision.real), 32, 24)

    def transform(precision):
        return precision**-mass * (1 + cmath.exp(-mass * gap / precision))

    for dilation, epsilon in ((1, 0), (1.64, 0), (1, 1e-6)):
        def perturbation(point):
            return epsilon * tilt(point) if epsilon else 0

        def reciprocal(point, dual_function=transform):
            dual = dual_function(strip(point) / dilation)
            return window(point) * cmath.exp(mass * (primitive(point) + perturbation(point))) * dual

        def constant(point):
            return window(point) * dilation**mass * cmath.exp(mass * (primitive(1 - point) + perturbation(point)))

        def remainder(point):
            return constant(point) * cmath.exp(-mass * gap * dilation * strip(1 - point))

        for point in (0, .37 + .52j, 1 + 2.75j, .7 - 1j):
            close(reciprocal(point), constant(point) + remainder(point), "(32) scaled crossing")
        for point in (.37 + .52j, 1 + 2.75j):
            errors.append(relative_match(reciprocal(point, integrated_dual), constant(point) + remainder(point),
                                         "(32) integrated complex dual", 3e-11))
        direct = vertical(1, reciprocal)
        fixed, shifted = vertical(1, constant), vertical(-epsilon, remainder)
        close(direct, fixed + shifted, "(33),(64) integrated crossing")
        require(abs(fixed) < math.e / (2 * sqrt(pi)) * dilation**mass * exp(-kappa() * epsilon * mass),
                "(65) constant bound")
        require(abs(direct) < math.e / (2 * sqrt(pi)) * (1 + dilation**mass), "(33) integral bound")
        for level in (0, .29, .6):
            def kernel(point):
                phase = primitive(point) + perturbation(point) - level * strip(point)
                return window(point) * cmath.exp(mass * phase)

            close(vertical(1, kernel), vertical(saddle(level), kernel), "(27),(63) contour shift")
            for height in (0, .5, 1, 3, 9):
                boundary = strip(1 + 1j * height).real
                if level:
                    require(log(boundary) - level * boundary / dilation <= log(dilation / level) - 1,
                            "(34) kernel majorant")
    print(f"Crossing integrals: OK; m={mass} complex radial dual max relative error={max(errors):.2e}")


def saddle_tests():
    ratios = []
    controls = []
    for epsilon in (0, 1e-6):
        def deformed(point):
            return (energy(point) + (epsilon * tilt(point, True) / strip_prime(point) if epsilon else 0)).real

        def phase(point):
            return primitive(point) - level * strip(point) + (epsilon * tilt(point) if epsilon else 0)

        def phase_prime(point):
            return (energy(point) - level) * strip_prime(point) + (epsilon * tilt(point, True) if epsilon else 0)

        left, right = -2 * epsilon, 1 - epsilon**(3/8)
        cutoff = P_CRIT - epsilon**.75 if epsilon else P_CRIT - .035
        require(deformed(left) <= 0 and deformed(right) > cutoff, "(77) saddle bracket")
        grid = [deformed(left + (right - left) * index / 100) for index in range(101)]
        require(all(first < second for first, second in zip(grid, grid[1:])), "tilted monotonicity")
        for level in (0, .1, .4, .55, cutoff):
            position = bisect(lambda point: deformed(point) - level, left, right)
            curvature = (deformed(position + 1e-5) - deformed(position - 1e-5)) / 2e-5
            curvature *= strip_prime(position).real
            require(curvature > 0, "(80) positive second derivative")
            peak = phase(position)
            if epsilon and not level:
                close(position / epsilon, -1, "zero saddle", 5e-6)
                close(peak.real / epsilon**2, -.5, "(81) zero exponent", 5e-6)
            for height in (.001, .01, .1, .5, 1, 2, 2.5, 2.745, 2.75, 2.755, 3, 4, 8):
                point = position + 1j * height
                require(phase(point).real < peak.real, "tilted vertical maximum", level, point)
                if height <= 1:
                    require(phase_prime(point).imag > 0, "tilted derivative", point)
            mass = math.ceil(8000 / min(1, curvature)**3)

            def rescaled(offset):
                height = offset / sqrt(mass * curvature)
                change = 1j * integrate(lambda ordinate: phase_prime(position + 1j * ordinate),
                                        0, height, order=10)
                exponent = 1j * height * (2 * position + 1j * height) + mass * change
                return sqrt(2 / pi) * cmath.exp(exponent).real

            ratio = integrate(rescaled, 0, 11, 3, 16)
            refined = integrate(rescaled, 0, 13, 6, 20)
            close(ratio, refined, "saddle quadrature refinement", 2e-9)
            require(.995 < refined < 1.005, "(28),(29),(76),(80) kernel/leading term", level, refined)
            if epsilon and level == cutoff:
                close(refined, .99993068611, "near-turning saddle ratio", 1e-8)
            ratios.append(refined)

        def beyond(point):
            tilt_term = epsilon * tilt(point) if epsilon else 0
            return window(point) * cmath.exp(30 * (primitive(point) - .85 * strip(point)
                                                   + tilt_term + 1 + log(.85)))

        negative = vertical(1, beyond)
        close(negative, vertical(1, beyond, 62), "high kernel refinement")
        require(negative < -.1, "false global kernel positivity rejected")
        controls.append(negative)
    change = controls[1] - controls[0]
    close(change, -.000016509939373, "high kernel tilt response", 3e-11)
    print(f"Rescaled contour / saddle predictions: {min(ratios):.7f} .. {max(ratios):.7f}")
    print(f"Near-turning saddle: m={mass}, ratio={ratios[-1]:.11f}")
    print(f"Outside positivity range: untilted={controls[0]:.12f}, tilted={controls[1]:.12f}, "
          f"change={change:.12g}")


def endpoint_tests():
    epsilon = 1e-20
    coefficient = T**2 / 3
    optimum = max(0, 1 - kappa() / coefficient) / coefficient
    saving = kappa() * optimum + .5 * max(0, 1 - coefficient * optimum)**2
    tau = saving / 16
    require(saving > 0 and 0 < tau < saving / 8, "(73) strict minimum")
    arc_rate = min(-log(.2), -2 * log(.99986), .6 * (1.25 - 1.05) * 1e-10)
    eta = 2e-12
    require(arc_rate > 2 * eta and -log(.4) > eta, "(59) square root loss")
    for index in range(101):
        height = 2.5 + index / 200
        for offset in (-1e-5, 0, 1e-5):
            value = strip(1 + offset - 1j * height)
            require(0 < value.real < .4 and .999 < abs(value.imag) < .99985, "arc neighborhood")
    heights = [sqrt(epsilon * scaled) for scaled in (0, .1, optimum, 1, 1 / coefficient, 2, 10, 1000)]
    heights += [1e-6, .001, .1, 1, 2.49, 2.5, 2.75, 3, 3.01, 6, 15, 50]
    costs = []
    for height in heights:
        point = 1 - 1j * height
        boundary = strip(point).real
        slope = strip_prime(point)
        close(primitive(point).real, log(boundary), "(66) matching value")
        close((point * log_derivative(point)).real, slope.real / boundary, "(66) matching derivative")
        quadratic = .5 * ((energy_prime(point) * slope).real + (slope.real / boundary)**2)
        step = .0002
        shifted = point + step
        mismatch = primitive(shifted).real - log(strip(shifted).real)
        close(mismatch / step**2, quadratic, "(67)-(68) quadratic coefficient", .0002)
        delta = boundary_delta(height)
        scaled_gap = max(0, delta / epsilon + P_CRIT * slope.real)
        penalty = eta / epsilon**2 if ARC[0] <= height <= ARC[1] else .5 * scaled_gap**2
        normal_derivative = tilt(1j * height, True).real
        cost = quadratic + kappa() * profile(height) / epsilon - normal_derivative - penalty
        require(cost <= -.5 - saving + 1e-7, "(69)-(73) scaled expansion", height, cost)
        costs.append(cost)
    high_loss = 2 * sqrt(3 / T) / (3 * P_CRIT) * epsilon**(9/8)
    require(high_loss < kappa() * epsilon / 2, "(75) leading cutoff cost")
    require(kappa() * epsilon / 2 > (.5 + 2 * tau) * epsilon**2, "high energy vs primal exponents")
    require(1e45 * tau * epsilon**2 > log(2), "(82)-(83) exponent arithmetic")
    print(f"Endpoint expansion: c*={saving:.9f}, max sampled primal/eps^2={max(costs):.9f}, "
          f"dual coefficient target=-0.5, eps={epsilon:g}")


def ball_endpoint():
    """Use the paired digamma images and padded local D series described in Section 19."""
    circle = BALL.arb.pi()
    unit = BALL.acb(0, 1)
    center, width = real(2.75)**2, real(SIGMA)
    pole = (center + unit * width).sqrt()
    terms = [(BALL.acb(1), real(.5), real(0))]
    for point, sign in ((pole, 1), (-pole.conjugate(), -1)):
        simple, double = principal_parts(point, center, real(2.5)**2, real(3)**2, sign * unit * width)
        terms.append((-unit * point, unit * simple, -double))

    def harmonic(point, derivative=False):
        total = 0 if derivative else -1
        for offset, first, second in terms:
            left, right = (offset + point) / 2, (offset + 2 - point) / 2
            if derivative:
                total -= first * (left.polygamma(1) + right.polygamma(1)) / 2
                total += second * (left.polygamma(2) + right.polygamma(2)) / 4
            else:
                total += first * (right.digamma() - left.digamma())
                total += second * (left.polygamma(1) - right.polygamma(1)) / 2
        return total

    def local_primitive(point):
        require(abs(point) < real('1e-8'), "local D series radius")
        value = (sum(point**degree / degree for degree in range(2, 9)) - circle**2 * point**3 / 18
                 - 7 * circle**4 * point**5 / 1800 - 31 * circle**6 * point**7 / 105840)
        return enclosed(value, real('1e-65'))

    slope = harmonic(0, True)
    require(slope.imag.contains(0) and slope.real > 3, "ball tilt slope")
    scale = 1 / slope.real
    finite_match(harmonic(0), 0, "ball real origin")
    close(float(scale), kappa(), "image slope vs Poisson")
    for position, height in ((.25, .38), (0, 2.75), (1, 2.5), (-1e-6, .05)):
        value = harmonic(real(position) + unit * real(height)) * scale
        close(complex(value), tilt(complex(position, height)), "digamma vs cotangent tilt")
    epsilon = real('1e-20')
    coefficient = circle**2 / 12
    optimum = (1 - scale / coefficient) / coefficient
    saving = scale * optimum + (1 - coefficient * optimum)**2 / 2
    tau = saving / 16
    require(saving > real(.32), "ball limiting min")
    zero_saddle = BALL.acb(BALL.arb(-epsilon, 10 * epsilon**2))
    for sign in (-1, 1):
        point = BALL.acb(-epsilon + 10 * sign * epsilon**2)
        value = 1 / (1 - point) - circle * point / (circle * point).sin() + epsilon * scale * harmonic(point, True)
        require(sign * value.real > 0, "ball zero saddle bracket")
    zero = (local_primitive(zero_saddle) + epsilon * scale * harmonic(zero_saddle)).real / epsilon**2
    require(abs(zero + real(.5)) < real('1e-12'), "ball zero saddle value", zero)
    costs = []
    for scaled in (real(0), real(.1), optimum, real(1), 1 / coefficient, real(2), real(10), real(1000)):
        point = -epsilon + unit * (epsilon * scaled).sqrt()
        image = (1 - point) * (circle * point / 2).tan() / point
        mismatch = local_primitive(point).real + (abs(image) / image.real).log()
        perturbation = epsilon * scale * harmonic(point).real
        relative = 2 * image.real / circle
        if relative > 1:
            penalty = relative - 1 - relative.log()
        elif relative < 1:
            penalty = 0
        else:
            penalty = BALL.arb(0, abs(relative - 1).upper() * abs(relative - 1).upper())
        cost = (mismatch + perturbation - penalty) / epsilon**2
        require(cost < -real(.5) - 3 * tau, "ball (69)-(70) sample", scaled, cost)
        costs.append(float(cost.upper()))
    print(f"Arb: 8 direct eps=1e-20 endpoint samples max={max(costs):.9f}; "
          f"zero saddle={float(zero):.12f}")


def main():
    global BALL
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--arb', action='store_true', help='use locally installed python-flint for finite bounds')
    parser.add_argument('--mpmath', action='store_true', help='check 30/231 points and 8 inversions at 110 digits')
    args = parser.parse_args()
    decimal_regression()
    if args.mpmath:
        try:
            from mpmath import mp
        except ImportError:
            parser.error('--mpmath requires a local Python environment with mpmath')
        precision_grid(mp)
    if args.arb:
        try:
            import flint
        except ImportError:
            parser.error('--arb requires a local Python environment with python-flint')
        BALL = flint
        BALL.ctx.prec = 300
        print(f"python-flint {BALL.__version__}, {BALL.ctx.prec} bits: lattice benchmarks and endpoint samples")
    constants()
    fourier_and_periodic()
    split_contraction()
    first_shells()
    benchmarks()
    strip_geometry()
    continuous_pair()
    cauchy_test()
    tilt_tests()
    crossing_tests()
    saddle_tests()
    endpoint_tests()
    if BALL:
        ball_endpoint()
    print(f"OK: {len(CHECKS)} check categories. Finite diagnostics only; not a proof of (A)-(C).")


if __name__ == '__main__':
    main()
