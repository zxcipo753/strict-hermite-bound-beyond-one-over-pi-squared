module

public import HermiteBeyondPiSqLean.Spec
public import HermiteBeyondPiSqLean.ComplexTools
public import HermiteBeyondPiSqLean.SaddlePoint
public import HermiteBeyondPiSqLean.StripCore
public import HermiteBeyondPiSqLean.CrossingPair
public import HermiteBeyondPiSqLean.StripSigns
public import HermiteBeyondPiSqLean.KernelLow
public import HermiteBeyondPiSqLean.DualEnvelope
public import HermiteBeyondPiSqLean.Reconstruction
public import HermiteBeyondPiSqLean.OneSidedGap
public import HermiteBeyondPiSqLean.GaussianPoisson
public import HermiteBeyondPiSqLean.PackingDensity
public import HermiteBeyondPiSqLean.CohnElkiesCone
public import HermiteBeyondPiSqLean.LatticeArcSaving
public import HermiteBeyondPiSqLean.AnalyticTilt
public import HermiteBeyondPiSqLean.TiltedPrimal
public import HermiteBeyondPiSqLean.TiltedHighEnergy
public import HermiteBeyondPiSqLean.TiltedLowEnergy
public import HermiteBeyondPiSqLean.HermiteStrict
public import HermiteBeyondPiSqLean.SpecGate
public import HermiteBeyondPiSqLean.Audit

@[expose] public section

/-!
# HermiteBeyondPiSqLean — Complete End-to-End Lean 4 Formalization

Formalizes every theorem and supporting lemma of *"Sphere packing and a strict asymptotic bound
for the Hermite constant"* (Qian Peng & Peiwei Wu), with zero `sorry`, zero custom axioms,
native Mathlib `rfl` specification gates, and 4-kernel verification.
-/
