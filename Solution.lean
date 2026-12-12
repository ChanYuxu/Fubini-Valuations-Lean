module

public import ZFCFubini.MainTheorem
public import CantorFubini.Main

public import Mathlib.Topology.Order.ScottTopology
public import Mathlib.Topology.Sets.Opens
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

/-!
# Two counterexamples to the Fubini equation for continuous valuations

Both use the Scott topology on the ordered product. The second domain is
the complete lattice of all Scott opens of the first, ordered by inclusion.
The variable q denotes the value obtained by integrating over opens first.
-/

set_option autoImplicit false
open Set TopologicalSpace MeasureTheory Topology
open scoped ENNReal Classical
namespace FubiniCounterexamples

/-- Directed sets here are nonempty. A least element is not required. -/
def Dcpo (P : Type) [PartialOrder P] : Prop :=
  ∀ A : Set P, A.Nonempty → DirectedOn (· ≤ ·) A → ∃ p, IsLUB A p

/-- A strict, modular, Scott-continuous valuation with total mass one. -/
def Probability {X : Type} [TopologicalSpace X] (μ : Opens X → ℝ≥0∞) : Prop :=
  μ ⊥ = 0 ∧ (∀ U V, μ U + μ V = μ (U ⊔ V) + μ (U ⊓ V)) ∧
    ScottContinuous μ ∧ μ ⊤ = 1

/-- Strict superlevel sets are open. -/
def LSC {X : Type} [TopologicalSpace X] (f : X → ℝ) : Prop :=
  ∀ a : ℝ, IsOpen {x | a < f x}

/-- The Choquet integral for functions with values in [0,1]. Interior makes
the expression well typed for any function and fixes every open strict level set. -/
noncomputable def integral {X : Type} [TopologicalSpace X]
    (μ : Opens X → ℝ≥0∞) (f : X → ℝ) : ℝ :=
  ∫ a : ℝ in Icc (0 : ℝ) 1, (μ ⟨interior {x | a < f x}, isOpen_interior⟩).toReal

/-- Q is the full lattice of Scott opens of P. Both valuations are on the
respective Scott spaces. The inner integrals are f and g, with outer values
1 and q. The equation for w fixes it pointwise as the membership indicator. -/
def IncidenceExample (q : ℝ) : Prop :=
  ∃ (P : Type) (orderP : PartialOrder P),
    letI := orderP
    let Q := Opens (WithScott P)
    Dcpo P ∧ Dcpo Q ∧
    ∃ (ν : Opens (WithScott P) → ℝ≥0∞) (η : Opens (WithScott Q) → ℝ≥0∞)
      (w : P × Q → Icc (0 : ℝ) 1)
      (f : WithScott Q → ℝ) (g : WithScott P → ℝ),
      Probability ν ∧ Probability η ∧ ScottContinuous w ∧
      (∀ p H, (w (p, H)).val = if WithScott.toScott p ∈ H then 1 else 0) ∧
      LSC f ∧ LSC g ∧
      (∀ H, integral ν (fun p => (w (WithScott.ofScott p, WithScott.ofScott H)).val) = f H) ∧
      (∀ p, integral η (fun H => (w (WithScott.ofScott p, WithScott.ofScott H)).val) = g p) ∧
      integral η f = 1 ∧ integral ν g = q

open ZFCFubini in
/-- Filter dcpo over the circle with its density topology. Theorem 7.3. -/
theorem filter_density :
    ∃ q : ℝ, q = 1 - ∏' n : ℕ, (1 - 2 * (1 / 2 : ℝ) ^ (n + 8)) ∧
      (0 < q ∧ q ≤ 1 / 64) ∧ IncidenceExample q := by
  refine ⟨q, q_source, q_bounds, SourceP, inferInstance, sourceP_isDcpo,
    completeLattice_isDcpo SourceQ, sourceNuProbability.val.mass, sourceEtaProbability.val.mass,
    incidence SourceP, (fun H => realMass sourceNuProbability (WithScott.ofScott H)),
    (fun p => sourceFReal (WithScott.ofScott p)), ?_, ?_, incidence_scottContinuous SourceP,
    incidence_value SourceP, source_phi_isRealLSC, source_f_isRealLSC,
    (fun H => source_section_inner_nu (WithScott.ofScott H)),
    (fun p => source_section_inner_eta (WithScott.ofScott p)),
    source_first_integral, source_second_integral⟩
  · exact ⟨sourceNuProbability.val.strict, sourceNuProbability.val.modular,
      sourceNuProbability.val.continuous, sourceNuProbability.property⟩
  · exact ⟨sourceEtaProbability.val.strict, sourceEtaProbability.val.modular,
      sourceEtaProbability.val.continuous, sourceEtaProbability.property⟩

open CantorFubini in
/-- Cantor space and null ideals. Theorem 6.3 with the bounds in Lemma 6.2. -/
theorem cantor_ideal :
    ∃ q : ℝ, q = 1 - ∏' n : ℕ, (1 - (2 : ℝ) ^ (-((n : ℤ) + 2))) ∧
      (1 / 4 ≤ q ∧ q ≤ 1 / 2) ∧ IncidenceExample q := by
  refine ⟨q, q_source, q_bounds, P, inferInstance, P_isDcpo, Q_isDcpo,
    nuProbability.val.mass, etaProbability.val.mass, incidence P,
    (fun H => realMass nuProbability (WithScott.ofScott H)),
    (fun p => sectionValue (WithScott.ofScott p)), ?_, ?_, incidence_scottContinuous P,
    incidence_value P, nuReal_isRealLSC, sectionValue_isRealLSC,
    (fun H => incidence_inner_left (WithScott.ofScott H)),
    (fun p => incidence_inner_right (WithScott.ofScott p)),
    first_integral_value, second_integral_value⟩
  · exact ⟨nuProbability.val.strict, nuProbability.val.modular,
      nuProbability.val.continuous, nuProbability.property⟩
  · exact ⟨etaProbability.val.strict, etaProbability.val.modular,
      etaProbability.val.continuous, etaProbability.property⟩

end FubiniCounterexamples
