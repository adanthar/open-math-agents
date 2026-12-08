import OMAReductions.R_Erdos50_erdos_50_R3
import Mathlib

-- Reduction Erdos50.erdos_50.R3.H4.R1 of step Erdos50.erdos_50.R3.H4
-- Credit: @adanthar
-- The step is a conjunction; this reduction splits it into its two halves, and main is the pairing.
--   H1  the transfer lemma: if the distribution function f of phi(n)/n has a positive derivative D at an
--       interior point x, the finite measures nu_{1/v} have density x D near -log x, with small atoms.
--       Proved in Lean (the proof of step Erdos50.erdos_50.R3.H4.R1.H1).
--   H2  the core estimate, proved in Lean (the proof of step Erdos50.erdos_50.R3.H4.R1.H2): given the
--       short-interval prime bound, the transfer bounds at y and the super-light bound at y, the eligible
--       hits deliver to every window near y an excess of at least c L |I| over their compensator, which
--       is at most 0.7 L |I|.

open Real Set Filter
open scoped Classical

namespace OMA.R_Erdos50_erdos_50_R3_H4_R1

/-- FlatTransfer: if the distribution function f of phi(n)/n has a positive derivative D at x in (0, 1), the
transfer bounds (P1), (P2) hold at -log x with density x D at the natural levels z = 1/v. -/
def H1 : Prop :=
  let l := fun t : ℝ => -log (1 - 1 / t)
  let F := fun D : Finset ℕ => ∏ p ∈ D, ((p : ℝ) - 1)
  let a := fun D : Finset ℕ => ∑ p ∈ D, l p
  let P := fun z : ℝ => Nat.primesBelow (⌊z⌋₊ + 1)
  let M := fun z : ℝ => ∏ p ∈ P z, (1 - 1 / (p : ℝ))
  let ν := fun (z : ℝ) (S : Set ℝ) => ∑ D ∈ (P z).powerset, if a D ∈ S then M z / F D else 0
  let V := fun s t : ℝ => ({Icc s t, Ico s t, Ioc s t, Ioo s t} : Set (Set ℝ))
  let Q := fun y L : ℝ => ∀ κ > 0, ∃ v₀ > 0, ∀ v : ℝ, 0 < v → v < v₀ →
    (∀ x, |x - y| < 24 * v → ν v⁻¹ {x} ≤ κ * v) ∧
    ∀ s t, ∀ J ∈ V s t, J ⊆ Ioo (y - 24 * v) (y + 24 * v) → v / 100 ≤ t - s →
    t - s ≤ 48 * v → |ν v⁻¹ J - L * (t - s)| ≤ κ * (t - s)
  ∀ f, Erdos50.IsDistributionOfPhiRatio f → ∀ x D : ℝ, x ∈ Ioo 0 1 → 0 < D →
    HasDerivWithinAt f D (Icc 0 1) x → Q (-log x) (x * D)

/-- CoreR1' (Theorem R1 of REALPRIMES_50 without the Mertens premise): given ShortPNT, y > 0, L > 0, the transfer
bounds at y and the pointwise (H-SL) at y with A1, there are c > 0 and j1 such that for j >= j1 every window I of
W(e^-j, y) has A^el(I) <= 0.7 L|I| and X^el(I) >= c L|I|. -/
def H2 : Prop :=
  let l := fun t : ℝ => -log (1 - 1 / t)
  let F := fun D : Finset ℕ => ∏ p ∈ D, ((p : ℝ) - 1)
  let a := fun D : Finset ℕ => ∑ p ∈ D, l p
  let P := fun z : ℝ => Nat.primesBelow (⌊z⌋₊ + 1)
  let M := fun z : ℝ => ∏ p ∈ P z, (1 - 1 / (p : ℝ))
  let ν := fun (z : ℝ) (S : Set ℝ) => ∑ D ∈ (P z).powerset, if a D ∈ S then M z / F D else 0
  let g := fun (Φ t : ℝ) (B : Set ℝ) => ∑ D ∈ (Nat.primesBelow ⌈t⌉₊).powerset,
    if Φ ≤ F D * (t - 1) ∧ a D + l t ∈ B then 1 / (F D * (t - 1)) else 0
  let V := fun s t : ℝ => ({Icc s t, Ico s t, Ioc s t, Ioo s t} : Set (Set ℝ))
  let Q := fun y L : ℝ => ∀ κ > 0, ∃ v₀ > 0, ∀ v : ℝ, 0 < v → v < v₀ →
    (∀ x, |x - y| < 24 * v → ν v⁻¹ {x} ≤ κ * v) ∧
    ∀ s t, ∀ J ∈ V s t, J ⊆ Ioo (y - 24 * v) (y + 24 * v) → v / 100 ≤ t - s →
    t - s ≤ 48 * v → |ν v⁻¹ J - L * (t - s)| ≤ κ * (t - s)
  (∃ β : ℝ, β < 4 / 7 ∧ ∀ ε > 0, ∃ x₀, ∀ x h : ℝ, x₀ ≤ x → x ^ β ≤ h → h ≤ 3 * x ^ β →
    (Nat.primeCounting ⌊x + h⌋₊ : ℝ) - Nat.primeCounting ⌊x⌋₊ ≤ (1 + ε) * h / log x) →
  ∀ y L, 0 < y → 0 < L → Q y L →
  (∃ a₀ u₅, 0 < u₅ ∧ ∀ u : ℝ, 0 < u → u < u₅ → let Z := u⁻¹;
    ∀ s t, ∀ I ∈ V s t, I ⊆ Ioo (y - 4 * u) (y + 4 * u) → u / 100 ≤ t - s → t - s ≤ 8 * u →
    ∀ W : ℤ, a₀ * log Z ≤ W → W ≤ 3 * log Z / log (log Z) * log Z →
    M Z * ∑ p ∈ P (Z ^ (0.7 : ℝ)) with 31 ≤ p, g (exp W) p I ≤
    2 * (M Z * ∫ r in (31 : ℝ)..(Z ^ (0.7 : ℝ) + log Z ^ 3),
    g (exp W) r (Icc (s - (t - s) / 20) (t + (t - s) / 20)) / log r) +
    L * (t - s) * log (log Z) / log Z) →
  ∃ c > 0, ∃ j₁ : ℕ, ∀ j ≥ j₁,
    let Z := exp j; let u := Z⁻¹; let Φ := Z / log Z ^ 2; let T := Z ^ (0.7 : ℝ);
    ∀ s t, ∀ I ∈ V s t, I ⊆ Ioo (y - 4 * u) (y + 4 * u) → u / 100 ≤ t - s → t - s ≤ 8 * u →
    let A := M Z * ∫ r in (31 : ℝ)..T, g Φ r I / log r;
    A ≤ 0.7 * L * (t - s) ∧ c * L * (t - s) ≤ M Z * ∑ p ∈ P T with 31 ≤ p, g Φ p I - A

theorem main : H1 → H2 → OMA.R_Erdos50_erdos_50_R3.H4 :=
  fun h1 h2 => ⟨h1, h2⟩

end OMA.R_Erdos50_erdos_50_R3_H4_R1
