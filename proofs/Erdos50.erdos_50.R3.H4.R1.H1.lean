import OMAReductions.R_Erdos50_erdos_50_R3_H4_R1
import Mathlib

-- Step Erdos50.erdos_50.R3.H4.R1.H1: hypothesis H1 (FlatTransfer) of reduction Erdos50.erdos_50.R3.H4.R1.
-- Credit: @adanthar
-- Lemma 1' for natural densities: if the distribution function f of phi(n)/n has a positive derivative D
-- at an interior point x, then the explicit finite measures nu_{1/v} satisfy the transfer bounds at
-- y = -log x with density x * D. Plan: the measure nu_z is the density law of the part of n made of
-- primes up to z (Chinese remainder theorem); the tail above z is cut at a free level W, where the
-- convolution nu_W = nu_z * (tail law) is exact; the far tail is bounded by a Markov count uniform in N;
-- the prime tail sum is o(1/z) by Chebyshev's bound; then W tends to infinity at fixed z.

/-!
# Blueprint preamble for `transfer_of_flat` (Lemma 1′ in density language)

Everything between this comment and `/- ## END OF PREAMBLE -/` is copied VERBATIM from
`lean/dev/E50Stmt.lean` (definitions and the proved sanity lemmas used below, in the same order and
the same namespace `E50`), so that a final assembly can be a concatenation.
-/

open Real Set
open scoped Classical

namespace E50

/- ## Part 0 objects over the real primes -/

/-- `λ(t) = −log(1 − 1/t)` for real `t` (used at primes and at the real variable of the
compensator). -/
noncomputable def lam (t : ℝ) : ℝ := -log (1 - 1 / t)

/-- `φ(D) = ∏_{p ∈ D} (p − 1)`; `φ(∅) = 1`. -/
noncomputable def phiD (D : Finset ℕ) : ℝ := ∏ p ∈ D, ((p : ℝ) - 1)

/-- `a_D = Σ_{p ∈ D} λ(p)`; `a_∅ = 0`. -/
noncomputable def atomPos (D : Finset ℕ) : ℝ := ∑ p ∈ D, lam p

/-- `𝒫_z = 𝒫 ∩ [2, z]`: the primes `p ≤ z` (`z` real). -/
noncomputable def primesUpTo (z : ℝ) : Finset ℕ := Nat.primesBelow (⌊z⌋₊ + 1)

/-- `M(z) = ∏_{p ≤ z} (1 − 1/p)`. -/
noncomputable def mertensM (z : ℝ) : ℝ := ∏ p ∈ primesUpTo z, (1 - 1 / (p : ℝ))

/-- `ν_z(S) = Σ_{D ⊂ 𝒫_z, a_D ∈ S} M(z)/φ(D)`, the law of `Σ_{p ≤ z} ξ_p λ(p)`. -/
noncomputable def nu (z : ℝ) (S : Set ℝ) : ℝ :=
  ∑ D ∈ (primesUpTo z).powerset, if atomPos D ∈ S then mertensM z / phiD D else 0

/-- The four intervals with endpoints `s ≤ t` (closed, half-open, open); `|I| = t − s`. -/
def ivls (s t : ℝ) : Set (Set ℝ) := {Icc s t, Ico s t, Ioc s t, Ioo s t}

/-- (P1) and (P2) at `y` with density `L` (Lemma 1′ (a±), (b) of Part I) at the natural level
`z = 1/v` only (audit C3): Lemma 1′ gives every `z ≥ 1/v`, and the proof of R1 (Lemma P steps 2, 4,
Claim D cases (α), (β), (γ), R1(i), (iii)) and Proposition U_w use only `z = 1/v`. -/
def TransferAt (y L : ℝ) : Prop :=
  ∀ κ > (0 : ℝ), ∃ v₀ > (0 : ℝ), ∀ v : ℝ, 0 < v → v < v₀ →
    (∀ x : ℝ, |x - y| < 24 * v → nu v⁻¹ {x} ≤ κ * v) ∧
    ∀ s t : ℝ, ∀ J ∈ ivls s t, J ⊆ Ioo (y - 24 * v) (y + 24 * v) → v / 100 ≤ t - s →
      t - s ≤ 48 * v → |nu v⁻¹ J - L * (t - s)| ≤ κ * (t - s)

lemma one_le_of_mem_primesUpTo {z : ℝ} {p : ℕ} (hp : p ∈ primesUpTo z) : (2 : ℝ) ≤ p := by
  have := Nat.prime_of_mem_primesBelow hp
  exact_mod_cast this.two_le

/-- `ν_z` is a probability measure: total mass `1` (checks the normalisation `M(z)/φ(D)`). -/
theorem nu_univ (z : ℝ) : nu z univ = 1 := by
  unfold nu
  simp only [mem_univ, if_true]
  have key : ∑ D ∈ (primesUpTo z).powerset, (1 / phiD D) =
      ∏ p ∈ primesUpTo z, (1 + 1 / ((p : ℝ) - 1)) := by
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun D _ => ?_
    unfold phiD
    rw [Finset.prod_div_distrib, Finset.prod_const_one]
  have h1 : ∑ D ∈ (primesUpTo z).powerset, mertensM z / phiD D =
      mertensM z * ∑ D ∈ (primesUpTo z).powerset, (1 / phiD D) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun D _ => by ring
  rw [h1, key]
  unfold mertensM
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun p hp => ?_
  have h2 := one_le_of_mem_primesUpTo hp
  have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have h0 : (p : ℝ) ≠ 0 := by linarith
  field_simp
  ring

/-- `e^{−a_D} = ∏_{p∈D} (1 − 1/p)`: the atom `a_D` is `−log(φ(d)/d)` for `d = ∏ D`. -/
theorem exp_neg_atomPos (D : Finset ℕ) (hD : ∀ p ∈ D, p.Prime) :
    exp (-atomPos D) = ∏ p ∈ D, (1 - 1 / (p : ℝ)) := by
  unfold atomPos lam
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun p hp => ?_
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hD p hp).two_le
  have hpos : 0 < 1 - 1 / (p : ℝ) := by
    have : 1 / (p : ℝ) ≤ 1 / 2 := by gcongr
    linarith
  rw [neg_neg, Real.exp_log hpos]

/-- The same, as a totient ratio: `e^{−a_D} = φ(d)/d` for `d = ∏_{p∈D} p` (`D` a set of primes). -/
theorem exp_neg_atomPos_eq_totient (D : Finset ℕ) (hD : ∀ p ∈ D, p.Prime) :
    exp (-atomPos D) = (Nat.totient (∏ p ∈ D, p) : ℝ) / (∏ p ∈ D, p : ℕ) := by
  rw [exp_neg_atomPos D hD]
  have hpf : (∏ p ∈ D, p).primeFactors = D := Nat.primeFactors_prod hD
  have hne : (∏ p ∈ D, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hD p hp).ne_zero
  have h := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors (∏ p ∈ D, p))
  push_cast at h
  rw [h, hpf]
  have hne' : ((∏ p ∈ D, p : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hne
  push_cast at hne' ⊢
  field_simp

/-- Membership in `𝒫_z` is `p ≤ z` (`z ≥ 0`). -/
theorem mem_primesUpTo {z : ℝ} (hz : 0 ≤ z) {p : ℕ} : p ∈ primesUpTo z ↔ p.Prime ∧ (p : ℝ) ≤ z := by
  unfold primesUpTo
  rw [Nat.mem_primesBelow, Nat.lt_succ_iff, Nat.le_floor_iff hz, and_comm]

theorem mertensM_nonneg (z : ℝ) : 0 ≤ mertensM z := by
  unfold mertensM
  refine Finset.prod_nonneg fun p hp => ?_
  have := one_le_of_mem_primesUpTo hp
  have : 1 / (p : ℝ) ≤ 1 / 2 := by gcongr
  linarith

/-- `φ(C) ≥ 1` for a set of primes (from the audit, REVIEW15, `audit/Audit1.lean`). -/
lemma one_le_phiD (C : Finset ℕ) (hC : ∀ p ∈ C, p.Prime) : 1 ≤ phiD C := by
  unfold phiD
  refine Finset.prod_induction _ (fun x => 1 ≤ x)
    (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl (fun p hp => ?_)
  have := (hC p hp).two_le
  have : (2 : ℝ) ≤ p := by exact_mod_cast this
  linarith

/-- `ν_z` is monotone in the set. -/
theorem nu_mono_set (z : ℝ) {S S' : Set ℝ} (h : S ⊆ S') : nu z S ≤ nu z S' := by
  unfold nu
  refine Finset.sum_le_sum fun D hD => ?_
  have h1 : 1 ≤ phiD D :=
    one_le_phiD D (fun p hp => Nat.prime_of_mem_primesBelow (Finset.mem_powerset.mp hD hp))
  have h0 : 0 ≤ mertensM z / phiD D := div_nonneg (mertensM_nonneg z) (by linarith)
  by_cases ha : atomPos D ∈ S
  · rw [if_pos ha, if_pos (h ha)]
  · rw [if_neg ha]; split_ifs
    · exact h0
    · exact le_refl 0

/-- `ν_z(S) ≤ 1`. -/
theorem nu_le_one (z : ℝ) (S : Set ℝ) : nu z S ≤ 1 :=
  (nu_mono_set z (subset_univ S)).trans (nu_univ z).le

lemma lam_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ lam p := by
  unfold lam
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h1 : 0 < 1 - 1 / (p : ℝ) := by
    have : 1 / (p : ℝ) ≤ 1 / 2 := by gcongr
    linarith
  have h3 : 1 - 1 / (p : ℝ) ≤ 1 := by
    have : 0 ≤ 1 / (p : ℝ) := by positivity
    linarith
  have := Real.log_nonpos h1.le h3
  linarith

/- ## END OF PREAMBLE -/

/- # Blueprint of `transfer_of_flat` (Lemma 1′ of Part I §3, density language, real primes)

Notation of the comments: `f` = distribution function of `φ(n)/n` (`IsDistributionOfPhiRatio`),
`G(w) = f(e^{−w})` (so `G(a) − G(b)` = density of `{n ≥ 1 : a < Y(n) ≤ b}`, `0 ≤ a ≤ b`),
`Y(n) = atomPos n.primeFactors = −log(φ(n)/n)`, `A_z(n) = smallPart z n`, `T_W(n) = tailW W n`
(so `Y = A_W + T_W` for `n ≥ 1`), `ν_z = nu z`, `ET(z, W) = tailMean z W = Σ_{z<p≤W} λ(p)/p`,
`y = −log x`, `L = x·D`.

Every `T_k` below is a closed proposition.  The dependencies (which earlier `T_i` a proof of `T_k`
may use) are the hypotheses of `t_k` in the task files; `transfer_of_flat_of_tasks` (end of file)
checks that these dependencies chain into the target. -/

namespace Transfer

/- ## Auxiliary definitions -/

/-- `A_z(n) = a_{D_z(n)}` with `D_z(n) = {p ≤ z prime : p ∣ n}` (for `n = 0` this is every prime
`≤ z`, matching `pattern_density`). -/
noncomputable def smallPart (z : ℝ) (n : ℕ) : ℝ := atomPos ((primesUpTo z).filter (· ∣ n))

/-- `T_W(n) = Σ_{p ∣ n, p > W} λ(p)` (`= 0` for `n = 0`, as `Nat.primeFactors 0 = ∅`). -/
noncomputable def tailW (W : ℕ) (n : ℕ) : ℝ := ∑ p ∈ n.primeFactors.filter (W < ·), lam p

/-- The primes in `(z, W]`. -/
noncomputable def tailSet (z W : ℝ) : Finset ℕ := (primesUpTo W).filter (fun p => z < (p : ℝ))

/-- The weight `w_E = ∏_{z<p≤W} (1 − 1/p) / φ(E)` of the atom `a_E`, `E ⊂ (z, W]`
(law of `T_{z,W} = Σ_{z<p≤W} ξ_p λ(p)`). -/
noncomputable def tailWt (z W : ℝ) (E : Finset ℕ) : ℝ :=
  (∏ p ∈ tailSet z W, (1 - 1 / (p : ℝ))) / phiD E

/-- `ET(z, W) = E T_{z,W} = Σ_{z<p≤W} λ(p)/p`. -/
noncomputable def tailMean (z W : ℝ) : ℝ := ∑ p ∈ tailSet z W, lam p / p

/- ## The lemmas -/

/-- **T0** = `pattern_density` (PROVED in `sec/density/sonnet/Proof.lean`): the integers whose
prime divisors `≤ z` are exactly `D` have natural density `M(z)/φ(D)`. -/
def T0 : Prop :=
  ∀ (z : ℕ) (D : Finset ℕ), D ⊆ Nat.primesBelow (z + 1) →
    {n : ℕ | ∀ p ∈ Nat.primesBelow (z + 1), (p ∣ n ↔ p ∈ D)}.HasDensity
      ((∏ p ∈ Nat.primesBelow (z + 1), (1 - 1 / (p : ℝ))) / ∏ p ∈ D, ((p : ℝ) - 1))

/-- **T1** (generic density algebra): natural density is additive on disjoint sets, subtractive on
nested sets, and `S ⊆ T ∪ R` with `#(R ∩ [0, N)) ≤ γN + C` gives `d(S) ≤ d(T) + γ`. -/
def T1 : Prop :=
  (∀ (S T : Set ℕ) (α β : ℝ), Disjoint S T → S.HasDensity α → T.HasDensity β →
      (S ∪ T).HasDensity (α + β)) ∧
  (∀ (S T : Set ℕ) (α β : ℝ), T ⊆ S → S.HasDensity α → T.HasDensity β →
      (S \ T).HasDensity (α - β)) ∧
  (∀ (S T : Set ℕ) (R : ℕ → Prop) [DecidablePred R] (α β γ C : ℝ),
      S.HasDensity α → T.HasDensity β →
      (∀ N : ℕ, (((Finset.range N).filter R).card : ℝ) ≤ γ * N + C) →
      (∀ n ∈ S, n ∈ T ∨ R n) → α ≤ β + γ)

/-- **T2** (`ν_z` is the law of `A_z`): for every real `z` and every `S ⊆ ℝ`, the set
`{n : A_z(n) ∈ S}` has natural density `ν_z(S)`. -/
def T2 : Prop :=
  ∀ (z : ℝ) (S : Set ℝ), {n : ℕ | smallPart z n ∈ S}.HasDensity (nu z S)

/-- **T3** (the law of `Y` from `f`): for `0 ≤ a ≤ b`, `{n ≥ 1 : a < Y(n) ≤ b}` has density
`f(e^{−a}) − f(e^{−b})`. -/
def T3 : Prop :=
  ∀ f : ℝ → ℝ, Erdos50.IsDistributionOfPhiRatio f → ∀ a b : ℝ, 0 ≤ a → a ≤ b →
    {n : ℕ | n ≠ 0 ∧ atomPos n.primeFactors ∈ Ioc a b}.HasDensity
      (f (exp (-a)) - f (exp (-b)))

/-- **T4** (Markov for the far tail): `#{n < N : T_W(n) > s} ≤ 2N/(sW)` for `W ≥ 1`, `s > 0`. -/
def T4 : Prop :=
  ∀ (W : ℕ) (s : ℝ), 1 ≤ W → 0 < s → ∀ N : ℕ,
    (((Finset.range N).filter (fun n => s < tailW W n)).card : ℝ) ≤ 2 * N / (s * W)

/-- **T5** (splitting `Y`): for `n ≥ 1`, `Y(n) = A_W(n) + T_W(n)` and `T_W(n) ≥ 0`. -/
def T5 : Prop :=
  ∀ W n : ℕ, n ≠ 0 → atomPos n.primeFactors = smallPart W n + tailW W n ∧ 0 ≤ tailW W n

/-- **T6** (upper comparison of `ν_W` with `f`): `ν_W((a, b]) ≤ G(a) − G(b + s) + 2/(sW)`. -/
def T6 : Prop :=
  ∀ f : ℝ → ℝ, Erdos50.IsDistributionOfPhiRatio f → ∀ (W : ℕ) (a b s : ℝ),
    1 ≤ W → 0 ≤ a → a ≤ b → 0 < s →
    nu W (Ioc a b) ≤ f (exp (-a)) - f (exp (-(b + s))) + 2 / (s * W)

/-- **T7** (lower comparison of `ν_W` with `f`): `G(a) − G(b) ≤ ν_W((a − s, b]) + 2/(sW)`. -/
def T7 : Prop :=
  ∀ f : ℝ → ℝ, Erdos50.IsDistributionOfPhiRatio f → ∀ (W : ℕ) (a b s : ℝ),
    1 ≤ W → 0 ≤ a → a ≤ b → 0 < s →
    f (exp (-a)) - f (exp (-b)) ≤ nu W (Ioc (a - s) b) + 2 / (s * W)

/-- **T8** (convolution `ν_W = ν_z ∗ law(T_{z,W})`, finite form): for `z ≤ W` and every `S`,
`ν_W(S) = Σ_{E ⊂ (z, W]} w_E · ν_z(S − a_E)`. -/
def T8 : Prop :=
  ∀ z W : ℝ, z ≤ W → ∀ S : Set ℝ,
    nu W S = ∑ E ∈ (tailSet z W).powerset,
      tailWt z W E * nu z ((fun x => x + atomPos E) ⁻¹' S)

/-- **T9** (the tail law): the weights `w_E` are `≥ 0`, sum to `1`, and have mean
`Σ_E w_E a_E = ET(z, W)`. -/
def T9 : Prop :=
  ∀ z W : ℝ,
    (∀ E ∈ (tailSet z W).powerset, 0 ≤ tailWt z W E) ∧
    ∑ E ∈ (tailSet z W).powerset, tailWt z W E = 1 ∧
    ∑ E ∈ (tailSet z W).powerset, tailWt z W E * atomPos E = tailMean z W

/-- **T10** (finite (U)): `ν_z((a, b]) · (1 − ET/s) ≤ ν_W((a, b + s])` for `z ≤ W`, `s > 0`. -/
def T10 : Prop :=
  ∀ z W : ℝ, z ≤ W → ∀ a b s : ℝ, 0 < s →
    nu z (Ioc a b) * (1 - tailMean z W / s) ≤ nu W (Ioc a (b + s))

/-- **T11** (finite (a⁻) step): if `ν_z((a − t, b − t]) ≤ α + βt` for `σ < t ≤ ρ`, then
`ν_W((a, b]) ≤ ν_z((a − σ, b]) + α·ET/σ + β·ET + ET/ρ`. -/
def T11 : Prop :=
  ∀ z W : ℝ, z ≤ W → ∀ a b σ ρ α β : ℝ, 0 < σ → σ ≤ ρ → 0 ≤ α → 0 ≤ β →
    (∀ t : ℝ, σ < t → t ≤ ρ → nu z (Ioc (a - t) (b - t)) ≤ α + β * t) →
    nu W (Ioc a b) ≤ nu z (Ioc (a - σ) b) + α * tailMean z W / σ + β * tailMean z W +
      tailMean z W / ρ

/-- **T12** (prime tail, from Chebyshev): `Σ_{z<p≤W} λ(p)/p = o(1/z)` uniformly in `W`. -/
def T12 : Prop :=
  ∀ ε > (0 : ℝ), ∃ z₀ > (0 : ℝ), ∀ z W : ℝ, z₀ ≤ z → tailMean z W ≤ ε / z

/-- **T13** (derivative after `x = e^{−y}`): `G` is differentiable at `y = −log x` with
`G′(y) = −xD`, in the two-point form used below; the radius is `≤ y`, so `a, b > 0`. -/
def T13 : Prop :=
  ∀ (f : ℝ → ℝ) (x D : ℝ), x ∈ Ioo (0 : ℝ) 1 → HasDerivWithinAt f D (Icc 0 1) x →
    ∀ ε > (0 : ℝ), ∃ r > (0 : ℝ), r ≤ -log x ∧ ∀ a b : ℝ,
      |a - (-log x)| < r → |b - (-log x)| < r →
      |f (exp (-a)) - f (exp (-b)) - x * D * (b - a)| ≤ ε * (|a - (-log x)| + |b - (-log x)|)

/-- **T14** ((U) at any level `z`, after `W → ∞`): if `ET(z, W) ≤ θ` for all `W ≥ z`, then
`ν_z((a, b]) (1 − θ/s) ≤ G(a) − G(b + 2s)`. -/
def T14 : Prop :=
  ∀ f : ℝ → ℝ, Erdos50.IsDistributionOfPhiRatio f → ∀ z a b s θ : ℝ,
    0 ≤ a → a ≤ b → 0 < s → (∀ W : ℝ, z ≤ W → tailMean z W ≤ θ) →
    nu z (Ioc a b) * (1 - θ / s) ≤ f (exp (-a)) - f (exp (-(b + 2 * s)))

/-- **T15** ((a⁻) at any level `z`, after `W → ∞`). -/
def T15 : Prop :=
  ∀ f : ℝ → ℝ, Erdos50.IsDistributionOfPhiRatio f → ∀ z a b σ ρ α β θ : ℝ,
    0 ≤ a → a ≤ b → 0 < σ → σ ≤ ρ → 0 ≤ α → 0 ≤ β →
    (∀ W : ℝ, z ≤ W → tailMean z W ≤ θ) →
    (∀ t : ℝ, σ < t → t ≤ ρ → nu z (Ioc (a - σ - t) (b - t)) ≤ α + β * t) →
    f (exp (-a)) - f (exp (-b)) ≤ nu z (Ioc (a - 2 * σ) b) + α * θ / σ + β * θ + θ / ρ

/-- **T16** (crude local bound at the natural level `z = 1/v`, for (a⁻)):
`ν_{1/v}((c, d]) ≤ C (|c − y| + |d − y| + v)` near `y`. -/
def T16 : Prop :=
  ∀ f : ℝ → ℝ, Erdos50.IsDistributionOfPhiRatio f → ∀ x D : ℝ, x ∈ Ioo (0 : ℝ) 1 → 0 < D →
    HasDerivWithinAt f D (Icc 0 1) x →
    ∃ C r v₁ : ℝ, 0 ≤ C ∧ 0 < r ∧ 0 < v₁ ∧ ∀ v : ℝ, 0 < v → v < v₁ → ∀ c d : ℝ,
      -log x - r < c → c ≤ d → d < -log x + r →
      nu v⁻¹ (Ioc c d) ≤ C * (|c - (-log x)| + |d - (-log x)| + v)

/-- **T17** ((a⁺) and (b), half-open form): `ν_{1/v}((a, b]) ≤ L(b − a) + κv` on `[y − 25v, y + 25v]`. -/
def T17 : Prop :=
  ∀ f : ℝ → ℝ, Erdos50.IsDistributionOfPhiRatio f → ∀ x D : ℝ, x ∈ Ioo (0 : ℝ) 1 → 0 < D →
    HasDerivWithinAt f D (Icc 0 1) x →
    ∀ κ > (0 : ℝ), ∃ v₀ > (0 : ℝ), ∀ v : ℝ, 0 < v → v < v₀ → ∀ a b : ℝ,
      -log x - 25 * v ≤ a → a ≤ b → b ≤ -log x + 25 * v →
      nu v⁻¹ (Ioc a b) ≤ x * D * (b - a) + κ * v

/-- **T18** ((a⁻), half-open form): `ν_{1/v}((a, b]) ≥ L(b − a) − κv` on `[y − 25v, y + 25v]`. -/
def T18 : Prop :=
  ∀ f : ℝ → ℝ, Erdos50.IsDistributionOfPhiRatio f → ∀ x D : ℝ, x ∈ Ioo (0 : ℝ) 1 → 0 < D →
    HasDerivWithinAt f D (Icc 0 1) x →
    ∀ κ > (0 : ℝ), ∃ v₀ > (0 : ℝ), ∀ v : ℝ, 0 < v → v < v₀ → ∀ a b : ℝ,
      -log x - 25 * v ≤ a → a ≤ b → b ≤ -log x + 25 * v →
      x * D * (b - a) - κ * v ≤ nu v⁻¹ (Ioc a b)

/- ## Lemmas proved by the blueprint author (validation of the interfaces; no `sorry`)

`T5`, `T6`, `T7`, `T10`, `T11`, `T13`, `T14`–`T18` are proved here from their task dependencies.
What remains open is `T1`, `T2`, `T3`, `T4`, `T8`, `T9`, `T12` (see `transfer_of_flat_of_open`). -/

lemma nu_nonneg' (z : ℝ) (S : Set ℝ) : 0 ≤ nu z S := by
  have h := nu_mono_set z (empty_subset S)
  have h0 : nu z ∅ = 0 := by simp [nu]
  linarith

/-- If `X ≤ Y + c / W` for all naturals `W ≥ W₀`, with `c ≥ 0`, then `X ≤ Y`. -/
lemma le_of_forall_nat_ge {X Y c : ℝ} (W₀ : ℕ) (h : ∀ W : ℕ, W₀ ≤ W → 1 ≤ W → X ≤ Y + c / W) :
    X ≤ Y := by
  by_contra hXY
  push Not at hXY
  obtain ⟨W, hW⟩ := exists_nat_gt (max (W₀ : ℝ) (max 1 (c / (X - Y))))
  have hW1 : (1 : ℝ) < W := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hW
  have hW0 : (W₀ : ℝ) < W := lt_of_le_of_lt (le_max_left _ _) hW
  have hWc : c / (X - Y) < W := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hW
  have hpos : 0 < X - Y := by linarith
  have h1 := h W (by exact_mod_cast hW0.le) (by exact_mod_cast hW1.le)
  have hWpos : (0 : ℝ) < W := by linarith
  have : c / W < X - Y := by
    rw [div_lt_iff₀ hWpos]
    rw [div_lt_iff₀ hpos] at hWc
    linarith
  linarith


lemma atomPos_tail_nonneg (z W : ℝ) {E : Finset ℕ} (hE : E ∈ (tailSet z W).powerset) :
    0 ≤ atomPos E := by
  refine Finset.sum_nonneg fun p hp => lam_nonneg ?_
  have h1 := Finset.mem_powerset.mp hE hp
  exact Nat.prime_of_mem_primesBelow (Finset.mem_filter.mp h1).1

lemma tail_markov (h9 : T9) (z W c : ℝ) (hc : 0 < c) :
    ∑ E ∈ (tailSet z W).powerset with c < atomPos E, tailWt z W E ≤ tailMean z W / c := by
  obtain ⟨hw0, -, hwm⟩ := h9 z W
  rw [le_div_iff₀ hc, Finset.sum_mul]
  calc ∑ E ∈ (tailSet z W).powerset with c < atomPos E, tailWt z W E * c
      ≤ ∑ E ∈ (tailSet z W).powerset with c < atomPos E, tailWt z W E * atomPos E := by
        refine Finset.sum_le_sum fun E hE => ?_
        rw [Finset.mem_filter] at hE
        exact mul_le_mul_of_nonneg_left hE.2.le (hw0 E hE.1)
    _ ≤ ∑ E ∈ (tailSet z W).powerset, tailWt z W E * atomPos E := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun E hE _ => ?_
        exact mul_nonneg (hw0 E hE) (atomPos_tail_nonneg z W hE)
    _ = tailMean z W := hwm


theorem t_5 : T5 := by
  intro W n hn
  have hP : primesUpTo (W : ℝ) = Nat.primesBelow (W + 1) := by simp [primesUpTo]
  have hfil : (primesUpTo (W : ℝ)).filter (· ∣ n) = n.primeFactors.filter (· ≤ W) := by
    rw [hP]; ext p
    simp only [Finset.mem_filter, Nat.mem_primesBelow, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hp1, hp2⟩, hp3⟩; exact ⟨⟨hp2, hp3, hn⟩, by omega⟩
    · rintro ⟨⟨hp2, hp3, -⟩, hp1⟩; exact ⟨⟨by omega, hp2⟩, hp3⟩
  refine ⟨?_, ?_⟩
  · unfold smallPart tailW atomPos
    rw [hfil]
    rw [← Finset.sum_filter_add_sum_filter_not n.primeFactors (fun p => p ≤ W) (fun p => lam p)]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext p; simp only [Finset.mem_filter, not_le]
  · unfold tailW
    refine Finset.sum_nonneg fun p hp => lam_nonneg ?_
    exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1

theorem t_6 (h1 : T1) (h2 : T2) (h3 : T3) (h4 : T4) (h5 : T5) : T6 := by
  intro f hf W a b s hW ha hab hs
  have hS := h2 (W : ℝ) (Ioc a b)
  have hT := h3 f hf a (b + s) ha (by linarith)
  have hcount : ∀ N : ℕ, (((Finset.range N).filter (fun n => n = 0 ∨ s < tailW W n)).card : ℝ) ≤
      2 / (s * W) * N + 1 := by
    intro N
    have h := h4 W s hW hs N
    have hsub : (Finset.range N).filter (fun n => n = 0 ∨ s < tailW W n) ⊆
        insert 0 ((Finset.range N).filter (fun n => s < tailW W n)) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert] at hn ⊢
      rcases hn with ⟨hn, h0 | h1⟩
      · left; exact h0
      · right; exact ⟨hn, h1⟩
    have hc := (Finset.card_le_card hsub).trans
      (Finset.card_insert_le 0 ((Finset.range N).filter (fun n => s < tailW W n)))
    have hc' : (((Finset.range N).filter (fun n => n = 0 ∨ s < tailW W n)).card : ℝ) ≤
        ((Finset.range N).filter (fun n => s < tailW W n)).card + 1 := by exact_mod_cast hc
    have e : 2 * (N : ℝ) / (s * W) = 2 / (s * W) * N := by ring
    linarith
  have key := h1.2.2 {n | smallPart W n ∈ Ioc a b}
    {n | n ≠ 0 ∧ atomPos n.primeFactors ∈ Ioc a (b + s)} (fun n => n = 0 ∨ s < tailW W n)
    _ _ (2 / (s * W)) 1 hS hT hcount ?_
  · linarith [key]
  · intro n hn
    by_cases h0 : n = 0
    · right; left; exact h0
    by_cases ht : s < tailW W n
    · right; right; exact ht
    left
    push Not at ht
    obtain ⟨hsplit, hnn⟩ := h5 W n h0
    simp only [Set.mem_ofPred_eq, Set.mem_Ioc] at hn ⊢
    refine ⟨h0, ?_, ?_⟩ <;> rw [hsplit] <;> linarith [hn.1, hn.2]

theorem t_7 (h1 : T1) (h2 : T2) (h3 : T3) (h4 : T4) (h5 : T5) : T7 := by
  intro f hf W a b s hW ha hab hs
  have hS := h3 f hf a b ha hab
  have hT := h2 (W : ℝ) (Ioc (a - s) b)
  have hcount : ∀ N : ℕ, (((Finset.range N).filter (fun n => s < tailW W n)).card : ℝ) ≤
      2 / (s * W) * N + 0 := by
    intro N
    have h := h4 W s hW hs N
    have e : 2 * (N : ℝ) / (s * W) = 2 / (s * W) * N := by ring
    linarith
  have key := h1.2.2 {n : ℕ | n ≠ 0 ∧ atomPos n.primeFactors ∈ Ioc a b}
    {n | smallPart W n ∈ Ioc (a - s) b} (fun n => s < tailW W n) _ _ (2 / (s * W)) 0 hS hT
    hcount ?_
  · linarith
  · intro n hn
    simp only [Set.mem_ofPred_eq, Set.mem_Ioc] at hn
    by_cases ht : s < tailW W n
    · right; exact ht
    left
    push Not at ht
    obtain ⟨hsplit, hnn⟩ := h5 W n hn.1
    simp only [Set.mem_ofPred_eq, Set.mem_Ioc]
    constructor <;> linarith [hn.2.1, hn.2.2]

theorem t_10 (h8 : T8) (h9 : T9) : T10 := by
  intro z W hzW a b s hs
  obtain ⟨hw0, hw1, -⟩ := h9 z W
  rw [h8 z W hzW (Ioc a (b + s))]
  have hM := tail_markov h9 z W s hs
  have hsplit := Finset.sum_filter_add_sum_filter_not (tailSet z W).powerset
    (fun E => s < atomPos E) (tailWt z W)
  have hν := nu_nonneg' z (Ioc a b)
  calc nu z (Ioc a b) * (1 - tailMean z W / s)
      ≤ nu z (Ioc a b) * ∑ E ∈ (tailSet z W).powerset with ¬ s < atomPos E, tailWt z W E := by
        apply mul_le_mul_of_nonneg_left _ hν
        linarith
    _ = ∑ E ∈ (tailSet z W).powerset with ¬ s < atomPos E, tailWt z W E * nu z (Ioc a b) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ E ∈ (tailSet z W).powerset with ¬ s < atomPos E,
          tailWt z W E * nu z ((fun x => x + atomPos E) ⁻¹' Ioc a (b + s)) := by
        refine Finset.sum_le_sum fun E hE => ?_
        rw [Finset.mem_filter] at hE
        have h0 := atomPos_tail_nonneg z W hE.1
        have hle : atomPos E ≤ s := not_lt.mp hE.2
        refine mul_le_mul_of_nonneg_left (nu_mono_set z fun x hx => ?_) (hw0 E hE.1)
        simp only [mem_preimage, mem_Ioc] at hx ⊢
        constructor <;> linarith [hx.1, hx.2]
    _ ≤ ∑ E ∈ (tailSet z W).powerset,
          tailWt z W E * nu z ((fun x => x + atomPos E) ⁻¹' Ioc a (b + s)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun E hE _ => ?_
        exact mul_nonneg (hw0 E hE) (nu_nonneg' _ _)

theorem t_11 (h8 : T8) (h9 : T9) : T11 := by
  intro z W hzW a b σ ρ α β hσ hσρ hα hβ hbd
  have hρ : 0 < ρ := lt_of_lt_of_le hσ hσρ
  obtain ⟨hw0, hw1, hwm⟩ := h9 z W
  rw [h8 z W hzW (Ioc a b)]
  have hMσ := tail_markov h9 z W σ hσ
  have hMρ := tail_markov h9 z W ρ hρ
  -- pointwise bound for each atom of the tail law
  have hpt : ∀ E ∈ (tailSet z W).powerset,
      nu z ((fun x => x + atomPos E) ⁻¹' Ioc a b) ≤ nu z (Ioc (a - σ) b) +
        (if σ < atomPos E then α else 0) + β * atomPos E + (if ρ < atomPos E then 1 else 0) := by
    intro E hE
    have h0 := atomPos_tail_nonneg z W hE
    have hpre : (fun x => x + atomPos E) ⁻¹' Ioc a b = Ioc (a - atomPos E) (b - atomPos E) := by
      ext x; simp only [mem_preimage, mem_Ioc]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    rw [hpre]
    have hn1 := nu_nonneg' z (Ioc (a - σ) b)
    have hβE : 0 ≤ β * atomPos E := mul_nonneg hβ h0
    by_cases h1 : σ < atomPos E
    · by_cases h2 : ρ < atomPos E
      · rw [if_pos h1, if_pos h2]
        have := nu_le_one z (Ioc (a - atomPos E) (b - atomPos E))
        linarith
      · rw [if_pos h1, if_neg h2]
        have := hbd (atomPos E) h1 (not_lt.mp h2)
        linarith
    · have h2 : ¬ ρ < atomPos E := fun h => h1 (lt_of_le_of_lt hσρ h)
      rw [if_neg h1, if_neg h2]
      have hsub : Ioc (a - atomPos E) (b - atomPos E) ⊆ Ioc (a - σ) b := by
        intro x hx
        exact ⟨by linarith [hx.1, not_lt.mp h1], by linarith [hx.2]⟩
      have := nu_mono_set z hsub
      linarith
  calc ∑ E ∈ (tailSet z W).powerset, tailWt z W E * nu z ((fun x => x + atomPos E) ⁻¹' Ioc a b)
      ≤ ∑ E ∈ (tailSet z W).powerset, tailWt z W E * (nu z (Ioc (a - σ) b) +
        (if σ < atomPos E then α else 0) + β * atomPos E + (if ρ < atomPos E then 1 else 0)) :=
        Finset.sum_le_sum fun E hE => mul_le_mul_of_nonneg_left (hpt E hE) (hw0 E hE)
    _ = nu z (Ioc (a - σ) b) * ∑ E ∈ (tailSet z W).powerset, tailWt z W E +
        α * ∑ E ∈ (tailSet z W).powerset with σ < atomPos E, tailWt z W E +
        β * ∑ E ∈ (tailSet z W).powerset, tailWt z W E * atomPos E +
        ∑ E ∈ (tailSet z W).powerset with ρ < atomPos E, tailWt z W E := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_filter]
        congr 1
        · congr 1
          · congr 1
            · exact Finset.sum_congr rfl fun _ _ => by ring
            · exact Finset.sum_congr rfl fun E _ => by split_ifs <;> ring
          · exact Finset.sum_congr rfl fun _ _ => by ring
        · exact Finset.sum_congr rfl fun E _ => by split_ifs <;> ring
    _ ≤ nu z (Ioc (a - σ) b) * 1 + α * (tailMean z W / σ) + β * tailMean z W +
        tailMean z W / ρ := by
        rw [hw1, hwm]
        have := mul_le_mul_of_nonneg_left hMσ hα
        linarith
    _ = nu z (Ioc (a - σ) b) + α * tailMean z W / σ + β * tailMean z W + tailMean z W / ρ := by
        ring

theorem t_13 : T13 := by
  intro f x D hx hd ε hε
  have hy : 0 < -log x := by have := Real.log_neg hx.1 hx.2; linarith
  have hfx : HasDerivAt f D x := hd.hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have hex : exp (-(-log x)) = x := by rw [neg_neg, Real.exp_log hx.1]
  have hinner : HasDerivAt (fun w : ℝ => exp (-w)) (exp (-(-log x)) * (-1)) (-log x) :=
    (Real.hasDerivAt_exp (-(-log x))).comp (-log x) (hasDerivAt_neg (-log x))
  have h2 : HasDerivAt f D ((fun w : ℝ => exp (-w)) (-log x)) := by
    simp only; rw [hex]; exact hfx
  have hG := h2.comp (-log x) hinner
  rw [hex] at hG
  rw [hasDerivAt_iff_isLittleO] at hG
  have hb := hG.bound hε
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff.mp hb
  refine ⟨min r₀ (-log x), lt_min hr₀ hy, min_le_right _ _, fun a b ha hb' => ?_⟩
  have ha' := hball (show dist a (-log x) < r₀ by
    rw [Real.dist_eq]; exact lt_of_lt_of_le ha (min_le_left _ _))
  have hb'' := hball (show dist b (-log x) < r₀ by
    rw [Real.dist_eq]; exact lt_of_lt_of_le hb' (min_le_left _ _))
  simp only [Function.comp, Real.norm_eq_abs, smul_eq_mul] at ha' hb''
  calc |f (exp (-a)) - f (exp (-b)) - x * D * (b - a)|
      = |(f (exp (-a)) - f (exp (-(-log x))) - (a - -log x) * (D * (x * -1))) -
          (f (exp (-b)) - f (exp (-(-log x))) - (b - -log x) * (D * (x * -1)))| := by
        congr 1; ring
    _ ≤ |f (exp (-a)) - f (exp (-(-log x))) - (a - -log x) * (D * (x * -1))| +
          |f (exp (-b)) - f (exp (-(-log x))) - (b - -log x) * (D * (x * -1))| := abs_sub _ _
    _ ≤ ε * |a - -log x| + ε * |b - -log x| := add_le_add ha' hb''
    _ = ε * (|a - (-log x)| + |b - (-log x)|) := by ring

theorem t_14 (h6 : T6) (h10 : T10) : T14 := by
  intro f hf z a b s θ ha hab hs hθ
  obtain ⟨W₀, hW₀⟩ := exists_nat_ge z
  refine le_of_forall_nat_ge (c := 2 / s) W₀ (fun W hW hW1 => ?_)
  have hzW : z ≤ (W : ℝ) := le_trans hW₀ (by exact_mod_cast hW)
  have hET := hθ W hzW
  have hA := h10 z W hzW a b s hs
  have hB := h6 f hf W a (b + s) s hW1 ha (by linarith) hs
  have hnu := nu_nonneg' z (Ioc a b)
  have hC : nu z (Ioc a b) * (1 - θ / s) ≤ nu z (Ioc a b) * (1 - tailMean z W / s) := by
    apply mul_le_mul_of_nonneg_left _ hnu
    have : tailMean z W / s ≤ θ / s := div_le_div_of_nonneg_right hET hs.le
    linarith
  have hD : 2 / (s * W) = 2 / s / W := by rw [div_div]
  have he : b + s + s = b + 2 * s := by ring
  rw [he] at hB
  linarith

theorem t_15 (h7 : T7) (h11 : T11) : T15 := by
  intro f hf z a b σ ρ α β θ ha hab hσ hσρ hα hβ hθ hbd
  obtain ⟨W₀, hW₀⟩ := exists_nat_ge z
  have hρ : 0 < ρ := lt_of_lt_of_le hσ hσρ
  refine le_of_forall_nat_ge (c := 2 / σ) W₀ (fun W hW hW1 => ?_)
  have hzW : z ≤ (W : ℝ) := le_trans hW₀ (by exact_mod_cast hW)
  have hET := hθ W hzW
  have hA := h7 f hf W a b σ hW1 ha hab hσ
  have hB := h11 z W hzW (a - σ) b σ ρ α β hσ hσρ hα hβ hbd
  have he : a - σ - σ = a - 2 * σ := by ring
  rw [he] at hB
  have e1 : α * tailMean z W / σ ≤ α * θ / σ :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hET hα) hσ.le
  have e2 : β * tailMean z W ≤ β * θ := mul_le_mul_of_nonneg_left hET hβ
  have e3 : tailMean z W / ρ ≤ θ / ρ := div_le_div_of_nonneg_right hET hρ.le
  have hD : 2 / (σ * W) = 2 / σ / W := by rw [div_div]
  linarith

theorem t_16 (h12 : T12) (h13 : T13) (h14 : T14) : T16 := by
  intro f hf x D hx hD hd
  have hy : 0 < -log x := by have := Real.log_neg hx.1 hx.2; linarith
  have hL : 0 < x * D := mul_pos hx.1 hD
  obtain ⟨r₀, hr₀, hr₀y, hG⟩ := h13 f x D hx hd 1 one_pos
  obtain ⟨z₀, hz₀, hT⟩ := h12 (1 / 2) (by norm_num)
  refine ⟨4 * (x * D + 1), r₀ / 2, min (1 / z₀) (r₀ / 4), by positivity, by positivity,
    by positivity, ?_⟩
  intro v hv hvv c d hc hcd hd'
  have hv1 : v < 1 / z₀ := lt_of_lt_of_le hvv (min_le_left _ _)
  have hv2 : v < r₀ / 4 := lt_of_lt_of_le hvv (min_le_right _ _)
  have hz : z₀ ≤ v⁻¹ := by
    rw [le_inv_comm₀ hz₀ hv]; rw [one_div] at hv1; exact hv1.le
  have hθ : ∀ W : ℝ, v⁻¹ ≤ W → tailMean v⁻¹ W ≤ 1 / 2 * v := by
    intro W _
    have := hT v⁻¹ W hz
    rwa [div_inv_eq_mul] at this
  have hc0 : 0 ≤ c := by linarith
  have hU := h14 f hf v⁻¹ c d v (1 / 2 * v) hc0 hcd hv hθ
  have h12v : 1 / 2 * v / v = 1 / 2 := by field_simp
  rw [h12v] at hU
  have hcy : |c - (-log x)| < r₀ := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hdy : |d + 2 * v - (-log x)| < r₀ := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hGcd := le_trans (le_abs_self _) (hG c (d + 2 * v) hcy hdy)
  have h1 : |d + 2 * v - (-log x)| ≤ |d - (-log x)| + 2 * v := by
    calc |d + 2 * v - (-log x)| = |(d - (-log x)) + 2 * v| := by ring_nf
      _ ≤ |d - (-log x)| + |2 * v| := abs_add_le _ _
      _ = |d - (-log x)| + 2 * v := by rw [abs_of_pos (by linarith : (0 : ℝ) < 2 * v)]
  have h2 : d - c ≤ |c - (-log x)| + |d - (-log x)| := by
    have := neg_abs_le (c - (-log x)); have := le_abs_self (d - (-log x)); linarith
  have h3 : x * D * (d + 2 * v - c) ≤ x * D * (|c - (-log x)| + |d - (-log x)| + 2 * v) :=
    mul_le_mul_of_nonneg_left (by linarith) hL.le
  have hA : 0 ≤ |c - (-log x)| + |d - (-log x)| := by positivity
  have hν0 := nu_nonneg' v⁻¹ (Ioc c d)
  nlinarith

theorem t_17 (h12 : T12) (h13 : T13) (h14 : T14) : T17 := by
  intro f hf x D hx hD hd κ hκ
  have hy : 0 < -log x := by have := Real.log_neg hx.1 hx.2; linarith
  have hL : 0 < x * D := mul_pos hx.1 hD
  obtain ⟨κ', hκ'0, hκ'1, hLκ'⟩ : ∃ κ' : ℝ, 0 < κ' ∧ κ' ≤ 1 ∧ 2 * (x * D) * κ' ≤ κ / 3 := by
    refine ⟨min 1 (κ / (6 * (x * D))), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
    have : min 1 (κ / (6 * (x * D))) ≤ κ / (6 * (x * D)) := min_le_right _ _
    calc 2 * (x * D) * min 1 (κ / (6 * (x * D))) ≤ 2 * (x * D) * (κ / (6 * (x * D))) := by
          gcongr
      _ = κ / 3 := by
        have key : ∀ Y : ℝ, 0 < Y → 2 * Y * (κ / (6 * Y)) = κ / 3 := fun Y hY => by
          field_simp; ring
        exact key _ hL
  obtain ⟨r, hr, hry, hG⟩ := h13 f x D hx hd (κ / 156) (by positivity)
  obtain ⟨δ, hδ0, hδ1, hδκ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ 2 * δ * (50 * (x * D) + κ) ≤ κ / 3 := by
    refine ⟨min (1 / 2) (κ / (6 * (50 * (x * D) + κ))), lt_min (by norm_num) (by positivity),
      min_le_left _ _, ?_⟩
    have : min (1 / 2) (κ / (6 * (50 * (x * D) + κ))) ≤ κ / (6 * (50 * (x * D) + κ)) :=
      min_le_right _ _
    calc 2 * min (1 / 2) (κ / (6 * (50 * (x * D) + κ))) * (50 * (x * D) + κ)
        ≤ 2 * (κ / (6 * (50 * (x * D) + κ))) * (50 * (x * D) + κ) := by gcongr
      _ = κ / 3 := by
        have key : ∀ Y : ℝ, 0 < Y → 2 * (κ / (6 * Y)) * Y = κ / 3 := fun Y hY => by
          field_simp; ring
        exact key _ (by positivity)
  obtain ⟨z₀, hz₀, hT⟩ := h12 (δ * κ') (by positivity)
  refine ⟨min (1 / z₀) (min (r / 27) ((-log x) / 26)), by positivity, ?_⟩
  intro v hv hvv a b ha hab hb
  have hv1 : v < 1 / z₀ := lt_of_lt_of_le hvv (min_le_left _ _)
  have hv2 : v < r / 27 := lt_of_lt_of_le hvv (le_trans (min_le_right _ _) (min_le_left _ _))
  have hv3 : v < (-log x) / 26 :=
    lt_of_lt_of_le hvv (le_trans (min_le_right _ _) (min_le_right _ _))
  have hz : z₀ ≤ v⁻¹ := by
    rw [le_inv_comm₀ hz₀ hv]; rw [one_div] at hv1; exact hv1.le
  have hθ : ∀ W : ℝ, v⁻¹ ≤ W → tailMean v⁻¹ W ≤ δ * κ' * v := by
    intro W _
    have := hT v⁻¹ W hz
    rwa [div_inv_eq_mul] at this
  have hs : 0 < κ' * v := mul_pos hκ'0 hv
  have ha0 : 0 ≤ a := by linarith
  have hU := h14 f hf v⁻¹ a b (κ' * v) (δ * κ' * v) ha0 hab hs hθ
  have hθs : δ * κ' * v / (κ' * v) = δ := by field_simp
  rw [hθs] at hU
  have hκ'v : κ' * v ≤ v := by nlinarith
  have hay : |a - (-log x)| ≤ 25 * v := abs_le.mpr ⟨by linarith, by linarith⟩
  have hby : |b + 2 * (κ' * v) - (-log x)| ≤ 27 * v := abs_le.mpr ⟨by linarith, by linarith⟩
  have hGab := hG a (b + 2 * (κ' * v)) (by linarith) (by linarith)
  have hGab' := le_trans (le_abs_self _) hGab
  have hε : κ / 156 * (|a - (-log x)| + |b + 2 * (κ' * v) - (-log x)|) ≤ κ / 156 * (52 * v) := by
    gcongr; linarith
  have hLκ'v : 2 * (x * D) * κ' * v ≤ κ / 3 * v := mul_le_mul_of_nonneg_right hLκ' hv.le
  -- X := L (b - a) + 2κv/3
  have hX : f (exp (-a)) - f (exp (-(b + 2 * (κ' * v)))) ≤ x * D * (b - a) + 2 * κ * v / 3 := by
    nlinarith
  have hν0 := nu_nonneg' v⁻¹ (Ioc a b)
  have h2X : nu v⁻¹ (Ioc a b) ≤ 2 * (x * D * (b - a) + 2 * κ * v / 3) := by nlinarith
  have hXb : x * D * (b - a) + 2 * κ * v / 3 ≤ (50 * (x * D) + κ) * v := by
    have : x * D * (b - a) ≤ x * D * (50 * v) := mul_le_mul_of_nonneg_left (by linarith) hL.le
    nlinarith
  have hνδ : nu v⁻¹ (Ioc a b) * δ ≤ κ * v / 3 := by
    calc nu v⁻¹ (Ioc a b) * δ ≤ 2 * (x * D * (b - a) + 2 * κ * v / 3) * δ :=
          mul_le_mul_of_nonneg_right h2X hδ0.le
      _ ≤ 2 * ((50 * (x * D) + κ) * v) * δ := by gcongr
      _ = (2 * δ * (50 * (x * D) + κ)) * v := by ring
      _ ≤ κ / 3 * v := mul_le_mul_of_nonneg_right hδκ hv.le
      _ = κ * v / 3 := by ring
  nlinarith

theorem t_18 (h12 : T12) (h13 : T13) (h15 : T15) (h16 : T16) : T18 := by
  intro f hf x D hx hD hd κ hκ
  have hy : 0 < -log x := by have := Real.log_neg hx.1 hx.2; linarith
  have hL : 0 < x * D := mul_pos hx.1 hD
  obtain ⟨C, r₁, v₁, hC, hr₁, hv₁, HC⟩ := h16 f hf x D hx hD hd
  obtain ⟨κ', hκ'0, hκ'1, hLκ'⟩ : ∃ κ' : ℝ, 0 < κ' ∧ κ' ≤ 1 ∧ 2 * (x * D) * κ' ≤ κ / 4 := by
    refine ⟨min 1 (κ / (8 * (x * D))), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
    have : min 1 (κ / (8 * (x * D))) ≤ κ / (8 * (x * D)) := min_le_right _ _
    calc 2 * (x * D) * min 1 (κ / (8 * (x * D))) ≤ 2 * (x * D) * (κ / (8 * (x * D))) := by
          gcongr
      _ = κ / 4 := by
        have key : ∀ Y : ℝ, 0 < Y → 2 * Y * (κ / (8 * Y)) = κ / 4 := fun Y hY => by
          field_simp; ring
        exact key _ hL
  obtain ⟨r₂, hr₂, hr₂y, hG⟩ := h13 f x D hx hd (κ / 200) (by positivity)
  obtain ⟨ρ, hρ0, hρ1, hρ2⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ r₁ / 2 ∧ ρ ≤ r₂ / 2 :=
    ⟨min r₁ r₂ / 2, by positivity, by have := min_le_left r₁ r₂; linarith,
      by have := min_le_right r₁ r₂; linarith⟩
  obtain ⟨ε₁, hε₁0, hε₁⟩ : ∃ ε₁ : ℝ, 0 < ε₁ ∧ 51 * C * ε₁ / κ' + 2 * C * ε₁ + ε₁ / ρ ≤ κ / 2 := by
    have hK : 0 < 51 * C / κ' + 2 * C + 1 / ρ := by positivity
    refine ⟨κ / 2 / (51 * C / κ' + 2 * C + 1 / ρ), by positivity, le_of_eq ?_⟩
    have : 51 * C * (κ / 2 / (51 * C / κ' + 2 * C + 1 / ρ)) / κ' +
        2 * C * (κ / 2 / (51 * C / κ' + 2 * C + 1 / ρ)) + κ / 2 / (51 * C / κ' + 2 * C + 1 / ρ) / ρ
        = (κ / 2 / (51 * C / κ' + 2 * C + 1 / ρ)) * (51 * C / κ' + 2 * C + 1 / ρ) := by ring
    rw [this, div_mul_cancel₀ _ hK.ne']
  obtain ⟨z₀, hz₀, hT⟩ := h12 ε₁ hε₁0
  refine ⟨min (min (1 / z₀) v₁) (min (ρ / 26) ((-log x) / 26)), by positivity, ?_⟩
  intro v hv hvv a b ha hab hb
  have hv1 : v < 1 / z₀ := lt_of_lt_of_le hvv (le_trans (min_le_left _ _) (min_le_left _ _))
  have hv1' : v < v₁ := lt_of_lt_of_le hvv (le_trans (min_le_left _ _) (min_le_right _ _))
  have hv2 : v < ρ / 26 := lt_of_lt_of_le hvv (le_trans (min_le_right _ _) (min_le_left _ _))
  have hv3 : v < (-log x) / 26 :=
    lt_of_lt_of_le hvv (le_trans (min_le_right _ _) (min_le_right _ _))
  have hz : z₀ ≤ v⁻¹ := by
    rw [le_inv_comm₀ hz₀ hv]; rw [one_div] at hv1; exact hv1.le
  have hθ : ∀ W : ℝ, v⁻¹ ≤ W → tailMean v⁻¹ W ≤ ε₁ * v := by
    intro W _
    have := hT v⁻¹ W hz
    rwa [div_inv_eq_mul] at this
  have hν0 := nu_nonneg' v⁻¹ (Ioc a b)
  have hLκ'v : 2 * (x * D) * κ' * v ≤ κ / 4 * v := mul_le_mul_of_nonneg_right hLκ' hv.le
  have hκv : 0 < κ * v := mul_pos hκ hv
  by_cases hcase : b - a < 2 * (κ' * v)
  · have : x * D * (b - a) ≤ x * D * (2 * (κ' * v)) := mul_le_mul_of_nonneg_left hcase.le hL.le
    nlinarith
  · push Not at hcase
    obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = κ' * v := ⟨_, rfl⟩
    rw [← hσdef] at hcase
    have hσ : 0 < σ := by rw [hσdef]; exact mul_pos hκ'0 hv
    have hσv : σ ≤ v := by rw [hσdef]; nlinarith
    have hσρ : σ ≤ ρ := by linarith
    have ha' : 0 ≤ a + 2 * σ := by linarith
    have hab' : a + 2 * σ ≤ b := by linarith
    have hbd : ∀ t : ℝ, σ < t → t ≤ ρ →
        nu v⁻¹ (Ioc (a + 2 * σ - σ - t) (b - t)) ≤ 51 * C * v + 2 * C * t := by
      intro t ht1 ht2
      have hc1 : -log x - r₁ < a + 2 * σ - σ - t := by linarith
      have hc2 : a + 2 * σ - σ - t ≤ b - t := by linarith
      have hc3 : b - t < -log x + r₁ := by linarith
      have hH := HC v hv hv1' _ _ hc1 hc2 hc3
      have e1 : |a + 2 * σ - σ - t - (-log x)| ≤ 25 * v + t :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have e2 : |b - t - (-log x)| ≤ 25 * v + t := abs_le.mpr ⟨by linarith, by linarith⟩
      calc nu v⁻¹ (Ioc (a + 2 * σ - σ - t) (b - t))
          ≤ C * (|a + 2 * σ - σ - t - (-log x)| + |b - t - (-log x)| + v) := hH
        _ ≤ C * ((25 * v + t) + (25 * v + t) + v) := by gcongr
        _ = 51 * C * v + 2 * C * t := by ring
    have hL15 := h15 f hf v⁻¹ (a + 2 * σ) b σ ρ (51 * C * v) (2 * C) (ε₁ * v) ha' hab' hσ hσρ
      (by positivity) (by positivity) hθ hbd
    have he : a + 2 * σ - 2 * σ = a := by ring
    rw [he] at hL15
    have herr : 51 * C * v * (ε₁ * v) / σ + 2 * C * (ε₁ * v) + ε₁ * v / ρ ≤ κ / 2 * v := by
      have h1 : 51 * C * v * (ε₁ * v) / σ = 51 * C * ε₁ / κ' * v := by
        rw [hσdef]; field_simp
      rw [h1]
      calc 51 * C * ε₁ / κ' * v + 2 * C * (ε₁ * v) + ε₁ * v / ρ
          = (51 * C * ε₁ / κ' + 2 * C * ε₁ + ε₁ / ρ) * v := by ring
        _ ≤ κ / 2 * v := mul_le_mul_of_nonneg_right hε₁ hv.le
    have hay : |a + 2 * σ - (-log x)| ≤ 25 * v := abs_le.mpr ⟨by linarith, by linarith⟩
    have hby : |b - (-log x)| ≤ 25 * v := abs_le.mpr ⟨by linarith, by linarith⟩
    have hGab := hG (a + 2 * σ) b (by linarith) (by linarith)
    have hX := neg_le_of_abs_le hGab
    have hε : κ / 200 * (|a + 2 * σ - (-log x)| + |b - (-log x)|) ≤ κ / 200 * (50 * v) := by
      gcongr; linarith
    have hLσ : 2 * (x * D) * σ ≤ κ / 4 * v := by rw [hσdef]; linarith [hLκ'v]
    linarith

/- ## Assembly (proved, no `sorry`) -/

/-- The glue: (P2) and (P1) for all four interval types from the half-open bounds `T17`, `T18`. -/
theorem transfer_of_T17_T18 (h17 : T17) (h18 : T18) :
    ∀ f : ℝ → ℝ, Erdos50.IsDistributionOfPhiRatio f → ∀ x D : ℝ, x ∈ Ioo (0 : ℝ) 1 → 0 < D →
      HasDerivWithinAt f D (Icc 0 1) x → TransferAt (-log x) (x * D) := by
  intro f hf x D hx hD hd κ hκ
  have hL : 0 < x * D := mul_pos hx.1 hD
  obtain ⟨v₁, hv₁, H1⟩ := h17 f hf x D hx hD hd (κ / 200) (by positivity)
  obtain ⟨v₂, hv₂, H2⟩ := h18 f hf x D hx hD hd (κ / 200) (by positivity)
  refine ⟨min v₁ v₂, lt_min hv₁ hv₂, fun v hv hvv => ?_⟩
  have hv1 : v < v₁ := lt_of_lt_of_le hvv (min_le_left _ _)
  have hv2 : v < v₂ := lt_of_lt_of_le hvv (min_le_right _ _)
  have hκv : 0 < κ * v := mul_pos hκ hv
  -- a small `η > 0` with `η ≤ v` and `L η ≤ κ v / 200`
  set η : ℝ := min v (κ * v / (200 * (x * D))) with hη
  have hη0 : 0 < η := lt_min hv (by positivity)
  have hηv : η ≤ v := min_le_left _ _
  have hηL : x * D * η ≤ κ * v / 200 := by
    have h1 : η ≤ κ * v / (200 * (x * D)) := min_le_right _ _
    calc x * D * η ≤ x * D * (κ * v / (200 * (x * D))) := mul_le_mul_of_nonneg_left h1 hL.le
      _ = κ * v / 200 := by
        have hx0 : x ≠ 0 := hx.1.ne'
        have hD0 : D ≠ 0 := hD.ne'
        field_simp
  refine ⟨fun x' hx' => ?_, fun s t J hJ hJsub hlen1 hlen2 => ?_⟩
  · -- (P2): an atom is inside a short half-open interval
    have hx'1 := (abs_lt.mp hx').1
    have hx'2 := (abs_lt.mp hx').2
    have hsub : ({x'} : Set ℝ) ⊆ Ioc (x' - η) x' := by
      intro p hp
      rw [mem_singleton_iff] at hp
      subst hp
      exact ⟨by linarith, le_rfl⟩
    have hb := H1 v hv hv1 (x' - η) x' (by linarith) (by linarith) (by linarith)
    calc nu v⁻¹ {x'} ≤ nu v⁻¹ (Ioc (x' - η) x') := nu_mono_set _ hsub
      _ ≤ x * D * (x' - (x' - η)) + κ / 200 * v := hb
      _ ≤ κ * v := by
        have : x' - (x' - η) = η := by ring
        rw [this]; linarith
  · -- (P1): sandwich `J` between half-open intervals
    have hv100 : 0 < v / 100 := by positivity
    have hst : s < t := by linarith
    have hJ12 : Ioo s t ⊆ J ∧ J ⊆ Icc s t := by
      simp only [ivls, mem_insert_iff, mem_singleton_iff] at hJ
      rcases hJ with rfl | rfl | rfl | rfl
      · exact ⟨Ioo_subset_Icc_self, subset_rfl⟩
      · exact ⟨Ioo_subset_Ico_self, Ico_subset_Icc_self⟩
      · exact ⟨Ioo_subset_Ioc_self, Ioc_subset_Icc_self⟩
      · exact ⟨subset_rfl, Ioo_subset_Icc_self⟩
    obtain ⟨hs, ht⟩ := (Ioo_subset_Ioo_iff hst).mp (hJ12.1.trans hJsub)
    set η' : ℝ := min η ((t - s) / 2) with hη'
    have hη'0 : 0 < η' := lt_min hη0 (by linarith)
    have hη'η : η' ≤ η := min_le_left _ _
    have hη'ts : η' ≤ (t - s) / 2 := min_le_right _ _
    have hLη' : x * D * η' ≤ κ * v / 200 :=
      le_trans (mul_le_mul_of_nonneg_left hη'η hL.le) hηL
    have hκlen : κ * (v / 100) ≤ κ * (t - s) := mul_le_mul_of_nonneg_left hlen1 hκ.le
    have hup : nu v⁻¹ J ≤ x * D * (t - s) + κ * (t - s) := by
      have hsub : J ⊆ Ioc (s - η') t := fun p hp => by
        have := hJ12.2 hp
        exact ⟨by linarith [this.1], this.2⟩
      have hb := H1 v hv hv1 (s - η') t (by linarith) (by linarith) (by linarith)
      calc nu v⁻¹ J ≤ nu v⁻¹ (Ioc (s - η') t) := nu_mono_set _ hsub
        _ ≤ x * D * (t - (s - η')) + κ / 200 * v := hb
        _ ≤ x * D * (t - s) + κ * (t - s) := by linarith
    have hlow : x * D * (t - s) - κ * (t - s) ≤ nu v⁻¹ J := by
      have hsub : Ioc s (t - η') ⊆ J := fun p hp => hJ12.1 ⟨hp.1, by linarith [hp.2]⟩
      have hb := H2 v hv hv2 s (t - η') (by linarith) (by linarith) (by linarith)
      calc x * D * (t - s) - κ * (t - s) ≤ x * D * (t - η' - s) - κ / 200 * v := by linarith
        _ ≤ nu v⁻¹ (Ioc s (t - η')) := hb
        _ ≤ nu v⁻¹ J := nu_mono_set _ hsub
    rw [abs_sub_le_iff]
    constructor <;> linarith

/-- **The requested assembly**: `T0 → … → T18 → transfer_of_flat` (∀-closed).  Its proof uses `T17`
and `T18` directly; how `T17`, `T18` follow from the other lemmas is recorded (and checked) by the
task signatures in `transfer_of_flat_of_tasks` below. -/
theorem transfer_of_flat_of_lemmas :
    T0 → T1 → T2 → T3 → T4 → T5 → T6 → T7 → T8 → T9 → T10 → T11 → T12 → T13 → T14 → T15 →
    T16 → T17 → T18 →
    ∀ f : ℝ → ℝ, Erdos50.IsDistributionOfPhiRatio f → ∀ x D : ℝ, x ∈ Ioo (0 : ℝ) 1 → 0 < D →
      HasDerivWithinAt f D (Icc 0 1) x → TransferAt (-log x) (x * D) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h17 h18
  exact transfer_of_T17_T18 h17 h18

/-- **The dependency graph closes**: each hypothesis `tk` has exactly the signature of the theorem
`t_k` of the task files (dependencies `→ T_k`); only `T0` (= `pattern_density`, proved) and the
leaves are assumed outright. -/
theorem transfer_of_flat_of_tasks
    (t0 : T0) (t1 : T1) (t2 : T0 → T1 → T2) (t3 : T1 → T3) (t4 : T4) (t5 : T5)
    (t6 : T1 → T2 → T3 → T4 → T5 → T6) (t7 : T1 → T2 → T3 → T4 → T5 → T7)
    (t8 : T8) (t9 : T9) (t10 : T8 → T9 → T10) (t11 : T8 → T9 → T11)
    (t12 : T12) (t13 : T13) (t14 : T6 → T10 → T14) (t15 : T7 → T11 → T15)
    (t16 : T12 → T13 → T14 → T16) (t17 : T12 → T13 → T14 → T17)
    (t18 : T12 → T13 → T15 → T16 → T18) :
    ∀ f : ℝ → ℝ, Erdos50.IsDistributionOfPhiRatio f → ∀ x D : ℝ, x ∈ Ioo (0 : ℝ) 1 → 0 < D →
      HasDerivWithinAt f D (Icc 0 1) x → TransferAt (-log x) (x * D) := by
  have h2 := t2 t0 t1
  have h3 := t3 t1
  have h6 := t6 t1 h2 h3 t4 t5
  have h7 := t7 t1 h2 h3 t4 t5
  have h10 := t10 t8 t9
  have h11 := t11 t8 t9
  have h14 := t14 h6 h10
  have h15 := t15 h7 h11
  have h16 := t16 t12 t13 h14
  have h17 := t17 t12 t13 h14
  have h18 := t18 t12 t13 h15 h16
  exact transfer_of_flat_of_lemmas t0 t1 h2 h3 t4 t5 h6 h7 t8 t9 h10 h11 t12 t13 h14 h15 h16
    h17 h18

/-- **What remains open.**  With `t_5`, `t_6`, `t_7`, `t_10`, `t_11`, `t_13`–`t_18` (proved above),
`transfer_of_flat` follows from `T1`, `T2`, `T3`, `T4`, `T8`, `T9`, `T12` alone. -/
theorem transfer_of_flat_of_open : T1 → T2 → T3 → T4 → T8 → T9 → T12 →
    ∀ f : ℝ → ℝ, Erdos50.IsDistributionOfPhiRatio f → ∀ x D : ℝ, x ∈ Ioo (0 : ℝ) 1 → 0 < D →
      HasDerivWithinAt f D (Icc 0 1) x → TransferAt (-log x) (x * D) := by
  intro h1 h2 h3 h4 h8 h9 h12
  have h5 := t_5
  have h13 := t_13
  have h6 := t_6 h1 h2 h3 h4 h5
  have h7 := t_7 h1 h2 h3 h4 h5
  have h10 := t_10 h8 h9
  have h11 := t_11 h8 h9
  have h14 := t_14 h6 h10
  have h15 := t_15 h7 h11
  have h16 := t_16 h12 h13 h14
  have h17 := t_17 h12 h13 h14
  have h18 := t_18 h12 h13 h15 h16
  exact transfer_of_T17_T18 h17 h18

/-- **Final plug-in** (the form the open tasks will deliver): `t0 = pattern_density`,
`t1 : T1`, `t2 : T0 → T1 → T2`, `t3 : T1 → T3`, `t4 : T4`, `t8 : T8`, `t9 : T9`, `t12 : T12`.
The conclusion is literally `E50.TransferLemma`. -/
theorem transfer_of_flat_of_open_tasks (t0 : T0) (t1 : T1) (t2 : T0 → T1 → T2) (t3 : T1 → T3)
    (t4 : T4) (t8 : T8) (t9 : T9) (t12 : T12) :
    ∀ f : ℝ → ℝ, Erdos50.IsDistributionOfPhiRatio f → ∀ x D : ℝ, x ∈ Ioo (0 : ℝ) 1 → 0 < D →
      HasDerivWithinAt f D (Icc 0 1) x → TransferAt (-log x) (x * D) :=
  transfer_of_flat_of_open t1 (t2 t0 t1) (t3 t1) t4 t8 t9 t12

end Transfer

end E50

/-! ## T0: `pattern_density` (proved separately, verified) -/
section PatternDensity
open Classical in
lemma crt_count (f : ℕ → Prop) : ∀ Q : Finset ℕ, (∀ p ∈ Q, p.Prime) →
    ((Finset.range (∏ p ∈ Q, p)).filter (fun r => ∀ p ∈ Q, (p ∣ r ↔ f p))).card
      = ∏ p ∈ Q, (if f p then 1 else p - 1) := by
  intro Q
  induction Q using Finset.induction_on with
  | empty => intro _; simp
  | insert q Q' hq ih =>
    intro hP
    have hqp : q.Prime := hP q (Finset.mem_insert_self _ _)
    have hP' : ∀ p ∈ Q', p.Prime := fun p hp => hP p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert hq, Finset.prod_insert hq, ← ih hP']
    set M := ∏ p ∈ Q', p with hM
    have hcop : Nat.Coprime q M := by
      apply Nat.Coprime.prod_right
      intro i hi
      exact (Nat.coprime_primes hqp (hP' i hi)).2 (fun h => hq (h ▸ hi))
    have hM0 : M ≠ 0 := Finset.prod_ne_zero_iff.2 (fun p hp => (hP' p hp).ne_zero)
    have hq0 : q ≠ 0 := hqp.ne_zero
    have hA : ((Finset.range q).filter (fun a => (q ∣ a ↔ f q))).card
        = (if f q then 1 else q - 1) := by
      have key : ∀ a, a < q → (q ∣ a ↔ a = 0) := fun a ha =>
        ⟨fun h => Nat.eq_zero_of_dvd_of_lt h ha, fun h => h ▸ dvd_zero q⟩
      by_cases hf : f q
      · have : (Finset.range q).filter (fun a => (q ∣ a ↔ f q)) = {0} := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, hf, iff_true]
          constructor
          · rintro ⟨h1, h2⟩; exact (key a h1).1 h2
          · rintro rfl; exact ⟨Nat.pos_of_ne_zero hq0, dvd_zero q⟩
        rw [this, if_pos hf]; rfl
      · have : (Finset.range q).filter (fun a => (q ∣ a ↔ f q)) = (Finset.range q).erase 0 := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase, hf, iff_false]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨fun h => h2 (h ▸ dvd_zero q), h1⟩
          · rintro ⟨h1, h2⟩; exact ⟨h2, fun h => h1 ((key a h2).1 h)⟩
        rw [this, if_neg hf, Finset.card_erase_of_mem (by simp [Nat.pos_of_ne_zero hq0]),
          Finset.card_range]
    rw [← hA, ← Finset.card_product]
    refine Finset.card_nbij' (fun r => (r % q, r % M))
      (fun x => (Nat.chineseRemainder hcop x.1 x.2 : ℕ)) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq,
        Finset.mem_insert, forall_eq_or_imp] at hr
      simp only [Finset.coe_product, Finset.coe_filter, Finset.mem_range, Set.mem_prod,
        Set.mem_setOf_eq]
      refine ⟨⟨Nat.mod_lt _ (Nat.pos_of_ne_zero hq0), ?_⟩, Nat.mod_lt _ (Nat.pos_of_ne_zero hM0),
        fun p hp => ?_⟩
      · rw [Nat.dvd_mod_iff (dvd_refl q)]; exact hr.2.1
      · rw [Nat.dvd_mod_iff (Finset.dvd_prod_of_mem (fun p => p) hp)]; exact hr.2.2 p hp
    · intro x hx
      simp only [Finset.coe_product, Finset.coe_filter, Finset.mem_range, Set.mem_prod,
        Set.mem_setOf_eq] at hx
      obtain ⟨⟨ha, haq⟩, hb, hbp⟩ := hx
      have hprop := (Nat.chineseRemainder hcop x.1 x.2).prop
      have h1 : (Nat.chineseRemainder hcop x.1 x.2 : ℕ) % q = x.1 := by
        rw [hprop.1]; exact Nat.mod_eq_of_lt ha
      have h2 : (Nat.chineseRemainder hcop x.1 x.2 : ℕ) % M = x.2 := by
        rw [hprop.2]; exact Nat.mod_eq_of_lt hb
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq,
        Finset.mem_insert, forall_eq_or_imp]
      refine ⟨Nat.chineseRemainder_lt_mul hcop _ _ hq0 hM0, ?_, fun p hp => ?_⟩
      · rw [← Nat.dvd_mod_iff (dvd_refl q), h1]; exact haq
      · rw [← Nat.dvd_mod_iff (Finset.dvd_prod_of_mem (fun p => p) hp), h2]; exact hbp p hp
    · intro r hr
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hr
      have hprop := (Nat.chineseRemainder hcop (r % q) (r % M)).prop
      have : (Nat.chineseRemainder hcop (r % q) (r % M) : ℕ) ≡ r [MOD q * M] := by
        rw [← Nat.modEq_and_modEq_iff_modEq_mul hcop]
        exact ⟨hprop.1.trans (Nat.mod_modEq r q), hprop.2.trans (Nat.mod_modEq r M)⟩
      rw [Nat.ModEq, Nat.mod_eq_of_lt hr.1,
        Nat.mod_eq_of_lt (Nat.chineseRemainder_lt_mul hcop _ _ hq0 hM0)] at this
      exact this
    · intro x hx
      simp only [Finset.coe_product, Finset.coe_filter, Finset.mem_range, Set.mem_prod,
        Set.mem_setOf_eq] at hx
      obtain ⟨⟨ha, haq⟩, hb, hbp⟩ := hx
      have hprop := (Nat.chineseRemainder hcop x.1 x.2).prop
      have h1 : (Nat.chineseRemainder hcop x.1 x.2 : ℕ) % q = x.1 := by
        rw [hprop.1]; exact Nat.mod_eq_of_lt ha
      have h2 : (Nat.chineseRemainder hcop x.1 x.2 : ℕ) % M = x.2 := by
        rw [hprop.2]; exact Nat.mod_eq_of_lt hb
      ext <;> simp [h1, h2]

lemma periodic_density (S : Set ℕ) [DecidablePred (· ∈ S)] (N c : ℕ) (hN : 0 < N) (hper : ∀ n, n ∈ S ↔ n % N ∈ S)
    (hc : ((Finset.range N).filter (· ∈ S)).card = c) :
    S.HasDensity ((c : ℝ) / N) := by
  have hcount : ∀ b, Nat.count (· ∈ S) b = ((Finset.range b).filter (· ∈ S)).card :=
    fun b => Nat.count_eq_card_filter_range _ _
  have hN' : Nat.count (· ∈ S) N = c := by rw [hcount, hc]
  have hshift : ∀ k b, Nat.count (fun j => N * k + j ∈ S) b = Nat.count (· ∈ S) b := by
    intro k b
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    congr 1
    apply Finset.filter_congr
    intro j _
    rw [hper (N * k + j), hper j]
    simp [Nat.mul_add_mod]
  have hmul : ∀ k, Nat.count (· ∈ S) (N * k) = k * c := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, Nat.count_add, ih, hshift, hN']; ring
  have hcN : c ≤ N := by
    rw [← hN']; exact Nat.count_le _
  have hform : ∀ b, Nat.count (· ∈ S) b = (b / N) * c + Nat.count (· ∈ S) (b % N) := by
    intro b
    conv_lhs => rw [← Nat.div_add_mod b N, Nat.count_add, hmul, hshift]
  have hpd : ∀ b, S.partialDensity Set.univ b = (Nat.count (· ∈ S) b : ℝ) / b := by
    intro b
    unfold Set.partialDensity
    have h1 : (S ∩ Set.univ ∩ Set.Iio b) = ↑((Finset.range b).filter (· ∈ S)) := by
      ext x; simp [and_comm]
    have h2 : (Set.univ ∩ Set.Iio b : Set ℕ).ncard = b := by simp
    rw [h1, h2, Set.ncard_coe_finset, hcount]
  unfold Set.HasDensity
  simp_rw [hpd]
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have t1 : Filter.Tendsto (fun b : ℕ => (c : ℝ) / N - (c : ℝ) / b) Filter.atTop (nhds ((c : ℝ) / N)) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (c : ℝ))
  have t2 : Filter.Tendsto (fun b : ℕ => (c : ℝ) / N + (N : ℝ) / b) Filter.atTop (nhds ((c : ℝ) / N)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (N : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' t1 t2 ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with b hb
    have hbr : (0 : ℝ) < b := by exact_mod_cast hb
    rw [div_sub_div _ _ hNr.ne' hbr.ne', div_le_div_iff₀ (by positivity) hbr]
    have h1 : N * (b / N) ≤ b := Nat.mul_div_le b N
    have h2 : b < N * (b / N) + N := by
      have := Nat.mod_lt b hN
      have := Nat.div_add_mod b N
      omega
    have h3 : (b : ℝ) < N * ((b / N : ℕ) : ℝ) + N := by exact_mod_cast h2
    have h4 : ((b / N : ℕ) : ℝ) * c ≤ Nat.count (· ∈ S) b := by
      have := hform b
      have : (b / N) * c ≤ Nat.count (· ∈ S) b := by omega
      exact_mod_cast this
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
    have hq0 : (0 : ℝ) ≤ ((b / N : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right h3.le hc0, mul_nonneg hq0 hc0,
      mul_le_mul_of_nonneg_left h4 hNr.le]
  · filter_upwards [Filter.eventually_ge_atTop 1] with b hb
    have hbr : (0 : ℝ) < b := by exact_mod_cast hb
    rw [div_add_div _ _ hNr.ne' hbr.ne', div_le_div_iff₀ hbr (by positivity)]
    have h1 : N * (b / N) ≤ b := Nat.mul_div_le b N
    have h1' : N * ((b / N : ℕ) : ℝ) ≤ b := by exact_mod_cast h1
    have h5 : Nat.count (· ∈ S) (b % N) ≤ N := (Nat.count_le _).trans (Nat.mod_lt b hN).le
    have h4 : (Nat.count (· ∈ S) b : ℝ) ≤ ((b / N : ℕ) : ℝ) * c + N := by
      have := hform b
      have : Nat.count (· ∈ S) b ≤ (b / N) * c + N := by omega
      exact_mod_cast this
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right h1' hc0, mul_le_mul_of_nonneg_left h4 hNr.le]

theorem pattern_density (z : ℕ) (D : Finset ℕ) (hD : D ⊆ Nat.primesBelow (z + 1)) :
    {n : ℕ | ∀ p ∈ Nat.primesBelow (z + 1), (p ∣ n ↔ p ∈ D)}.HasDensity
      ((∏ p ∈ Nat.primesBelow (z + 1), (1 - 1 / (p : ℝ))) / ∏ p ∈ D, ((p : ℝ) - 1)) := by
  classical
  set P := Nat.primesBelow (z + 1) with hPdef
  have hPprime : ∀ p ∈ P, p.Prime := fun p hp => (Nat.mem_primesBelow.1 hp).2
  have hP2 : ∀ p ∈ P, 2 ≤ p := fun p hp => (hPprime p hp).two_le
  set N := ∏ p ∈ P, p with hN
  have hN0 : 0 < N := Finset.prod_pos (fun p hp => (hPprime p hp).pos)
  set S : Set ℕ := {n : ℕ | ∀ p ∈ P, (p ∣ n ↔ p ∈ D)} with hS
  have hper : ∀ n, n ∈ S ↔ n % N ∈ S := by
    intro n
    simp only [hS, Set.mem_setOf_eq]
    refine forall₂_congr (fun p hp => ?_)
    rw [Nat.dvd_mod_iff (Finset.dvd_prod_of_mem (fun p => p) hp)]
  have hc := crt_count (fun p => p ∈ D) P hPprime
  have hcard : ((Finset.range N).filter (· ∈ S)).card = ∏ p ∈ P, (if p ∈ D then 1 else p - 1) := by
    convert hc using 2
    · ext x; simp [hS, hN]
    · congr
  have key := periodic_density S N _ hN0 hper hcard
  convert key using 1
  have hDne : ∏ p ∈ D, ((p : ℝ) - 1) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    have := hP2 p (hD hp)
    have : (2 : ℝ) ≤ p := by exact_mod_cast this
    linarith
  rw [div_eq_div_iff hDne (by
    have : (0 : ℝ) < N := by exact_mod_cast hN0
    exact this.ne')]
  have hprodD : ∏ p ∈ D, ((p : ℝ) - 1) = ∏ p ∈ P, (if p ∈ D then ((p : ℝ) - 1) else 1) := by
    rw [Finset.prod_ite_mem, Finset.inter_eq_right.2 hD]
  rw [hprodD, hN]
  push_cast
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun p hp => ?_)
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hP2 p hp
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have h1 : (1 : ℕ) ≤ p := by have := hP2 p hp; omega
  by_cases hpD : p ∈ D
  · simp only [hpD, if_true, Nat.cast_one]
    field_simp
  · simp only [hpD, if_false, Nat.cast_sub h1, Nat.cast_one]
    field_simp
end PatternDensity

/-! ## Task 1 (proved separately, verified) -/
section TransferTask1
open E50 E50.Transfer

/- ## TASK 1: T1: generic density algebra (density bookkeeping)

Sketch.  `S.HasDensity α` unfolds to `Tendsto (fun N => S.partialDensity univ N) atTop (𝓝 α)` and
`partialDensity S univ N = (S ∩ univ ∩ Iio N).ncard / (univ ∩ Iio N).ncard`; the denominator is `N`
(e.g. `univ ∩ Iio N = ↑(Finset.range N)`, `Set.ncard_coe_finset`); all sets `X ∩ Iio N` are finite
(`Set.finite_Iio`).
 (a) Disjoint: `(S ∪ T) ∩ Iio N = (S ∩ Iio N) ∪ (T ∩ Iio N)` disjointly, `Set.ncard_union_eq`, so the
     partial densities add; `Filter.Tendsto.add`.
 (b) `T ⊆ S`: `(S \ T) ∩ Iio N = (S ∩ Iio N) \ (T ∩ Iio N)`, `Set.ncard_diff`; `Filter.Tendsto.sub`.
 (c) `S ∩ Iio N ⊆ (T ∩ Iio N) ∪ ↑((range N).filter R)`, so `ncard(S ∩ Iio N) ≤ ncard(T ∩ Iio N) + γN + C`;
     divide by `N ≥ 1`: `pd S N ≤ pd T N + γ + C/N`; pass to the limit with `le_of_tendsto_of_tendsto'`
     (or `le_of_tendsto'` on the difference) and `tendsto_const_div_atTop_nhds_zero_nat`.
Estimated 70-100 lines.
-/

lemma t1_pd (S : Set ℕ) (N : ℕ) :
    S.partialDensity Set.univ N = ((S ∩ Set.Iio N).ncard : ℝ) / N := by
  have h : (Set.univ ∩ Set.Iio N : Set ℕ).ncard = N := by
    have : (Set.univ ∩ Set.Iio N : Set ℕ) = ↑(Finset.range N) := by ext; simp
    rw [this, Set.ncard_coe_finset, Finset.card_range]
  simp only [Set.partialDensity, Set.inter_univ]
  rw [h]

lemma t1_fin (S : Set ℕ) (N : ℕ) : (S ∩ Set.Iio N).Finite :=
  (Set.finite_Iio N).subset Set.inter_subset_right

theorem t_1 : T1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro S T α β hd hS hT
    unfold Set.HasDensity at *
    have := hS.add hT
    refine this.congr (fun N => ?_)
    simp only [t1_pd]
    rw [Set.union_inter_distrib_right, Set.ncard_union_eq
      (hd.mono Set.inter_subset_left Set.inter_subset_left) (t1_fin _ _) (t1_fin _ _)]
    push_cast; ring
  · intro S T α β hTS hS hT
    unfold Set.HasDensity at *
    have := hS.sub hT
    refine this.congr (fun N => ?_)
    simp only [t1_pd]
    have e : (S \ T) ∩ Set.Iio N = (S ∩ Set.Iio N) \ (T ∩ Set.Iio N) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_diff]; tauto
    have hsub : T ∩ Set.Iio N ⊆ S ∩ Set.Iio N := Set.inter_subset_inter_left _ hTS
    rw [e, Set.ncard_diff hsub (t1_fin _ _)]
    rw [Nat.cast_sub (Set.ncard_le_ncard hsub (t1_fin _ _))]
    ring
  · intro S T R _ α β γ C hS hT hR hST
    unfold Set.HasDensity at hS hT
    have h1 : Filter.Tendsto (fun N : ℕ => S.partialDensity Set.univ N - T.partialDensity Set.univ N - γ)
        Filter.atTop (nhds (α - β - γ)) := (hS.sub hT).sub_const γ
    have h2 : Filter.Tendsto (fun N : ℕ => C / (N : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat C
    have h3 : α - β - γ ≤ 0 := by
      refine le_of_tendsto_of_tendsto h1 h2 ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      simp only [t1_pd]
      have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
      have hsub : S ∩ Set.Iio N ⊆ (T ∩ Set.Iio N) ∪ ↑((Finset.range N).filter R) := by
        intro x hx
        rcases hST x hx.1 with h | h
        · exact Or.inl ⟨h, hx.2⟩
        · right; simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq]
          exact ⟨hx.2, h⟩
      have hc := Set.ncard_le_ncard hsub ((t1_fin _ _).union (Finset.finite_toSet _))
      have hu := Set.ncard_union_le (T ∩ Set.Iio N) (↑((Finset.range N).filter R) : Set ℕ)
      rw [Set.ncard_coe_finset] at hu
      have hR' := hR N
      have : ((S ∩ Set.Iio N).ncard : ℝ) ≤ (T ∩ Set.Iio N).ncard + γ * N + C := by
        have : ((S ∩ Set.Iio N).ncard : ℝ) ≤ (T ∩ Set.Iio N).ncard + ((Finset.range N).filter R).card := by
          exact_mod_cast hc.trans hu
        linarith
      have key : ((S ∩ Set.Iio N).ncard - (T ∩ Set.Iio N).ncard : ℝ) / N ≤ γ + C / N := by
        rw [div_le_iff₀ hNpos]
        have : (γ + C / N) * N = γ * N + C := by field_simp
        linarith
      have : ((S ∩ Set.Iio N).ncard - (T ∩ Set.Iio N).ncard : ℝ) / N =
          ((S ∩ Set.Iio N).ncard : ℝ) / N - ((T ∩ Set.Iio N).ncard : ℝ) / N := sub_div _ _ _
      linarith
    linarith

end TransferTask1

/-! ## Task 2 (proved separately, verified) -/
section TransferTask2
open E50 E50.Transfer

/- ## TASK 2: T2, T3: the laws of A_z and of Y as natural densities

T2 sketch (uses T0 = pattern_density and T1(a)).  Put `P := primesUpTo z`
(`= Nat.primesBelow (⌊z⌋₊ + 1)` by `rfl`/`unfold primesUpTo`).  For `D ⊆ P` let
`Pat D := {n | ∀ p ∈ P, p ∣ n ↔ p ∈ D}`; `h0 ⌊z⌋₊ D` gives `(Pat D).HasDensity (mertensM z / phiD D)`
(unfold `mertensM`, `phiD`: same products).  For `D ⊆ P`: `n ∈ Pat D ↔ P.filter (· ∣ n) = D`.  Hence
`{n | smallPart z n ∈ S} = ⋃ D ∈ P.powerset.filter (atomPos · ∈ S), Pat D`, pairwise disjoint, and
`nu z S = Σ_{D ∈ P.powerset.filter (atomPos · ∈ S)} mertensM z / phiD D` (`Finset.sum_filter`).
Prove by `Finset.induction_on` over a finset `𝒟 ⊆ P.powerset` that `⋃_{D ∈ 𝒟} Pat D` has density
`Σ_{D ∈ 𝒟} M/φ(D)` (base: `Set.HasDensity.empty`; step: T1(a)); rewrite the set by `Set.ext`.
Degenerate z (< 2): P = ∅, only D = ∅, fine.  Estimated 80-110 lines.

T3 sketch (uses T1(b)).  For `c = exp (-a)` with `a ≥ 0` (so `c ∈ Icc 0 1`, apply `hf c`):
`{n | (φ n : ℝ) < c * n} = {n | n ≠ 0 ∧ a < atomPos n.primeFactors}`.  n = 0: both false
(`φ 0 = 0`).  n ≠ 0: `(φ n : ℝ) / n = ∏ p ∈ n.primeFactors, (1 - 1/p) = exp (-atomPos n.primeFactors)`
(`Nat.totient_eq_mul_prod_factors` cast from ℚ to ℝ as in the preamble's
`exp_neg_atomPos_eq_totient`, then `exp_neg_atomPos` with `Nat.prime_of_mem_primeFactors`), so
`φ n < c n ↔ exp (-Y) < exp (-a) ↔ a < Y` (`Real.exp_lt_exp`).  The set for `b ≥ a` is contained in
the set for `a`; their difference is `{n | n ≠ 0 ∧ Y n ∈ Ioc a b}`; apply T1(b).
Estimated 50-70 lines.
-/

def t2_Pat (z : ℝ) (D : Finset ℕ) : Set ℕ := {n : ℕ | ∀ p ∈ primesUpTo z, (p ∣ n ↔ p ∈ D)}

lemma t2_disj (z : ℝ) {D D' : Finset ℕ} (hD : D ⊆ primesUpTo z) (hD' : D' ⊆ primesUpTo z)
    (hne : D ≠ D') : Disjoint (t2_Pat z D) (t2_Pat z D') := by
  rw [Set.disjoint_left]
  intro n h h'
  apply hne
  ext p
  constructor
  · intro hp; exact (h' p (hD hp)).1 ((h p (hD hp)).2 hp)
  · intro hp; exact (h p (hD' hp)).1 ((h' p (hD' hp)).2 hp)

lemma t2_union (h0 : T0) (h1 : T1) (z : ℝ) (𝒟 : Finset (Finset ℕ))
    (h𝒟 : 𝒟 ⊆ (primesUpTo z).powerset) :
    (⋃ D ∈ 𝒟, t2_Pat z D).HasDensity (∑ D ∈ 𝒟, mertensM z / phiD D) := by
  induction 𝒟 using Finset.induction_on with
  | empty => simpa using Set.HasDensity.empty
  | insert D 𝒟 hD ih =>
    have hDP : D ⊆ primesUpTo z := Finset.mem_powerset.mp (h𝒟 (Finset.mem_insert_self _ _))
    have ih' := ih (fun x hx => h𝒟 (Finset.mem_insert_of_mem hx))
    have hpat : (t2_Pat z D).HasDensity (mertensM z / phiD D) := by
      have := h0 ⌊z⌋₊ D hDP
      exact this
    have hdisj : Disjoint (t2_Pat z D) (⋃ D' ∈ 𝒟, t2_Pat z D') := by
      rw [Set.disjoint_iUnion₂_right]
      intro D' hD'
      exact t2_disj z hDP (Finset.mem_powerset.mp (h𝒟 (Finset.mem_insert_of_mem hD')))
        (fun h => hD (h ▸ hD'))
    have := h1.1 _ _ _ _ hdisj hpat ih'
    rw [Finset.sum_insert hD, Finset.set_biUnion_insert]
    exact this

theorem t_2 (h0 : T0) (h1 : T1) : T2 := by
  intro z S
  have key : {n : ℕ | smallPart z n ∈ S} =
      ⋃ D ∈ (primesUpTo z).powerset.filter (fun D => atomPos D ∈ S), t2_Pat z D := by
    ext n
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_powerset,
      exists_prop]
    constructor
    · intro h
      refine ⟨(primesUpTo z).filter (· ∣ n), ⟨Finset.filter_subset _ _, h⟩, ?_⟩
      intro p hp
      simp [hp]
    · rintro ⟨D, ⟨hDP, hS⟩, hn⟩
      have : (primesUpTo z).filter (· ∣ n) = D := by
        ext p
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hp, hd⟩; exact (hn p hp).1 hd
        · intro hp; exact ⟨hDP hp, (hn p (hDP hp)).2 hp⟩
      unfold smallPart
      rw [this]; exact hS
  have hnu : nu z S = ∑ D ∈ (primesUpTo z).powerset.filter (fun D => atomPos D ∈ S),
      mertensM z / phiD D := by
    unfold nu
    rw [Finset.sum_filter]
  rw [key, hnu]
  exact t2_union h0 h1 z _ (Finset.filter_subset _ _)

lemma t3_totient (n : ℕ) (hn : n ≠ 0) :
    (Nat.totient n : ℝ) = n * exp (-atomPos n.primeFactors) := by
  rw [exp_neg_atomPos _ (fun p hp => Nat.prime_of_mem_primeFactors hp)]
  have h := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors n)
  push_cast at h
  rw [h]
  congr 1
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [one_div]

lemma t3_set (a : ℝ) :
    {n : ℕ | (Nat.totient n : ℝ) < exp (-a) * n} = {n : ℕ | n ≠ 0 ∧ a < atomPos n.primeFactors} := by
  ext n
  simp only [Set.mem_setOf_eq]
  by_cases hn : n = 0
  · subst hn; simp
  · have hpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [t3_totient n hn]
    constructor
    · intro h
      refine ⟨hn, ?_⟩
      have : exp (-atomPos n.primeFactors) < exp (-a) := by
        have := h
        nlinarith
      have := Real.exp_lt_exp.mp this
      linarith
    · rintro ⟨_, h⟩
      have : exp (-atomPos n.primeFactors) < exp (-a) := Real.exp_lt_exp.mpr (by linarith)
      nlinarith

theorem t_3 (h1 : T1) : T3 := by
  intro f hf a b ha hab
  have hA : ∀ a : ℝ, 0 ≤ a →
      {n : ℕ | n ≠ 0 ∧ a < atomPos n.primeFactors}.HasDensity (f (exp (-a))) := by
    intro a ha
    have hc : exp (-a) ∈ Icc (0 : ℝ) 1 :=
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
    have := hf _ hc
    rw [← t3_set a]
    exact this
  have hsub : {n : ℕ | n ≠ 0 ∧ b < atomPos n.primeFactors} ⊆
      {n : ℕ | n ≠ 0 ∧ a < atomPos n.primeFactors} := fun n hn => ⟨hn.1, by linarith [hn.2]⟩
  have := h1.2.1 _ _ _ _ hsub (hA a ha) (hA b (ha.trans hab))
  convert this using 2
  ext n
  simp only [Set.mem_setOf_eq, Set.mem_diff, Set.mem_Ioc]
  constructor
  · rintro ⟨hn, h1, h2⟩; exact ⟨⟨hn, h1⟩, fun h => by linarith [h.2]⟩
  · rintro ⟨⟨hn, h1⟩, h2⟩; exact ⟨hn, h1, by by_contra h; exact h2 ⟨hn, by linarith⟩⟩

end TransferTask2

/-! ## Task 3 (proved separately, verified) -/
section TransferTask3
open E50 E50.Transfer

/- ## TASK 3: T4: Markov bound for the far tail T_W (counting form, uniform in N)

Sketch.  `tailW W n ≥ 0` (`lam_nonneg`, `Nat.prime_of_mem_primeFactors`).  Markov:
`s * #{n < N : s < tailW W n} ≤ Σ_{n<N} tailW W n`.  Exchange the sums (`Finset.sum_comm'`, using
`Nat.mem_primeFactors : p ∈ n.primeFactors ↔ p.Prime ∧ p ∣ n ∧ n ≠ 0`):
`Σ_{n<N} tailW W n = Σ_{p < N, p prime, W < p} λ(p) · #{n < N : n ≠ 0, p ∣ n}`, and
`#{n < N : n ≠ 0, p ∣ n} ≤ N / p` (`Nat.Ioc_filter_dvd_card_eq_div`).  `λ(p) = log (p/(p-1)) ≤ 1/(p-1)`
(`Real.log_le_sub_one_of_pos`), so `λ(p)/p ≤ 1/(p(p-1)) = 1/(p-1) - 1/p`, and summing over all
integers `m ∈ (W, N)` telescopes to `≤ 1/W` (`Finset.sum_range_sub` or induction).  Hence
`#{...} ≤ N/(sW) ≤ 2N/(sW)`.  (N = 0 trivial.)  Estimated 80-110 lines.
-/

lemma t3_lam_le {p : ℕ} (hp : p.Prime) : lam p ≤ 1 / ((p : ℝ) - 1) := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpos : 0 < 1 - 1 / (p : ℝ) := by
    have : 1 / (p : ℝ) ≤ 1 / 2 := by gcongr
    linarith
  unfold lam
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at h
  have e : (1 - 1 / (p : ℝ))⁻¹ - 1 = 1 / ((p : ℝ) - 1) := by
    have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have h0 : (p : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  linarith

lemma t3_c_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ 1 / ((p : ℝ) - 1) - 1 / (p : ℝ) := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have : 1 / (p : ℝ) ≤ 1 / ((p : ℝ) - 1) := by
    apply one_div_le_one_div_of_le <;> linarith
  linarith

lemma t3_tele (W : ℕ) (hW : 1 ≤ W) (M : ℕ) :
    ∑ p ∈ (Finset.range M).filter (W < ·), (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) ≤
      1 / (W : ℝ) - 1 / max (W : ℝ) ((M : ℝ) - 1) := by
  have hW' : (1 : ℝ) ≤ W := by exact_mod_cast hW
  induction M with
  | zero =>
    have : max (W : ℝ) (((0 : ℕ) : ℝ) - 1) = W := max_eq_left (by simp; linarith)
    rw [this]; simp
  | succ M ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases h : W < M
    · rw [if_pos h, Finset.sum_insert (by simp)]
      have hM : (W : ℝ) + 1 ≤ M := by exact_mod_cast h
      have e1 : max (W : ℝ) ((M : ℝ) - 1) = (M : ℝ) - 1 := max_eq_right (by linarith)
      have e2 : max (W : ℝ) (((M + 1 : ℕ) : ℝ) - 1) = (M : ℝ) := by
        push_cast
        rw [add_sub_cancel_right]
        exact max_eq_right (by linarith)
      rw [e1] at ih
      rw [e2]
      linarith
    · rw [if_neg h]
      have hM : (M : ℝ) ≤ W := by exact_mod_cast not_lt.mp h
      have e1 : max (W : ℝ) ((M : ℝ) - 1) = W := max_eq_left (by linarith)
      have e2 : max (W : ℝ) (((M + 1 : ℕ) : ℝ) - 1) = W := by
        push_cast
        exact max_eq_left (by linarith)
      rw [e1] at ih
      rw [e2]
      exact ih

lemma t3_tail_eq (W N n : ℕ) (hn : n < N) :
    tailW W n = ∑ p ∈ (Finset.range N).filter (W < ·),
      if p ∈ n.primeFactors then lam p else 0 := by
  rw [← Finset.sum_filter]
  unfold tailW
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨lt_of_le_of_lt (Nat.le_of_mem_primeFactors h1) hn, h2⟩, h1⟩
  · rintro ⟨⟨_, h2⟩, h1⟩
    exact ⟨h1, h2⟩

lemma t3_count (N p : ℕ) :
    (((Finset.range N).filter (fun n => p ∈ n.primeFactors)).card : ℝ) ≤
      if p.Prime then (N : ℝ) / p else 0 := by
  split_ifs with hp
  · have hsub : (Finset.range N).filter (fun n => p ∈ n.primeFactors) ⊆
        (Finset.Ioc 0 N).filter (p ∣ ·) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_primeFactors] at hn
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨Nat.pos_of_ne_zero hn.2.2.2, hn.1.le⟩, hn.2.2.1⟩
    have h1 := Finset.card_le_card hsub
    rw [Nat.Ioc_filter_dvd_card_eq_div] at h1
    calc _ ≤ ((N / p : ℕ) : ℝ) := by exact_mod_cast h1
      _ ≤ (N : ℝ) / p := Nat.cast_div_le
  · have : (Finset.range N).filter (fun n => p ∈ n.primeFactors) = ∅ := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
      rintro ⟨_, h⟩
      exact hp (Nat.prime_of_mem_primeFactors h)
    rw [this]
    simp

theorem t_4 : T4 := by
  intro W s hW hs N
  have hW' : (1 : ℝ) ≤ W := by exact_mod_cast hW
  set F := (Finset.range N).filter (fun n => s < tailW W n) with hF
  have hnn : ∀ n, 0 ≤ tailW W n := fun n =>
    Finset.sum_nonneg fun p hp => lam_nonneg (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
  -- Markov
  have hmark : s * (F.card : ℝ) ≤ ∑ n ∈ Finset.range N, tailW W n := by
    have h1 : F.card • s ≤ ∑ n ∈ F, tailW W n :=
      Finset.card_nsmul_le_sum F _ s (fun n hn => (Finset.mem_filter.mp hn).2.le)
    have h2 : ∑ n ∈ F, tailW W n ≤ ∑ n ∈ Finset.range N, tailW W n :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun n _ _ => hnn n)
    rw [nsmul_eq_mul] at h1
    linarith
  -- bound the sum
  have hsum : ∑ n ∈ Finset.range N, tailW W n ≤ (N : ℝ) / W := by
    have e : ∑ n ∈ Finset.range N, tailW W n = ∑ n ∈ Finset.range N,
        ∑ p ∈ (Finset.range N).filter (W < ·), if p ∈ n.primeFactors then lam p else 0 :=
      Finset.sum_congr rfl fun n hn => t3_tail_eq W N n (Finset.mem_range.mp hn)
    rw [e, Finset.sum_comm]
    have hp : ∀ p ∈ (Finset.range N).filter (W < ·),
        ∑ n ∈ Finset.range N, (if p ∈ n.primeFactors then lam p else 0) ≤
          (N : ℝ) * (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) := by
      intro p hpm
      have hWp : W < p := (Finset.mem_filter.mp hpm).2
      have h2 : 2 ≤ p := by omega
      have h2' : (2 : ℝ) ≤ p := by exact_mod_cast h2
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hc := t3_count N p
      by_cases hpr : p.Prime
      · rw [if_pos hpr] at hc
        have hl := t3_lam_le hpr
        have hl0 := lam_nonneg hpr
        have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        calc _ = lam p * (((Finset.range N).filter (fun n => p ∈ n.primeFactors)).card : ℝ) := by ring
          _ ≤ (1 / ((p : ℝ) - 1)) * ((N : ℝ) / p) := by gcongr
          _ = _ := by
            have h0 : (p : ℝ) ≠ 0 := by linarith
            field_simp
            ring
      · rw [if_neg hpr] at hc
        have hcz : (((Finset.range N).filter (fun n => p ∈ n.primeFactors)).card : ℝ) = 0 :=
          le_antisymm hc (by positivity)
        rw [hcz, zero_mul]
        exact mul_nonneg (Nat.cast_nonneg _) (t3_c_nonneg h2)
    calc _ ≤ ∑ p ∈ (Finset.range N).filter (W < ·), (N : ℝ) * (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) :=
          Finset.sum_le_sum hp
      _ = (N : ℝ) * ∑ p ∈ (Finset.range N).filter (W < ·), (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (N : ℝ) * (1 / (W : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          have := t3_tele W hW N
          have h3 : 0 ≤ 1 / max (W : ℝ) ((N : ℝ) - 1) := by
            have : 0 < max (W : ℝ) ((N : ℝ) - 1) := lt_max_of_lt_left (by linarith)
            positivity
          linarith
      _ = _ := by ring
  have hWpos : (0 : ℝ) < W := by linarith
  rw [le_div_iff₀ (by positivity)]
  have h4 : s * (F.card : ℝ) * W ≤ N := by
    calc s * (F.card : ℝ) * W ≤ ((N : ℝ) / W) * W := by
          apply mul_le_mul_of_nonneg_right (hmark.trans hsum) hWpos.le
      _ = N := by field_simp
  have : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  nlinarith

end TransferTask3

/-! ## Task 4 (proved separately, verified) -/
section TransferTask4
open E50 E50.Transfer

/- ## TASK 4: T8, T9: the finite convolution nu_W = nu_z * law(T_{z,W}) and the tail law

T8 sketch.  For `z ≤ W`: `primesUpTo z ⊆ primesUpTo W` (`Nat.floor_le_floor`), and
`primesUpTo W = primesUpTo z ∪ tailSet z W`, disjoint (a prime `p` is in `primesUpTo z` iff
`(p:ℝ) ≤ z`; `mem_primesUpTo` when `0 ≤ z`; for `z < 0` `primesUpTo z = ∅`).  Subsets
`D' ⊆ primesUpTo W` correspond to pairs `(D, E)`, `D ⊆ primesUpTo z`, `E ⊆ tailSet z W`, `D' = D ∪ E`
(inverse `D' ↦ (D'.filter (· ≤ z), D'.filter (z < ·))`); use `Finset.sum_product'` and
`Finset.sum_nbij'` (or `Finset.sum_bij'`).  Disjointness gives `mertensM W = mertensM z * ∏_{tailSet}(1 - 1/p)`,
`phiD (D ∪ E) = phiD D * phiD E`, `atomPos (D ∪ E) = atomPos D + atomPos E` (`Finset.prod_union`,
`Finset.sum_union`).  So `M(W)/φ(D∪E) = (M(z)/φ(D)) · tailWt z W E` and
`[a_D + a_E ∈ S] = [a_D ∈ (· + a_E)⁻¹' S]`; regroup the double sum.  Estimated 90-120 lines.

T9 sketch.  Nonneg: `phiD E ≥ 1` (`one_le_phiD`, elements of tailSet are prime) and each `1 - 1/p > 0`.
Total: `Σ_{E ⊆ T} 1/φ(E) = ∏_{p∈T} (1 + 1/(p-1))` (`Finset.prod_one_add`, exactly as in `nu_univ`), and
`(1 - 1/p)(1 + 1/(p-1)) = 1`.  Mean: `Σ_E w_E Σ_{p∈E} λ(p) = Σ_{p∈T} λ(p) · Σ_{E ⊆ T, p ∈ E} w_E` (swap the
sums), and `Σ_{E ∋ p} w_E = 1/p`: write `T = insert p (T.erase p)`, `Finset.sum_powerset_insert`; the
sets containing `p` are `insert p E'`, `E' ⊆ T.erase p`, with
`w_{insert p E'} = ((1 - 1/p)/(p - 1)) · w'_{E'}` (`w'` the weights for `T.erase p`, which sum to 1 by
the total formula), and `(1 - 1/p)/(p - 1) = 1/p`.  Estimated 70-100 lines.
-/

lemma t4_mem (z : ℝ) (p : ℕ) : p ∈ primesUpTo z ↔ p.Prime ∧ (p : ℝ) ≤ z := by
  by_cases hz : 0 ≤ z
  · exact mem_primesUpTo hz
  · have h0 : ⌊z⌋₊ = 0 := Nat.floor_of_nonpos (by linarith)
    constructor
    · intro h
      unfold primesUpTo at h
      rw [h0] at h
      have := Nat.prime_of_mem_primesBelow h
      have h2 := (Nat.mem_primesBelow.mp h).1
      have h3 := this.two_le
      omega
    · rintro ⟨hp, h⟩
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      linarith

lemma t4_tail_prime (z W : ℝ) : ∀ p ∈ tailSet z W, p.Prime := by
  intro p hp
  unfold tailSet at hp
  rw [Finset.mem_filter, t4_mem] at hp
  exact hp.1.1

lemma t4_union {z W : ℝ} (h : z ≤ W) : primesUpTo W = primesUpTo z ∪ tailSet z W := by
  ext p
  simp only [Finset.mem_union, tailSet, Finset.mem_filter, t4_mem]
  constructor
  · rintro ⟨hp, hW⟩
    by_cases hz : (p : ℝ) ≤ z
    · exact Or.inl ⟨hp, hz⟩
    · exact Or.inr ⟨⟨hp, hW⟩, not_le.mp hz⟩
  · rintro (⟨hp, hz⟩ | ⟨⟨hp, hW⟩, _⟩)
    · exact ⟨hp, hz.trans h⟩
    · exact ⟨hp, hW⟩

lemma t4_disj (z W : ℝ) : Disjoint (primesUpTo z) (tailSet z W) := by
  rw [Finset.disjoint_left]
  intro p hp hq
  unfold tailSet at hq
  rw [Finset.mem_filter] at hq
  rw [t4_mem] at hp
  exact absurd hp.2 (not_le.mpr hq.2)

lemma t4_phi_union {D E : Finset ℕ} (h : Disjoint D E) : phiD (D ∪ E) = phiD D * phiD E := by
  unfold phiD; exact Finset.prod_union h

lemma t4_atom_union {D E : Finset ℕ} (h : Disjoint D E) :
    atomPos (D ∪ E) = atomPos D + atomPos E := by
  unfold atomPos; exact Finset.sum_union h

lemma t4_mertens {z W : ℝ} (h : z ≤ W) :
    mertensM W = mertensM z * ∏ p ∈ tailSet z W, (1 - 1 / (p : ℝ)) := by
  unfold mertensM
  rw [t4_union h, Finset.prod_union (t4_disj z W)]

theorem t_8 : T8 := by
  intro z W h S
  have hU := t4_union h
  have hD := t4_disj z W
  unfold nu
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [← Finset.sum_product']
  rw [hU]
  refine Finset.sum_nbij' (fun D' => (D' ∩ primesUpTo z, D' ∩ tailSet z W)) (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro D' hD'
    simp only [Finset.mem_powerset] at hD'
    simp only [Finset.mem_product, Finset.mem_powerset]
    exact ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩
  · rintro ⟨D, E⟩ hp
    simp only [Finset.mem_product, Finset.mem_powerset] at hp
    simp only [Finset.mem_powerset]
    exact Finset.union_subset_union hp.1 hp.2
  · intro D' hD'
    simp only [Finset.mem_powerset] at hD'
    simp only
    rw [← Finset.inter_union_distrib_left]
    exact Finset.inter_eq_left.mpr hD'
  · rintro ⟨D, E⟩ hp
    simp only [Finset.mem_product, Finset.mem_powerset] at hp
    obtain ⟨hDs, hE⟩ := hp
    have h1 : (D ∪ E) ∩ tailSet z W = E := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, hx2⟩
        · exact absurd (hDs hx) (Finset.disjoint_right.mp hD hx2)
        · exact hx
      · intro hx; exact ⟨Or.inr hx, hE hx⟩
    have h2 : (D ∪ E) ∩ primesUpTo z = D := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, hx2⟩
        · exact hx
        · exact absurd (hE hx) (Finset.disjoint_left.mp hD hx2)
      · intro hx; exact ⟨Or.inl hx, hDs hx⟩
    simp only [h1, h2]
  · intro D' hD'
    simp only [Finset.mem_powerset] at hD'
    have hD1 : D' ∩ primesUpTo z ⊆ primesUpTo z := Finset.inter_subset_right
    have hE1 : D' ∩ tailSet z W ⊆ tailSet z W := Finset.inter_subset_right
    have hdis : Disjoint (D' ∩ primesUpTo z) (D' ∩ tailSet z W) :=
      Finset.disjoint_of_subset_left hD1 (Finset.disjoint_of_subset_right hE1 hD)
    have hphi := t4_phi_union hdis
    have hatom := t4_atom_union hdis
    have hm := t4_mertens h
    have hrec : D' ∩ primesUpTo z ∪ D' ∩ tailSet z W = D' := by
      rw [← Finset.inter_union_distrib_left]
      exact Finset.inter_eq_left.mpr hD'
    simp only [hrec] at hphi hatom
    simp only
    rw [hatom, hphi, hm]
    unfold tailWt
    by_cases hS : atomPos (D' ∩ primesUpTo z) + atomPos (D' ∩ tailSet z W) ∈ S
    · have hS' : atomPos (D' ∩ primesUpTo z) ∈ (fun x => x + atomPos (D' ∩ tailSet z W)) ⁻¹' S := hS
      rw [if_pos hS, if_pos hS']
      ring
    · have hS' : atomPos (D' ∩ primesUpTo z) ∉ (fun x => x + atomPos (D' ∩ tailSet z W)) ⁻¹' S := hS
      rw [if_neg hS, if_neg hS']
      ring

lemma t4_total (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    ∑ E ∈ T.powerset, (∏ p ∈ T, (1 - 1 / (p : ℝ))) / phiD E = 1 := by
  have key : ∑ D ∈ T.powerset, (1 / phiD D) = ∏ p ∈ T, (1 + 1 / ((p : ℝ) - 1)) := by
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun D _ => ?_
    unfold phiD
    rw [Finset.prod_div_distrib, Finset.prod_const_one]
  rw [Finset.sum_congr rfl (fun E _ => (mul_one_div (∏ p ∈ T, (1 - 1 / (p : ℝ))) (phiD E)).symm),
    ← Finset.mul_sum, key, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun p hp => ?_
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hT p hp).two_le
  have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have h0 : (p : ℝ) ≠ 0 := by linarith
  field_simp
  ring

lemma t4_mean (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    ∑ E ∈ T.powerset, (∏ p ∈ T, (1 - 1 / (p : ℝ))) / phiD E * atomPos E =
      ∑ p ∈ T, lam p / p := by
  induction T using Finset.induction_on with
  | empty => simp [atomPos]
  | insert q T' hq ih =>
    have hT' : ∀ p ∈ T', p.Prime := fun p hp => hT p (Finset.mem_insert_of_mem hp)
    have hqp : q.Prime := hT q (Finset.mem_insert_self _ _)
    have ih := ih hT'
    have tot := t4_total T' hT'
    have h2 : (2 : ℝ) ≤ q := by exact_mod_cast hqp.two_le
    have h1 : (q : ℝ) - 1 ≠ 0 := by linarith
    have h0 : (q : ℝ) ≠ 0 := by linarith
    rw [Finset.sum_powerset_insert hq, Finset.sum_insert hq]
    have e1 : ∀ E ∈ T'.powerset, (∏ p ∈ insert q T', (1 - 1 / (p : ℝ))) / phiD E * atomPos E
        = (1 - 1 / (q : ℝ)) * ((∏ p ∈ T', (1 - 1 / (p : ℝ))) / phiD E * atomPos E) := by
      intro E _
      rw [Finset.prod_insert hq]; ring
    have e2 : ∀ E ∈ T'.powerset,
        (∏ p ∈ insert q T', (1 - 1 / (p : ℝ))) / phiD (insert q E) * atomPos (insert q E)
        = (1 / (q : ℝ)) * (lam q * ((∏ p ∈ T', (1 - 1 / (p : ℝ))) / phiD E) +
            (∏ p ∈ T', (1 - 1 / (p : ℝ))) / phiD E * atomPos E) := by
      intro E hE
      have hEq : q ∉ E := fun h => hq (Finset.mem_powerset.mp hE h)
      have hpos : 1 ≤ phiD E := one_le_phiD E
        (fun p hp => hT' p (Finset.mem_powerset.mp hE hp))
      have hne : phiD E ≠ 0 := by linarith
      unfold phiD atomPos
      rw [Finset.prod_insert hq, Finset.prod_insert hEq, Finset.sum_insert hEq]
      unfold phiD at hne
      field_simp
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_add_distrib, ← Finset.mul_sum, tot, ih]
    ring

theorem t_9 : T9 := by
  intro z W
  have hT := t4_tail_prime z W
  refine ⟨?_, ?_, ?_⟩
  · intro E hE
    have hE' := Finset.mem_powerset.mp hE
    have h1 := one_le_phiD E (fun p hp => hT p (hE' hp))
    have h0 : 0 ≤ ∏ p ∈ tailSet z W, (1 - 1 / (p : ℝ)) := by
      refine Finset.prod_nonneg fun p hp => ?_
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hT p hp).two_le
      have : 1 / (p : ℝ) ≤ 1 / 2 := by gcongr
      linarith
    exact div_nonneg h0 (by linarith)
  · exact t4_total _ hT
  · exact t4_mean _ hT

end TransferTask4

/-! ## Task 5 (proved separately, verified) -/
section TransferTask5
open E50 E50.Transfer

/- ## TASK 5: T12: the prime tail Σ_{z<p≤W} λ(p)/p = o(1/z), from Chebyshev

Sketch.  `λ(p)/p ≤ 1/(p(p-1)) ≤ 2/p²` for primes (`λ(p) ≤ 1/(p-1)` via `Real.log_le_sub_one_of_pos`).
Chebyshev (Mathlib): `Chebyshev.pi_le_log4_mul_div : 1 < x → π ⌊x⌋₊ ≤ log 4 * x / log √x + √x`, or
`Chebyshev.eventually_primeCounting_le (ε := 1) : ∀ᶠ x in atTop, π ⌊x⌋₊ ≤ (log 4 + 1) * x / log x`;
`#(primes ≤ n) = π n` is `Nat.primesLE_card_eq_primeCounting`.  So `π(⌊x⌋₊) ≤ C x / log x` for `x ≥ x₁`.
Route A (dyadic): the primes of `tailSet z W` lie in the blocks `(2^k z, 2^{k+1} z]`, `k < K` (finite);
block `k` has `≤ π⌊2^{k+1} z⌋₊ ≤ C 2^{k+1} z / log z` primes, each contributing `≤ 2/(4^k z²)`; block
sum `≤ 4C/(2^k z log z)`; total `≤ 8C/(z log z) ≤ ε/z` once `log z ≥ 8C/ε`.
Route B (Abel, all finite): with `g(m) = 1/(m(m-1))` decreasing, `g(p) = Σ_{m=p}^{K-1} (g m - g (m+1)) + g K`;
swap sums and use `#{z < p ≤ m} ≤ π(m) ≤ δ m` (`δ` small for `m ≥ m₀`, from Chebyshev since
`C / log m → 0`); `Σ_m m (g m - g(m+1)) = Σ 2/((m-1)(m+1)) ≤ 2/⌊z⌋` gives `≤ 3δ/z`.
Choose `z₀ ≥ 2` large; for `W < z` the sum is empty.  Estimated 120-160 lines (hardest task).
-/

lemma t5_lam_le {p : ℕ} (hp : p.Prime) : lam p ≤ 1 / ((p : ℝ) - 1) := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  unfold lam
  have hq : 0 < (p : ℝ) - 1 := by linarith
  have hp0 : (0 : ℝ) < p := by linarith
  have e : 1 - 1 / (p : ℝ) = ((p : ℝ) - 1) / p := by field_simp
  rw [e, ← Real.log_inv, inv_div]
  have h := Real.log_le_sub_one_of_pos (show 0 < (p : ℝ) / ((p : ℝ) - 1) by positivity)
  have e2 : (p : ℝ) / ((p : ℝ) - 1) - 1 = 1 / ((p : ℝ) - 1) := by field_simp; ring
  linarith

lemma t5_term {p : ℕ} (hp : p.Prime) {z : ℝ} (hz : 0 < z) (hzp : z < p) :
    lam p / p ≤ 2 / z ^ 2 := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hq : 0 < (p : ℝ) - 1 := by linarith
  have hp0 : (0 : ℝ) < p := by linarith
  have h1 : lam p / p ≤ (1 / ((p : ℝ) - 1)) / p :=
    div_le_div_of_nonneg_right (t5_lam_le hp) hp0.le
  refine h1.trans ?_
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

lemma t5_mem (W : ℝ) (p : ℕ) : p ∈ primesUpTo W ↔ p.Prime ∧ (p : ℝ) ≤ W := by
  rcases le_or_gt 0 W with h | h
  · exact mem_primesUpTo h
  · have : ⌊W⌋₊ = 0 := Nat.floor_of_nonpos h.le
    unfold primesUpTo
    rw [this, Nat.mem_primesBelow]
    constructor
    · rintro ⟨h1, hpr⟩; have := hpr.pos; omega
    · rintro ⟨_, h2⟩
      have : (0 : ℝ) ≤ p := Nat.cast_nonneg p
      linarith

lemma t5_card (x : ℝ) : (primesUpTo x).card = Nat.primeCounting ⌊x⌋₊ := by
  unfold primesUpTo
  rw [Nat.primesBelow_card_eq_primeCounting']
  rfl

lemma t5_nonneg (z W : ℝ) : ∀ p ∈ tailSet z W, 0 ≤ lam p / p := by
  intro p hp
  unfold tailSet at hp
  rw [Finset.mem_filter, t5_mem] at hp
  exact div_nonneg (lam_nonneg hp.1.1) (Nat.cast_nonneg p)

lemma t5_split (z W : ℝ) :
    tailMean z W ≤ tailMean z (2 * z) + tailMean (2 * z) W := by
  unfold tailMean
  have hsub : tailSet z W ⊆ tailSet z (2 * z) ∪ tailSet (2 * z) W := by
    intro p hp
    unfold tailSet at hp ⊢
    rw [Finset.mem_filter, t5_mem] at hp
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, t5_mem, t5_mem]
    by_cases h : (p : ℝ) ≤ 2 * z
    · exact Or.inl ⟨⟨hp.1.1, h⟩, hp.2⟩
    · exact Or.inr ⟨hp.1, not_le.mp h⟩
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun p : ℕ => lam p / (p : ℝ))
    (fun p hp _ => by
      rw [Finset.mem_union] at hp
      rcases hp with hp | hp
      · exact t5_nonneg _ _ p hp
      · exact t5_nonneg _ _ p hp)
  have h2 := Finset.sum_union_inter (s₁ := tailSet z (2 * z)) (s₂ := tailSet (2 * z) W)
    (f := fun p : ℕ => lam p / (p : ℝ))
  have h3 : 0 ≤ ∑ p ∈ tailSet z (2 * z) ∩ tailSet (2 * z) W, lam p / (p : ℝ) :=
    Finset.sum_nonneg fun p hp => t5_nonneg _ _ p (Finset.mem_inter.mp hp).1
  linarith

lemma t5_block {z C δ : ℝ} (hz : 1 < z) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hπ : (Nat.primeCounting ⌊2 * z⌋₊ : ℝ) ≤ C * (2 * z) / Real.log (2 * z))
    (hlog : 4 * C ≤ δ * Real.log z) : tailMean z (2 * z) ≤ δ / z := by
  have hz0 : 0 < z := by linarith
  have hlz : 0 < Real.log z := Real.log_pos hz
  have hl2 : Real.log z ≤ Real.log (2 * z) := Real.log_le_log hz0 (by linarith)
  have hl2p : 0 < Real.log (2 * z) := by linarith
  unfold tailMean
  have hsum : ∑ p ∈ tailSet z (2 * z), lam p / (p : ℝ) ≤
      (tailSet z (2 * z)).card • (2 / z ^ 2) := by
    apply Finset.sum_le_card_nsmul
    intro p hp
    unfold tailSet at hp
    rw [Finset.mem_filter, t5_mem] at hp
    exact t5_term hp.1.1 hz0 hp.2
  have hcard : ((tailSet z (2 * z)).card : ℝ) ≤ (Nat.primeCounting ⌊2 * z⌋₊ : ℝ) := by
    rw [← t5_card]
    exact_mod_cast Finset.card_filter_le _ _
  rw [nsmul_eq_mul] at hsum
  have h4 : ((tailSet z (2 * z)).card : ℝ) * (2 / z ^ 2) ≤
      C * (2 * z) / Real.log (2 * z) * (2 / z ^ 2) :=
    mul_le_mul_of_nonneg_right (hcard.trans hπ) (by positivity)
  have e : C * (2 * z) / Real.log (2 * z) * (2 / z ^ 2) = 4 * C / (z * Real.log (2 * z)) := by
    field_simp; ring
  rw [e] at h4
  have h5 : 4 * C / (z * Real.log (2 * z)) ≤ δ / z := by
    rw [div_le_div_iff₀ (by positivity) hz0]
    have : δ * Real.log z ≤ δ * Real.log (2 * z) := mul_le_mul_of_nonneg_left hl2 hδ.le
    nlinarith
  linarith

lemma t5_ind (δ z₀ : ℝ) (hδ : 0 < δ) (hz₀ : 1 < z₀)
    (hblock : ∀ z : ℝ, z₀ ≤ z → tailMean z (2 * z) ≤ δ / z) :
    ∀ n : ℕ, ∀ z : ℝ, z₀ ≤ z → ∀ W : ℝ, W ≤ 2 ^ n * z → tailMean z W ≤ 2 * δ / z := by
  intro n
  induction n with
  | zero =>
    intro z hz W hW
    have hz0 : 0 < z := by linarith
    have : tailSet z W = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro p hp
      unfold tailSet at hp
      rw [Finset.mem_filter, t5_mem] at hp
      simp at hW
      linarith [hp.1.2, hp.2]
    unfold tailMean
    rw [this, Finset.sum_empty]
    positivity
  | succ n ih =>
    intro z hz W hW
    have hz0 : 0 < z := by linarith
    have h1 := t5_split z W
    have h2 := hblock z hz
    have h3 := ih (2 * z) (by linarith) W (by rw [pow_succ] at hW; linarith)
    have e : 2 * δ / (2 * z) = δ / z := by field_simp
    rw [e] at h3
    have e2 : 2 * δ / z = δ / z + δ / z := by ring
    linarith

theorem t_12 : T12 := by
  intro ε hε
  have hδ : 0 < ε / 2 := by linarith
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp
    (Chebyshev.eventually_primeCounting_le (ε := 1) one_pos)
  have hC : 0 ≤ Real.log 4 + 1 := by
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith
  set C := Real.log 4 + 1 with hCdef
  set δ := ε / 2 with hδdef
  set z₀ := max (max 2 a) (Real.exp (4 * C / δ)) with hz₀def
  have hz2 : 2 ≤ z₀ := (le_max_left _ _).trans (le_max_left _ _)
  have haz : a ≤ z₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hez : Real.exp (4 * C / δ) ≤ z₀ := le_max_right _ _
  have hblock : ∀ z : ℝ, z₀ ≤ z → tailMean z (2 * z) ≤ δ / z := by
    intro z hz
    have hz1 : 1 < z := by linarith
    refine t5_block hz1 hC hδ (ha (2 * z) (by linarith)) ?_
    have : 4 * C / δ ≤ Real.log z :=
      (Real.le_log_iff_exp_le (by linarith)).mpr (hez.trans hz)
    rw [div_le_iff₀ hδ] at this
    linarith
  refine ⟨z₀, by linarith, fun z W hz => ?_⟩
  have hz0 : 0 < z := by linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (W / z) (one_lt_two : (1 : ℝ) < 2)
  have hW : W ≤ 2 ^ n * z := by
    rw [div_lt_iff₀ hz0] at hn; exact hn.le
  have := t5_ind δ z₀ hδ (by linarith) hblock n z hz W hW
  have e : 2 * δ / z = ε / z := by rw [hδdef]; ring
  rwa [e] at this

end TransferTask5

/-- **Lemma 1′ in density language** (`transfer_of_flat`): at an interior point where the
distribution function of `φ(n)/n` has a positive derivative, the measures `ν_{1/v}` satisfy the
transfer bounds (P1), (P2). -/
theorem E50.transfer_of_flat_closed :
    ∀ f : ℝ → ℝ, Erdos50.IsDistributionOfPhiRatio f → ∀ x D : ℝ, x ∈ Set.Ioo (0 : ℝ) 1 → 0 < D →
      HasDerivWithinAt f D (Set.Icc 0 1) x → E50.TransferAt (-Real.log x) (x * D) :=
  E50.Transfer.transfer_of_flat_of_open_tasks pattern_density t_1 t_2 t_3 t_4 t_8 t_9 t_12

/-- Step `Erdos50.erdos_50.R3.H4.R1.H1`: Lemma 1′ for natural densities. -/
theorem OMA.solution : OMA.R_Erdos50_erdos_50_R3_H4_R1.H1 :=
  E50.transfer_of_flat_closed
