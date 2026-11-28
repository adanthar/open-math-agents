import OMAReductions.R_oeis_a284760_R1_H4_R1

-- Reduction oeis-a284760.R1.H4.R1.H2.R1 of step H2 of oeis-a284760.R1.H4.R1
-- (Wolstenholme-type primes).
-- Credit: @adanthar
-- Each H becomes its own step once this file is accepted.
--
-- Faulhaber (Mathlib `sum_range_pow`) with m = p - 2 gives
--   (p-1) S(p) = sum over k ≤ p-2 of B_k C(p-1,k) p^(p-1-k).
-- For k ≤ p-5 the term is p^4 times a p-integral number (von Staudt-Clausen: the denominator of
-- B_k has only prime factors q with q ≤ k+1 < p), the terms k = p-4 and k = p-2 vanish (odd
-- index), and k = p-3 gives C(p-1,2) p² B_{p-3}. So, for p ≥ 7 (Mestrović, (2.12)),
--   p⁴ ∣ S(p)  exactly when  p² divides the numerator of B_{p-3}.
--   H1: the provable direction: if p² does not divide the numerator of B_{p-3}, then p⁴ ∤ S(p).
--   H2: the open core: p² never divides the numerator of B_{p-3} (p ≥ 7). This needs
--       p ∣ B_{p-3} first, i.e. p a Wolstenholme prime (only 16843 and 2124679 are known; for
--       both, p³ exactly divides S(p), so p² does not divide the numerator of B_{p-3}).
-- The prime p = 5 is checked directly.

namespace OMA.R_oeis_a284760_R1_H4_R1_H2_R1

/-- Faulhaber plus von Staudt-Clausen: `p² ∤ num(B_{p-3})` forces `p⁴ ∤ S(p)`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p → ¬ (p : ℤ) ^ 2 ∣ (bernoulli (p - 3)).num →
    (∑ i ∈ Finset.Ico 1 p, i ^ (p - 2)) % p ^ 4 ≠ 0

/-- The open core: no prime `p ≥ 7` has `p²` dividing the numerator of `B_{p-3}`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p → ¬ (p : ℤ) ^ 2 ∣ (bernoulli (p - 3)).num

theorem main : H1 → H2 → OMA.R_oeis_a284760_R1_H4_R1.H2 := by
  intro h1 h2
  unfold OMA.R_oeis_a284760_R1_H4_R1.H2
  intro p hp hp5 _
  rcases (show p = 5 ∨ 7 ≤ p by
    have hp6 : p ≠ 6 := by rintro rfl; exact absurd hp (by norm_num)
    omega) with rfl | hp7
  · decide
  · exact h1 p hp hp7 (h2 p hp hp7)

end OMA.R_oeis_a284760_R1_H4_R1_H2_R1
