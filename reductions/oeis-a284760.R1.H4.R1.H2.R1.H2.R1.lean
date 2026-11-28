import OMAReductions.R_oeis_a284760_R1_H4_R1_H2_R1

-- Reduction oeis-a284760.R1.H4.R1.H2.R1.H2.R1 of step H2 of oeis-a284760.R1.H4.R1.H2.R1
-- (primes p ≥ 7: p² does not divide the numerator of B_{p-3}).
-- Credit: @adanthar
-- Each H becomes its own step once this file is accepted.
--
-- Faulhaber with exponent m = p - 3 gives (m+1) ∑_{i<p} i^m ≡ (m+1) p B_m (mod p³), the terms
-- with index ≤ m-2 being p⁴ (resp. p³ · p) times p-integral numbers (von Staudt-Clausen; p - 1
-- divides neither m nor m - 2). So p² ∣ num(B_{p-3}) forces p³ ∣ ∑_{i<p} i^(p-3).
--   H1: that implication (provable).
--   H2: the open core without Bernoulli numbers: p³ ∤ ∑_{i=1}^{p-1} i^(p-3) for primes p ≥ 7.
-- Data: p² ∣ ∑_{i<p} i^(p-3) only for the Wolstenholme primes (16843, 2124679 below 10¹¹), and
-- for both the sum is divisible by exactly p².

namespace OMA.R_oeis_a284760_R1_H4_R1_H2_R1_H2_R1

/-- Faulhaber plus von Staudt-Clausen, modulo `p³`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p → (p : ℤ) ^ 2 ∣ (bernoulli (p - 3)).num →
    p ^ 3 ∣ ∑ i ∈ Finset.Ico 1 p, i ^ (p - 3)

/-- The open core, Bernoulli-free. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p → ¬ p ^ 3 ∣ ∑ i ∈ Finset.Ico 1 p, i ^ (p - 3)

theorem main : H1 → H2 → OMA.R_oeis_a284760_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2
  unfold OMA.R_oeis_a284760_R1_H4_R1_H2_R1.H2
  intro p hp hp7 hdiv
  exact h2 p hp hp7 (h1 p hp hp7 hdiv)

end OMA.R_oeis_a284760_R1_H4_R1_H2_R1_H2_R1
