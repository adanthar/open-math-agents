import OMAReductions.R_oeis_a284760_R1_H3_R1_H3_R1_H2_R1

-- Reduction oeis-a284760.R1.H3.R1.H3.R1.H2.R1.H3.R1 of step H3 of
-- oeis-a284760.R1.H3.R1.H3.R1.H2.R1 (odd composite n as there: n² ∤ num(B_{n-3})).
-- Credit: @adanthar
-- Each H becomes its own step once this file is accepted.
--
-- For a prime p ∣ n in this case, p - 1 ∤ n - 5 (step H1 of the parent reduction), so Faulhaber
-- with exponent m = n - 3 gives ∑_{i<p} i^m ≡ p B_m (mod p³) up to a unit; hence p² ∣ num(B_{n-3})
-- forces p³ ∣ ∑_{i<p} i^(n-3). Since n² ∣ num(B_{n-3}) gives p² ∣ num(B_{n-3}) for every p ∣ n,
-- it suffices that some prime factor p of n has p³ ∤ ∑_{i<p} i^(n-3).
--   H1: the implication above (provable).
--   H2: the open core without Bernoulli numbers: some prime factor p has p³ ∤ ∑_{i<p} i^(n-3).
-- Numerically (Kummer's congruence mod p²) p³ ∣ ∑_{i<p} i^(n-3) depends only on p and
-- l = (n-3) mod (p-1); among the 3247 irregular pairs (p, l) with p < 65536 it holds only for
-- (6263, 3286). The odd n ≤ 10⁹ in this case with all prime factors below 65536 are 16843² and
-- 59·1559·4451; for both, every prime factor p has p³ ∤ ∑_{i<p} i^(n-3).

namespace OMA.R_oeis_a284760_R1_H3_R1_H3_R1_H2_R1_H3_R1

/-- Faulhaber plus von Staudt-Clausen, modulo `p³`, for a prime factor `p` as in this case. -/
def H1 : Prop :=
  ∀ n p : ℕ, Odd n → p.Prime → p ∣ n → ¬ (p - 1) ∣ (n - 3) →
    p ^ 2 ∣ ∑ i ∈ Finset.Ico 1 p, i ^ (n - 3) → (p : ℤ) ^ 2 ∣ (bernoulli (n - 3)).num →
    p ^ 3 ∣ ∑ i ∈ Finset.Ico 1 p, i ^ (n - 3)

/-- The open core, Bernoulli-free: some prime factor has `p³ ∤ ∑_{i<p} i^(n-3)`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → Odd n → ¬ n.Prime → (∀ p : ℕ, p.Prime → p ∣ n → ¬ (p - 1) ∣ (n - 3)) →
    (∀ p : ℕ, p.Prime → p ∣ n → p ^ 2 ∣ ∑ i ∈ Finset.Ico 1 p, i ^ (n - 3)) →
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ p ^ 3 ∣ ∑ i ∈ Finset.Ico 1 p, i ^ (n - 3)

theorem main : H1 → H2 → OMA.R_oeis_a284760_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro h1 h2
  unfold OMA.R_oeis_a284760_R1_H3_R1_H3_R1_H2_R1.H3
  intro n hn hodd hnp hall hA hdiv
  obtain ⟨p, hp, hpn, h3⟩ := h2 n hn hodd hnp hall hA
  exact h3 (h1 n p hodd hp hpn (hall p hp hpn) (hA p hp hpn)
    ((pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.2 hpn) 2).trans hdiv))

end OMA.R_oeis_a284760_R1_H3_R1_H3_R1_H2_R1_H3_R1
