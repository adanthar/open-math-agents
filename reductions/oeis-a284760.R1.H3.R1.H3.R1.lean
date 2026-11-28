import OMAReductions.R_oeis_a284760_R1_H3_R1

-- Reduction oeis-a284760.R1.H3.R1.H3.R1 of step H3 of oeis-a284760.R1.H3.R1
-- (odd composite n, no prime factor p with p - 1 ∣ n - 3).
-- Credit: @adanthar
-- Each H becomes its own step once this file is accepted.
--
-- For a prime p ∣ n with p - 1 ∤ n - 3, p divides A(p) = ∑_{i<p} i^(n-3), and by Kummer's
-- congruence p² ∣ A(p) exactly when p divides the numerator of B_{n-3}.
--   H1: some prime p ∣ n with p - 1 ∤ n - 3 has p² ∤ A(p). Then, with p^k ∥ n, exactly
--       p^(2k) divides the sum (numerically: all such n ≤ 20000), so n^4 does not. Elementary:
--       a lifting lemma for ∑_{i<p^k} i^(n-3) mod p^(k+1), periodicity, and pairing i ↔ n - i
--       to second order. (For n = p prime this is the non-Wolstenholme case.)
--   H2: every prime factor p of n has p² ∣ A(p), i.e. every prime factor is irregular with
--       matching index. No such n ≤ 20000. Open core.

namespace OMA.R_oeis_a284760_R1_H3_R1_H3_R1

/-- A prime factor `p` with `p - 1 ∤ n - 3` and `p² ∤ ∑_{i<p} i^(n-3)`. -/
def H1 : Prop :=
  ∀ n p : ℕ, Odd n → p.Prime → p ∣ n → ¬ (p - 1) ∣ (n - 3) →
    ¬ p ^ 2 ∣ ∑ i ∈ Finset.Ico 1 p, i ^ (n - 3) →
    (∑ i ∈ Finset.Ico 1 n, i ^ (n - 2)) % n ^ 4 ≠ 0

/-- Every prime factor `p` (none with `p - 1 ∣ n - 3`) has `p² ∣ ∑_{i<p} i^(n-3)`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → Odd n → ¬ n.Prime → (∀ p : ℕ, p.Prime → p ∣ n → ¬ (p - 1) ∣ (n - 3)) →
    (∀ p : ℕ, p.Prime → p ∣ n → p ^ 2 ∣ ∑ i ∈ Finset.Ico 1 p, i ^ (n - 3)) →
    (∑ i ∈ Finset.Ico 1 n, i ^ (n - 2)) % n ^ 4 ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a284760_R1_H3_R1.H3 := by
  intro h1 h2
  unfold OMA.R_oeis_a284760_R1_H3_R1.H3
  intro n hn hodd hnp hall
  by_cases hex : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ p ^ 2 ∣ ∑ i ∈ Finset.Ico 1 p, i ^ (n - 3)
  · obtain ⟨p, hp, hpn, hA⟩ := hex
    exact h1 n p hodd hp hpn (hall p hp hpn) hA
  · refine h2 n hn hodd hnp hall fun p hp hpn => ?_
    by_contra hA
    exact hex ⟨p, hp, hpn, hA⟩

end OMA.R_oeis_a284760_R1_H3_R1_H3_R1
