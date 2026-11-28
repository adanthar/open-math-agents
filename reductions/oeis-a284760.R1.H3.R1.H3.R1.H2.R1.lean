import OMAReductions.R_oeis_a284760_R1_H3_R1_H3_R1

-- Reduction oeis-a284760.R1.H3.R1.H3.R1.H2.R1 of step H2 of oeis-a284760.R1.H3.R1.H3.R1
-- (odd composite n, every prime factor p has p - 1 ∤ n - 3 and p² ∣ ∑_{i<p} i^(n-3)).
-- Credit: @adanthar
-- Each H becomes its own step once this file is accepted.
--
-- Faulhaber with m = n - 2: (n-1) S(n) = sum over k ≤ n-2 of B_k C(n-1,k) n^(n-1-k).
-- Multiply by n D, where D is the product of the primes q < n with q ∤ n. By von Staudt-Clausen
-- n D B_k is an integer for k ≤ n-2, and D B_k is one when no prime factor p of n has
-- p - 1 ∣ k. The terms with n^(n-1-k), n-1-k ≥ 5, are n⁵ times integers; k = n-4 and k = n-2
-- vanish (odd index); k = n-5 gives n⁵ D B_{n-5} C(n-1,4) when D B_{n-5} is an integer; k = n-3
-- gives n³ D B_{n-3} C(n-1,2). Since gcd(n, C(n-1,2)) = gcd(n, D) = 1:
--   if every prime factor p of n has p - 1 ∤ n - 3 and p - 1 ∤ n - 5, then
--   n⁴ ∣ S(n) forces n² ∣ num(B_{n-3}).
--   H1: (elementary) if p - 1 ∣ n - 5 then p² ∤ ∑_{i<p} i^(n-3). Via i ↦ 2i mod p,
--       (2^m - 1) A ≡ m p 2^(m-1) ∑_{p/2<i<p} i^(m-1) (mod p²) with m = n-3, and Fermat gives
--       8 (2^m - 1) A ≡ -6p (mod p²). So in the case at hand no prime factor has p - 1 ∣ n - 5.
--   H2: the Faulhaber + von Staudt-Clausen step above.
--   H3: the open core, now stated with Bernoulli numbers: n² ∤ num(B_{n-3}) for such n
--       (compare step H2 of oeis-a284760.R1.H4.R1.H2.R1 for primes).

namespace OMA.R_oeis_a284760_R1_H3_R1_H3_R1_H2_R1

/-- A prime factor with `p - 1 ∣ n - 5` (and `p - 1 ∤ n - 3`) has `p² ∤ ∑_{i<p} i^(n-3)`. -/
def H1 : Prop :=
  ∀ n p : ℕ, Odd n → p.Prime → p ∣ n → ¬ (p - 1) ∣ (n - 3) → (p - 1) ∣ (n - 5) →
    ¬ p ^ 2 ∣ ∑ i ∈ Finset.Ico 1 p, i ^ (n - 3)

/-- Faulhaber plus von Staudt-Clausen: `n⁴ ∣ S(n)` forces `n² ∣ num(B_{n-3})`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → Odd n → (∀ p : ℕ, p.Prime → p ∣ n → ¬ (p - 1) ∣ (n - 3)) →
    (∀ p : ℕ, p.Prime → p ∣ n → ¬ (p - 1) ∣ (n - 5)) →
    ¬ (n : ℤ) ^ 2 ∣ (bernoulli (n - 3)).num →
    (∑ i ∈ Finset.Ico 1 n, i ^ (n - 2)) % n ^ 4 ≠ 0

/-- The open core, in Bernoulli form. -/
def H3 : Prop :=
  ∀ n : ℕ, 1 < n → Odd n → ¬ n.Prime → (∀ p : ℕ, p.Prime → p ∣ n → ¬ (p - 1) ∣ (n - 3)) →
    (∀ p : ℕ, p.Prime → p ∣ n → p ^ 2 ∣ ∑ i ∈ Finset.Ico 1 p, i ^ (n - 3)) →
    ¬ (n : ℤ) ^ 2 ∣ (bernoulli (n - 3)).num

theorem main : H1 → H2 → H3 → OMA.R_oeis_a284760_R1_H3_R1_H3_R1.H2 := by
  intro h1 h2 h3
  unfold OMA.R_oeis_a284760_R1_H3_R1_H3_R1.H2
  intro n hn hodd hnp hall hA
  exact h2 n hn hodd hall
    (fun p hp hpn h5 => h1 n p hodd hp hpn (hall p hp hpn) h5 (hA p hp hpn))
    (h3 n hn hodd hnp hall hA)

end OMA.R_oeis_a284760_R1_H3_R1_H3_R1_H2_R1
