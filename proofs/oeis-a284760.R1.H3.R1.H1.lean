import OMAReductions.R_oeis_a284760_R1_H3_R1
import Mathlib.NumberTheory.Multiplicity

/-!
Step H1 of reduction R1 of step H3 of reduction R1 for A284760.

Let `n = p t` be odd, `p` prime, `p ∤ t`, `p - 1 ∣ n - 3`, and `e = n - 2` (odd). Write
`S = ∑_{i=1}^{n-1} i^e` and `V = ∑_{i=1}^{n-1} i^(e-1)`.

* Pairing `i ↔ n - i`: since `e` is odd, `(n - i)^e + i^e ≡ e n i^(e-1) (mod n²)`, and
  `i ↦ n - i` permutes `{1, …, n-1}`, so `2S ≡ e n V (mod n²)`.
* By Fermat, `i^(e-1) ≡ 1 (mod p)` when `p ∤ i` (as `p - 1 ∣ e - 1`), and `≡ 0` when `p ∣ i`
  (for `n > 3`). There are `n - t` indices with `p ∤ i`, so `V ≡ n - t ≡ -t (mod p)`.
* If `p² ∣ S` then `p² ∣ e n V = p (e t V)`, so `p ∣ e t V`. But `p ∤ e` (as `p ∣ n`, `p > 2`),
  `p ∤ t`, and `p ∤ V`. Hence `p² ∤ S`, so `n^4 ∤ S`. (The case `n = 3` is checked directly.)
-/

namespace OMA.A284760H3H1

open Finset

/-- Pairing: for odd `e`, `N² ∣ (N - x)^e + x^e - e N x^(e-1)`. -/
lemma pair_dvd (N x : ℤ) (e : ℕ) (he : Odd e) :
    N ^ 2 ∣ (N - x) ^ e + x ^ e - (e : ℤ) * N * x ^ (e - 1) := by
  have h := sq_dvd_add_pow_sub_sub N (-x) e
  have h1 : (-x) ^ (e - 1) = x ^ (e - 1) := (Nat.Odd.sub_odd he odd_one).neg_pow x
  have h2 : (-x) ^ e = -x ^ e := he.neg_pow x
  rw [h1, h2] at h
  have key : (N - x) ^ e + x ^ e - (e : ℤ) * N * x ^ (e - 1) =
      (-x + N) ^ e - x ^ (e - 1) * N * (e : ℤ) - -x ^ e := by ring
  rw [key]
  exact h

end OMA.A284760H3H1

open Finset in
theorem OMA.solution : OMA.R_oeis_a284760_R1_H3_R1.H1 := by
  unfold OMA.R_oeis_a284760_R1_H3_R1.H1
  intro n p hodd hp hpn hsq hpd h0
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 hpn)
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  obtain ⟨t, rfl⟩ := hpn
  have ht : ¬ p ∣ t := fun h => hsq (by rw [pow_two]; exact Nat.mul_dvd_mul_left p h)
  have ht0 : 0 < t := by
    rcases Nat.eq_zero_or_pos t with rfl | h
    · exact absurd (dvd_zero p) ht
    · exact h
  have hN3 : 3 ≤ p * t := le_trans hp3 (Nat.le_mul_of_pos_right p ht0)
  rcases (show p * t = 3 ∨ 3 < p * t by omega) with h3 | h3
  · rw [h3] at h0
    revert h0
    decide
  -- main case `n = p t > 3`
  have hNodd : Odd (p * t) := hodd
  have he_odd : Odd (p * t - 2) := by
    obtain ⟨r, hr⟩ := hNodd
    exact ⟨r - 1, by omega⟩
  have hpd' : (p - 1) ∣ (p * t - 2 - 1) := by
    rw [show p * t - 2 - 1 = p * t - 3 by omega]
    exact hpd
  have he1 : p * t - 2 - 1 ≠ 0 := by
    obtain ⟨r, hr⟩ := hNodd
    omega
  generalize hedef : p * t - 2 = e at h0 he_odd hpd' he1
  have he2 : e + 2 = p * t := by omega
  -- (A) `(p t)² ∣ 2 S - e (p t) V` in `ℤ`
  have hrefl : ∑ i ∈ Ico 1 (p * t), (((p * t : ℕ) : ℤ) - i) ^ e =
      ∑ i ∈ Ico 1 (p * t), ((i : ℕ) : ℤ) ^ e := by
    have h := Finset.sum_Ico_reflect (fun j => ((j : ℕ) : ℤ) ^ e) 1 (m := p * t) (n := p * t)
      (by omega)
    rw [show p * t + 1 - p * t = 1 by omega, show p * t + 1 - 1 = p * t by omega] at h
    rw [← h]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_Ico] at hj
    rw [Nat.cast_sub (show j ≤ p * t by omega)]
  have hA : ((p * t : ℕ) : ℤ) ^ 2 ∣ 2 * ∑ i ∈ Ico 1 (p * t), ((i : ℕ) : ℤ) ^ e -
      (e : ℤ) * ((p * t : ℕ) : ℤ) * ∑ i ∈ Ico 1 (p * t), ((i : ℕ) : ℤ) ^ (e - 1) := by
    have hsum : 2 * ∑ i ∈ Ico 1 (p * t), ((i : ℕ) : ℤ) ^ e -
        (e : ℤ) * ((p * t : ℕ) : ℤ) * ∑ i ∈ Ico 1 (p * t), ((i : ℕ) : ℤ) ^ (e - 1) =
        ∑ i ∈ Ico 1 (p * t), ((((p * t : ℕ) : ℤ) - i) ^ e + ((i : ℕ) : ℤ) ^ e -
          (e : ℤ) * ((p * t : ℕ) : ℤ) * ((i : ℕ) : ℤ) ^ (e - 1)) := by
      rw [sum_sub_distrib, sum_add_distrib, hrefl, ← mul_sum]
      ring
    rw [hsum]
    exact dvd_sum fun i _ => OMA.A284760H3H1.pair_dvd _ _ e he_odd
  -- (B) `V ≡ -t (mod p)`
  have hfact : Fact p.Prime := ⟨hp⟩
  have hterm : ∀ i ∈ Ico 1 (p * t),
      ((i : ZMod p)) ^ (e - 1) = if ¬ p ∣ i then 1 else 0 := by
    intro i _
    by_cases hpi : p ∣ i
    · rw [if_neg (not_not.2 hpi), (ZMod.natCast_eq_zero_iff i p).2 hpi]
      exact zero_pow he1
    · rw [if_pos hpi]
      have hne : (i : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
      obtain ⟨c, hc⟩ := hpd'
      rw [hc, pow_mul, ZMod.pow_card_sub_one_eq_one hne, one_pow]
  have hcnt : #((Ico 1 (p * t)).filter (fun i => p ∣ i)) = t - 1 := by
    have hI : Ico 1 (p * t) = Ioc 0 (p * t - 1) := by
      ext x
      simp only [mem_Ico, mem_Ioc]
      omega
    rw [hI, Nat.Ioc_filter_dvd_card_eq_div]
    apply Nat.div_eq_of_lt_le
    · have h1 : (t - 1) * p = p * t - p := by rw [Nat.sub_mul, one_mul, mul_comm]
      have h2 : p ≤ p * t := Nat.le_mul_of_pos_right p ht0
      omega
    · have h1 : (t - 1 + 1) * p = p * t := by rw [Nat.sub_add_cancel ht0, mul_comm]
      omega
  have hcnt' : #((Ico 1 (p * t)).filter (fun i => ¬ p ∣ i)) = p * t - t := by
    have h := card_filter_add_card_filter_not (s := Ico 1 (p * t)) (fun i => p ∣ i)
    rw [hcnt, Nat.card_Ico] at h
    omega
  have hB : (p : ℤ) ∣ ∑ i ∈ Ico 1 (p * t), ((i : ℕ) : ℤ) ^ (e - 1) + (t : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [sum_congr rfl hterm, sum_boole, hcnt', Nat.cast_sub (Nat.le_mul_of_pos_left t hp.pos),
      Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_sub, neg_add_cancel]
  -- (C) contradiction
  have hS : (p : ℤ) ^ 2 ∣ 2 * ∑ i ∈ Ico 1 (p * t), ((i : ℕ) : ℤ) ^ e := by
    have hdvd : (p * t) ^ 4 ∣ ∑ i ∈ Ico 1 (p * t), i ^ e := Nat.dvd_of_mod_eq_zero h0
    have hp2d : p ^ 2 ∣ ∑ i ∈ Ico 1 (p * t), i ^ e :=
      dvd_trans (pow_dvd_pow_of_dvd (dvd_mul_right p t) 2 |>.trans
        (pow_dvd_pow (p * t) (by norm_num))) hdvd
    have := Int.natCast_dvd_natCast.2 hp2d
    push_cast at this
    exact dvd_mul_of_dvd_right this 2
  have hpN : (p : ℤ) ^ 2 ∣ ((p * t : ℕ) : ℤ) ^ 2 := by
    push_cast
    exact pow_dvd_pow_of_dvd (dvd_mul_right _ _) 2
  have hC : (p : ℤ) ^ 2 ∣
      (e : ℤ) * ((p * t : ℕ) : ℤ) * ∑ i ∈ Ico 1 (p * t), ((i : ℕ) : ℤ) ^ (e - 1) := by
    have := dvd_sub hS (dvd_trans hpN hA)
    rwa [sub_sub_cancel] at this
  have hC' : (p : ℤ) ∣ (e : ℤ) * t * ∑ i ∈ Ico 1 (p * t), ((i : ℕ) : ℤ) ^ (e - 1) := by
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [show (e : ℤ) * ((p * t : ℕ) : ℤ) * ∑ i ∈ Ico 1 (p * t), ((i : ℕ) : ℤ) ^ (e - 1) =
        (p : ℤ) * ((e : ℤ) * t * ∑ i ∈ Ico 1 (p * t), ((i : ℕ) : ℤ) ^ (e - 1)) by push_cast; ring,
      pow_two] at hC
    exact (mul_dvd_mul_iff_left hp0).1 hC
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  rcases hpZ.dvd_or_dvd hC' with h | h
  · rcases hpZ.dvd_or_dvd h with h | h
    · -- `p ∣ e` and `p ∣ e + 2` give `p ∣ 2`
      have hpe : p ∣ e := Int.natCast_dvd_natCast.1 h
      have hpe2 : p ∣ e + 2 := by rw [he2]; exact dvd_mul_right p t
      have : p ∣ 2 := (Nat.dvd_add_right hpe).1 hpe2
      have := Nat.le_of_dvd (by norm_num) this
      omega
    · exact ht (Int.natCast_dvd_natCast.1 h)
  · -- `p ∣ V` and `p ∣ V + t` give `p ∣ t`
    have := (dvd_add_right h).1 hB
    exact ht (Int.natCast_dvd_natCast.1 this)
