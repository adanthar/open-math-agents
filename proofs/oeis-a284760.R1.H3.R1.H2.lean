import OMAReductions.R_oeis_a284760_R1_H3_R1
import Mathlib.NumberTheory.Multiplicity

/-!
Step H2 of reduction R1 of step H3 of reduction R1 for A284760.

Let `n` be odd, `p` prime with `p² ∣ n` and `p - 1 ∣ n - 3`. Write `n = p^k t` with `p ∤ t`
(so `k ≥ 2`), `e = n - 2` (odd), `m = e - 1 = n - 3`, `S = ∑_{i<n} i^e`, `V = ∑_{i<n} i^m`.

* Pairing `i ↔ n - i` (as for step H1): `2S ≡ e n V (mod n²)`.
* Lifting: for `p - 1 ∣ m`, `m ≠ 0`, `∑_{i < p^(j+1)} i^m ≡ -p^j (mod p^(j+1))`. By induction on
  `j`: write `i = p^j b + a` with `a < p^j`, `b < p`; then
  `(p^j b + a)^m ≡ a^m + m a^(m-1) p^j b (mod p^(2j))`, and `∑_{b<p} b ≡ 0 (mod p)`.
  The base case `j = 0` is Fermat.
* Periodicity mod `p^k` then gives `V ≡ t · (-p^(k-1)) (mod p^k)`, so `V = p^(k-1) W` with
  `W ≡ -t (mod p)`, in particular `p ∤ W`.
* If `n^4 ∣ S` then `p^(2k) ∣ 2S` and `p^(2k) ∣ n²`, hence `p^(2k) ∣ e n V = p^(2k-1) (e t W)`,
  so `p ∣ e t W`, which is impossible.
-/

namespace OMA.A284760H3H2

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

/-- Block decomposition of a sum over `range (P q)`. -/
lemma sum_range_mul_blocks (f : ℕ → ℤ) (P q : ℕ) :
    ∑ i ∈ range (P * q), f i = ∑ b ∈ range q, ∑ a ∈ range P, f (P * b + a) := by
  induction q with
  | zero => simp
  | succ q ih => rw [mul_add, mul_one, sum_range_add, ih, sum_range_succ]

/-- Base case (Fermat): `p ∣ ∑_{i<p} i^m + 1` when `p - 1 ∣ m` and `m ≠ 0`. -/
lemma base (p m : ℕ) (hp : p.Prime) (hm : (p - 1) ∣ m) (hm0 : m ≠ 0) :
    (p : ℤ) ∣ ∑ i ∈ range p, ((i : ℕ) : ℤ) ^ m + 1 := by
  have hfact : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  have hterm : ∀ i ∈ range p, ((i : ZMod p)) ^ m = if ¬ p ∣ i then 1 else 0 := by
    intro i _
    by_cases hpi : p ∣ i
    · rw [if_neg (not_not.2 hpi), (ZMod.natCast_eq_zero_iff i p).2 hpi]
      exact zero_pow hm0
    · rw [if_pos hpi]
      have hne : (i : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
      obtain ⟨c, hc⟩ := hm
      rw [hc, pow_mul, ZMod.pow_card_sub_one_eq_one hne, one_pow]
  rw [sum_congr rfl hterm, sum_boole]
  have hcnt : #((range p).filter (fun i => ¬ p ∣ i)) = p - 1 := by
    have h := card_filter_add_card_filter_not (s := range p) (fun i => p ∣ i)
    have h1 : #((range p).filter (fun i => p ∣ i)) = 1 := by
      rw [card_eq_one]
      refine ⟨0, ?_⟩
      ext i
      simp only [mem_filter, mem_range, mem_singleton]
      constructor
      · rintro ⟨hi, hd⟩
        exact Nat.eq_zero_of_dvd_of_lt hd hi
      · rintro rfl
        exact ⟨hp.pos, dvd_zero p⟩
    rw [h1, card_range] at h
    omega
  rw [hcnt, Nat.cast_sub hp.one_le, ZMod.natCast_self]
  simp

/-- `p ∣ ∑_{b<p} b` for an odd prime `p`. -/
lemma dvd_sum_range_id (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    (p : ℤ) ∣ ∑ b ∈ range p, ((b : ℕ) : ℤ) := by
  have h := Finset.sum_range_id_mul_two p
  have hodd : Odd p := hp.odd_of_ne_two hp2
  obtain ⟨r, hr⟩ := hodd
  have hsum : ∑ b ∈ range p, b = p * r := by
    have : (∑ b ∈ range p, b) * 2 = (p * r) * 2 := by rw [h, hr]; simp; ring
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) this
  rw [← Nat.cast_sum, hsum]
  push_cast
  exact dvd_mul_right _ _

/-- Lifting: `∑_{i < p^(j+1)} i^m ≡ -p^j (mod p^(j+1))` when `p - 1 ∣ m`, `m ≠ 0`. -/
lemma sum_prime_pow (p m : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hm : (p - 1) ∣ m) (hm0 : m ≠ 0)
    (j : ℕ) :
    (p : ℤ) ^ (j + 1) ∣ ∑ i ∈ range (p ^ (j + 1)), ((i : ℕ) : ℤ) ^ m + (p : ℤ) ^ j := by
  induction j with
  | zero => simpa using base p m hp hm hm0
  | succ j ih =>
    have hP : p ^ (j + 1 + 1) = p ^ (j + 1) * p := by ring
    rw [hP, sum_range_mul_blocks]
    -- abbreviations
    have hD : ∀ b ∈ range p, ∀ a ∈ range (p ^ (j + 1)),
        (p : ℤ) ^ (j + 1 + 1) ∣ ((p ^ (j + 1) * b + a : ℕ) : ℤ) ^ m -
          (((a : ℕ) : ℤ) ^ m + (m : ℤ) * ((a : ℕ) : ℤ) ^ (m - 1) *
            (((p : ℤ) ^ (j + 1)) * ((b : ℕ) : ℤ))) := by
      intro b _ a _
      have h := sq_dvd_add_pow_sub_sub (((p : ℤ) ^ (j + 1)) * ((b : ℕ) : ℤ)) ((a : ℕ) : ℤ) m
      have hPP : (p : ℤ) ^ (j + 1 + 1) ∣ (((p : ℤ) ^ (j + 1)) * ((b : ℕ) : ℤ)) ^ 2 := by
        rw [mul_pow, ← pow_mul]
        exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
      have key : ((p ^ (j + 1) * b + a : ℕ) : ℤ) ^ m -
          (((a : ℕ) : ℤ) ^ m + (m : ℤ) * ((a : ℕ) : ℤ) ^ (m - 1) *
            (((p : ℤ) ^ (j + 1)) * ((b : ℕ) : ℤ))) =
          (((a : ℕ) : ℤ) + ((p : ℤ) ^ (j + 1)) * ((b : ℕ) : ℤ)) ^ m -
            ((a : ℕ) : ℤ) ^ (m - 1) * (((p : ℤ) ^ (j + 1)) * ((b : ℕ) : ℤ)) * (m : ℤ) -
            ((a : ℕ) : ℤ) ^ m := by
        push_cast
        ring
      rw [key]
      exact dvd_trans hPP h
    -- split off the error terms
    have e1 : ∀ b : ℕ, ∑ a ∈ range (p ^ (j + 1)), (((a : ℕ) : ℤ) ^ m + (m : ℤ) *
        ((a : ℕ) : ℤ) ^ (m - 1) * (((p : ℤ) ^ (j + 1)) * ((b : ℕ) : ℤ))) =
        ∑ a ∈ range (p ^ (j + 1)), ((a : ℕ) : ℤ) ^ m +
          (m : ℤ) * (∑ a ∈ range (p ^ (j + 1)), ((a : ℕ) : ℤ) ^ (m - 1)) * (p : ℤ) ^ (j + 1) *
            ((b : ℕ) : ℤ) := by
      intro b
      rw [sum_add_distrib, ← sum_mul, ← mul_sum]
      ring
    have hX : ∑ b ∈ range p, ∑ a ∈ range (p ^ (j + 1)), ((p ^ (j + 1) * b + a : ℕ) : ℤ) ^ m =
        ∑ b ∈ range p, ∑ a ∈ range (p ^ (j + 1)), (((p ^ (j + 1) * b + a : ℕ) : ℤ) ^ m -
          (((a : ℕ) : ℤ) ^ m + (m : ℤ) * ((a : ℕ) : ℤ) ^ (m - 1) *
            (((p : ℤ) ^ (j + 1)) * ((b : ℕ) : ℤ)))) +
        ∑ b ∈ range p, ∑ a ∈ range (p ^ (j + 1)), (((a : ℕ) : ℤ) ^ m + (m : ℤ) *
          ((a : ℕ) : ℤ) ^ (m - 1) * (((p : ℤ) ^ (j + 1)) * ((b : ℕ) : ℤ))) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun b _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun a _ => ?_
      ring
    have hT : ∑ b ∈ range p, ∑ a ∈ range (p ^ (j + 1)), (((a : ℕ) : ℤ) ^ m + (m : ℤ) *
          ((a : ℕ) : ℤ) ^ (m - 1) * (((p : ℤ) ^ (j + 1)) * ((b : ℕ) : ℤ))) =
        (p : ℤ) * ∑ a ∈ range (p ^ (j + 1)), ((a : ℕ) : ℤ) ^ m +
          (m : ℤ) * (∑ a ∈ range (p ^ (j + 1)), ((a : ℕ) : ℤ) ^ (m - 1)) * (p : ℤ) ^ (j + 1) *
            ∑ b ∈ range p, ((b : ℕ) : ℤ) := by
      rw [sum_congr rfl fun b _ => e1 b, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
        ← mul_sum]
    rw [hX, hT]
    have h1 : (p : ℤ) ^ (j + 1 + 1) ∣ ∑ b ∈ range p, ∑ a ∈ range (p ^ (j + 1)),
        (((p ^ (j + 1) * b + a : ℕ) : ℤ) ^ m -
          (((a : ℕ) : ℤ) ^ m + (m : ℤ) * ((a : ℕ) : ℤ) ^ (m - 1) *
            (((p : ℤ) ^ (j + 1)) * ((b : ℕ) : ℤ)))) :=
      dvd_sum fun b hb => dvd_sum fun a ha => hD b hb a ha
    have h2 : (p : ℤ) ^ (j + 1 + 1) ∣
        (p : ℤ) * ∑ a ∈ range (p ^ (j + 1)), ((a : ℕ) : ℤ) ^ m + (p : ℤ) ^ (j + 1) := by
      have := mul_dvd_mul_left (p : ℤ) ih
      rw [show (p : ℤ) * (p : ℤ) ^ (j + 1) = (p : ℤ) ^ (j + 1 + 1) by ring,
        show (p : ℤ) * (∑ i ∈ range (p ^ (j + 1)), ((i : ℕ) : ℤ) ^ m + (p : ℤ) ^ j) =
          (p : ℤ) * ∑ a ∈ range (p ^ (j + 1)), ((a : ℕ) : ℤ) ^ m + (p : ℤ) ^ (j + 1) by ring]
        at this
      exact this
    have h3 : (p : ℤ) ^ (j + 1 + 1) ∣
        (m : ℤ) * (∑ a ∈ range (p ^ (j + 1)), ((a : ℕ) : ℤ) ^ (m - 1)) * (p : ℤ) ^ (j + 1) *
          ∑ b ∈ range p, ((b : ℕ) : ℤ) := by
      obtain ⟨c, hc⟩ := dvd_sum_range_id p hp hp2
      rw [hc]
      exact ⟨(m : ℤ) * (∑ a ∈ range (p ^ (j + 1)), ((a : ℕ) : ℤ) ^ (m - 1)) * c, by ring⟩
    have key : ∀ D A Q : ℤ, D + ((p : ℤ) * A + Q) + (p : ℤ) ^ (j + 1) =
        D + (((p : ℤ) * A + (p : ℤ) ^ (j + 1)) + Q) := fun D A Q => by ring
    rw [key]
    exact dvd_add h1 (dvd_add h2 h3)

/-- Periodicity: `p^k ∣ ∑_{i < p^k t} i^m - t ∑_{i < p^k} i^m`. -/
lemma sum_periodic (P t m : ℕ) :
    (P : ℤ) ∣ ∑ i ∈ range (P * t), ((i : ℕ) : ℤ) ^ m -
      (t : ℤ) * ∑ i ∈ range P, ((i : ℕ) : ℤ) ^ m := by
  rw [sum_range_mul_blocks]
  have key : ∑ b ∈ range t, ∑ a ∈ range P, ((P * b + a : ℕ) : ℤ) ^ m -
      (t : ℤ) * ∑ i ∈ range P, ((i : ℕ) : ℤ) ^ m =
      ∑ b ∈ range t, ∑ a ∈ range P, (((P * b + a : ℕ) : ℤ) ^ m - ((a : ℕ) : ℤ) ^ m) := by
    simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  rw [key]
  refine dvd_sum fun b _ => dvd_sum fun a _ => ?_
  have h := sub_dvd_pow_sub_pow ((P * b + a : ℕ) : ℤ) ((a : ℕ) : ℤ) m
  have hP : (P : ℤ) ∣ ((P * b + a : ℕ) : ℤ) - ((a : ℕ) : ℤ) := ⟨b, by push_cast; ring⟩
  exact dvd_trans hP h

end OMA.A284760H3H2

open Finset in
theorem OMA.solution : OMA.R_oeis_a284760_R1_H3_R1.H2 := by
  unfold OMA.R_oeis_a284760_R1_H3_R1.H2
  intro n p hodd hp hsq hpd h0
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 (dvd_trans (by norm_num) hsq))
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.2 hodd) ⟨0, rfl⟩
  obtain ⟨k, t, ht, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn0 p hp.one_lt.ne'
  have hk : 2 ≤ k := by
    by_contra hlt
    push Not at hlt
    interval_cases k
    · simp only [pow_zero, one_mul] at hsq
      exact ht (dvd_trans (dvd_pow_self p two_ne_zero) hsq)
    · rw [pow_one, pow_two] at hsq
      exact ht (Nat.dvd_of_mul_dvd_mul_left hp.pos hsq)
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have ht0 : 0 < t := by
    rcases Nat.eq_zero_or_pos t with rfl | h
    · exact absurd (dvd_zero p) ht
    · exact h
  have hpj : p ^ 2 ≤ p ^ (j + 1) := Nat.pow_le_pow_right hp.pos (by omega)
  have hp9 : 9 ≤ p ^ 2 := by nlinarith
  have hN : 9 ≤ p ^ (j + 1) * t := le_trans (le_trans hp9 hpj) (Nat.le_mul_of_pos_right _ ht0)
  have hNodd : Odd (p ^ (j + 1) * t) := hodd
  have he_odd : Odd (p ^ (j + 1) * t - 2) := by
    obtain ⟨r, hr⟩ := hNodd
    exact ⟨r - 1, by omega⟩
  have hpd' : (p - 1) ∣ (p ^ (j + 1) * t - 2 - 1) := by
    rw [show p ^ (j + 1) * t - 2 - 1 = p ^ (j + 1) * t - 3 by omega]
    exact hpd
  have hm0 : p ^ (j + 1) * t - 2 - 1 ≠ 0 := by omega
  generalize hedef : p ^ (j + 1) * t - 2 = e at h0 he_odd hpd' hm0
  have he2 : e + 2 = p ^ (j + 1) * t := by omega
  -- (A) pairing: `N² ∣ 2 S - e N V`
  have hrefl : ∑ i ∈ Ico 1 (p ^ (j + 1) * t), (((p ^ (j + 1) * t : ℕ) : ℤ) - i) ^ e =
      ∑ i ∈ Ico 1 (p ^ (j + 1) * t), ((i : ℕ) : ℤ) ^ e := by
    have h := Finset.sum_Ico_reflect (fun i => ((i : ℕ) : ℤ) ^ e) 1
      (m := p ^ (j + 1) * t) (n := p ^ (j + 1) * t) (by omega)
    rw [show p ^ (j + 1) * t + 1 - p ^ (j + 1) * t = 1 by omega,
      show p ^ (j + 1) * t + 1 - 1 = p ^ (j + 1) * t by omega] at h
    rw [← h]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_Ico] at hi
    rw [Nat.cast_sub (show i ≤ p ^ (j + 1) * t by omega)]
  have hA : ((p ^ (j + 1) * t : ℕ) : ℤ) ^ 2 ∣
      2 * ∑ i ∈ Ico 1 (p ^ (j + 1) * t), ((i : ℕ) : ℤ) ^ e -
        (e : ℤ) * ((p ^ (j + 1) * t : ℕ) : ℤ) *
          ∑ i ∈ Ico 1 (p ^ (j + 1) * t), ((i : ℕ) : ℤ) ^ (e - 1) := by
    have hsum : 2 * ∑ i ∈ Ico 1 (p ^ (j + 1) * t), ((i : ℕ) : ℤ) ^ e -
        (e : ℤ) * ((p ^ (j + 1) * t : ℕ) : ℤ) *
          ∑ i ∈ Ico 1 (p ^ (j + 1) * t), ((i : ℕ) : ℤ) ^ (e - 1) =
        ∑ i ∈ Ico 1 (p ^ (j + 1) * t), ((((p ^ (j + 1) * t : ℕ) : ℤ) - i) ^ e +
          ((i : ℕ) : ℤ) ^ e -
          (e : ℤ) * ((p ^ (j + 1) * t : ℕ) : ℤ) * ((i : ℕ) : ℤ) ^ (e - 1)) := by
      rw [sum_sub_distrib, sum_add_distrib, hrefl, ← mul_sum]
      ring
    rw [hsum]
    exact dvd_sum fun i _ => OMA.A284760H3H2.pair_dvd _ _ e he_odd
  -- (B) `V ≡ -t p^j (mod p^(j+1))`
  have hVrange : ∑ i ∈ Ico 1 (p ^ (j + 1) * t), ((i : ℕ) : ℤ) ^ (e - 1) =
      ∑ i ∈ range (p ^ (j + 1) * t), ((i : ℕ) : ℤ) ^ (e - 1) := by
    have hpos : 0 < p ^ (j + 1) * t := by omega
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hpos]
    simp [zero_pow hm0]
  have hV : (p : ℤ) ^ (j + 1) ∣
      ∑ i ∈ Ico 1 (p ^ (j + 1) * t), ((i : ℕ) : ℤ) ^ (e - 1) + (t : ℤ) * (p : ℤ) ^ j := by
    rw [hVrange]
    have h1 := OMA.A284760H3H2.sum_periodic (p ^ (j + 1)) t (e - 1)
    have h2 := OMA.A284760H3H2.sum_prime_pow p (e - 1) hp hp2 hpd' hm0 j
    push_cast at h1
    have key : ∑ i ∈ range (p ^ (j + 1) * t), ((i : ℕ) : ℤ) ^ (e - 1) + (t : ℤ) * (p : ℤ) ^ j =
        (∑ i ∈ range (p ^ (j + 1) * t), ((i : ℕ) : ℤ) ^ (e - 1) -
          (t : ℤ) * ∑ i ∈ range (p ^ (j + 1)), ((i : ℕ) : ℤ) ^ (e - 1)) +
        (t : ℤ) * (∑ i ∈ range (p ^ (j + 1)), ((i : ℕ) : ℤ) ^ (e - 1) + (p : ℤ) ^ j) := by ring
    rw [key]
    exact dvd_add h1 (dvd_mul_of_dvd_right h2 (t : ℤ))
  -- write `V = p^j W` with `p ∣ W + t`
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hVj : (p : ℤ) ^ j ∣ ∑ i ∈ Ico 1 (p ^ (j + 1) * t), ((i : ℕ) : ℤ) ^ (e - 1) := by
    have h1 : (p : ℤ) ^ j ∣ (p : ℤ) ^ (j + 1) := pow_dvd_pow _ (by omega)
    have h2 := dvd_trans h1 hV
    have h3 : (p : ℤ) ^ j ∣ (t : ℤ) * (p : ℤ) ^ j := dvd_mul_left _ _
    exact (dvd_add_left h3).1 h2
  obtain ⟨W, hW⟩ := hVj
  have hWt : (p : ℤ) ∣ W + t := by
    rw [hW, show (p : ℤ) ^ j * W + (t : ℤ) * (p : ℤ) ^ j = (p : ℤ) ^ j * (W + t) by ring,
      pow_succ] at hV
    exact (mul_dvd_mul_iff_left (pow_ne_zero j hp0)).1 hV
  -- (C) contradiction
  have hS : (p : ℤ) ^ (2 * (j + 1)) ∣ 2 * ∑ i ∈ Ico 1 (p ^ (j + 1) * t), ((i : ℕ) : ℤ) ^ e := by
    have hdvd : (p ^ (j + 1) * t) ^ 4 ∣ ∑ i ∈ Ico 1 (p ^ (j + 1) * t), i ^ e :=
      Nat.dvd_of_mod_eq_zero h0
    have hpd2 : p ^ (2 * (j + 1)) ∣ ∑ i ∈ Ico 1 (p ^ (j + 1) * t), i ^ e := by
      refine dvd_trans ?_ hdvd
      rw [mul_pow, ← pow_mul]
      exact dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) _
    have := Int.natCast_dvd_natCast.2 hpd2
    push_cast at this
    exact dvd_mul_of_dvd_right this 2
  have hpN : (p : ℤ) ^ (2 * (j + 1)) ∣ ((p ^ (j + 1) * t : ℕ) : ℤ) ^ 2 := by
    push_cast
    rw [mul_pow, ← pow_mul, mul_comm (j + 1) 2]
    exact dvd_mul_right _ _
  have hC : (p : ℤ) ^ (2 * (j + 1)) ∣
      (e : ℤ) * ((p ^ (j + 1) * t : ℕ) : ℤ) *
        ∑ i ∈ Ico 1 (p ^ (j + 1) * t), ((i : ℕ) : ℤ) ^ (e - 1) := by
    have := dvd_sub hS (dvd_trans hpN hA)
    rwa [sub_sub_cancel] at this
  have hC' : (p : ℤ) ∣ (e : ℤ) * t * W := by
    rw [hW, show (e : ℤ) * ((p ^ (j + 1) * t : ℕ) : ℤ) * ((p : ℤ) ^ j * W) =
        (p : ℤ) ^ (2 * j + 1) * ((e : ℤ) * t * W) by push_cast; ring,
      show 2 * (j + 1) = (2 * j + 1) + 1 by ring, pow_succ] at hC
    exact (mul_dvd_mul_iff_left (pow_ne_zero _ hp0)).1 hC
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  rcases hpZ.dvd_or_dvd hC' with h | h
  · rcases hpZ.dvd_or_dvd h with h | h
    · have hpe : p ∣ e := Int.natCast_dvd_natCast.1 h
      have hpe2 : p ∣ e + 2 := by
        rw [he2]
        exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) t
      have : p ∣ 2 := (Nat.dvd_add_right hpe).1 hpe2
      have := Nat.le_of_dvd (by norm_num) this
      omega
    · exact ht (Int.natCast_dvd_natCast.1 h)
  · have := (dvd_add_right h).1 hWt
    exact ht (Int.natCast_dvd_natCast.1 this)
