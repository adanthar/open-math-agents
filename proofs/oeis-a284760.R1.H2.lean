import OMAReductions.R_oeis_a284760_R1
import Mathlib.NumberTheory.Multiplicity

/-!
Step H2 of reduction R1 for A284760: if `4 ∣ n` then `n^4 ∤ S(n) = ∑_{i=1}^{n-1} i^(n-2)`.

Write `n = 2^(w+1) m` with `m` odd and `w ≥ 1`, and `e = n - 2` (even, `e ≥ w + 1`). We show
`S(n) ≡ 2^w (mod 2^(w+1))`, so already `2^(w+1) ∤ S(n)`, while `2^(w+1) ∣ n ∣ n^4`.

* Split `S(n)` into even and odd `i`. Each even term `(2j)^e` is divisible by `2^e`, hence by
  `2^(w+1)`.
* The odd terms `(2j+1)^e`, `j < 2^w m`, are periodic in `j` modulo `2^(w+1)` with period `2^w`,
  so their sum is `≡ m · T(w)`, where `T(w) = ∑_{j < 2^w} (2j+1)^e`.
* `T(w) ≡ 2^w (mod 2^(w+1))`, by induction on `w`: for even `e`,
  `(x + 2^(w+1))^e ≡ x^e (mod 2^(w+2))`, so `T(w+1) ≡ 2 T(w) (mod 2^(w+2))`.
* Since `m` is odd, `m · 2^w ≡ 2^w (mod 2^(w+1))`.
-/

namespace OMA.A284760H2

open Finset

/-- A sum of termwise congruent terms is congruent. -/
lemma sum_modEq {s : Finset ℕ} {f g : ℕ → ℕ} {M : ℕ} (h : ∀ i ∈ s, f i ≡ g i [MOD M]) :
    ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [MOD M] := by
  unfold Nat.ModEq
  rw [Finset.sum_nat_mod s M f, Finset.sum_nat_mod s M g]
  exact congrArg (· % M) (Finset.sum_congr rfl h)

/-- For even `e`, `(x + 2^(w+1))^e ≡ x^e (mod 2^(w+2))`. -/
lemma add_two_pow_pow_modEq (x w e : ℕ) (he : Even e) :
    (x + 2 ^ (w + 1)) ^ e ≡ x ^ e [MOD 2 ^ (w + 2)] := by
  obtain ⟨k, rfl⟩ := he
  rw [Nat.modEq_iff_dvd]
  have h := sq_dvd_add_pow_sub_sub ((2 : ℤ) ^ (w + 1)) (x : ℤ) (k + k)
  have h1 : (2 : ℤ) ^ (w + 2) ∣ ((2 : ℤ) ^ (w + 1)) ^ 2 := by
    rw [← pow_mul]
    exact pow_dvd_pow 2 (by omega)
  have h2 : (2 : ℤ) ^ (w + 2) ∣
      (x : ℤ) ^ (k + k - 1) * 2 ^ (w + 1) * ((k + k : ℕ) : ℤ) := by
    refine ⟨(x : ℤ) ^ (k + k - 1) * k, ?_⟩
    push_cast
    ring
  have h3 : (2 : ℤ) ^ (w + 2) ∣ ((x : ℤ) + 2 ^ (w + 1)) ^ (k + k) - (x : ℤ) ^ (k + k) := by
    have key : ((x : ℤ) + 2 ^ (w + 1)) ^ (k + k) - (x : ℤ) ^ (k + k) =
        (((x : ℤ) + 2 ^ (w + 1)) ^ (k + k) - (x : ℤ) ^ (k + k - 1) * 2 ^ (w + 1) * ((k + k : ℕ) : ℤ)
          - (x : ℤ) ^ (k + k)) + (x : ℤ) ^ (k + k - 1) * 2 ^ (w + 1) * ((k + k : ℕ) : ℤ) := by
      ring
    rw [key]
    exact dvd_add (dvd_trans h1 h) h2
  push_cast
  have key2 : (x : ℤ) ^ (k + k) - ((x : ℤ) + 2 ^ (w + 1)) ^ (k + k) =
      -(((x : ℤ) + 2 ^ (w + 1)) ^ (k + k) - (x : ℤ) ^ (k + k)) := by ring
  rw [key2]
  exact dvd_neg.2 h3

/-- `∑_{j < 2^w} (2j+1)^e ≡ 2^w (mod 2^(w+1))` for even `e`. -/
lemma sum_odd_pow_modEq (e : ℕ) (he : Even e) (w : ℕ) :
    ∑ j ∈ range (2 ^ w), (2 * j + 1) ^ e ≡ 2 ^ w [MOD 2 ^ (w + 1)] := by
  induction w with
  | zero => simp [Nat.ModEq]
  | succ w ih =>
    show ∑ j ∈ range (2 ^ (w + 1)), (2 * j + 1) ^ e ≡ 2 ^ (w + 1) [MOD 2 ^ (w + 2)]
    have hsplit : ∑ j ∈ range (2 ^ (w + 1)), (2 * j + 1) ^ e =
        ∑ j ∈ range (2 ^ w), (2 * j + 1) ^ e +
          ∑ j ∈ range (2 ^ w), (2 * (2 ^ w + j) + 1) ^ e := by
      rw [show 2 ^ (w + 1) = 2 ^ w + 2 ^ w by ring, Finset.sum_range_add]
    have hsecond : ∑ j ∈ range (2 ^ w), (2 * (2 ^ w + j) + 1) ^ e ≡
        ∑ j ∈ range (2 ^ w), (2 * j + 1) ^ e [MOD 2 ^ (w + 2)] := by
      refine sum_modEq fun j _ => ?_
      rw [show 2 * (2 ^ w + j) + 1 = 2 * j + 1 + 2 ^ (w + 1) by ring]
      exact add_two_pow_pow_modEq (2 * j + 1) w e he
    have h2 := ih.mul_left' 2
    rw [show 2 * 2 ^ (w + 1) = 2 ^ (w + 2) by ring, show 2 * 2 ^ w = 2 ^ (w + 1) by ring] at h2
    rw [hsplit]
    calc ∑ j ∈ range (2 ^ w), (2 * j + 1) ^ e + ∑ j ∈ range (2 ^ w), (2 * (2 ^ w + j) + 1) ^ e
        ≡ ∑ j ∈ range (2 ^ w), (2 * j + 1) ^ e + ∑ j ∈ range (2 ^ w), (2 * j + 1) ^ e
          [MOD 2 ^ (w + 2)] := Nat.ModEq.add_left _ hsecond
      _ = 2 * ∑ j ∈ range (2 ^ w), (2 * j + 1) ^ e := by ring
      _ ≡ 2 ^ (w + 1) [MOD 2 ^ (w + 2)] := h2

/-- Periodicity: `∑_{j < 2^w m} (2j+1)^e ≡ m · ∑_{j < 2^w} (2j+1)^e (mod 2^(w+1))`. -/
lemma sum_odd_pow_periodic (e w m : ℕ) :
    ∑ j ∈ range (2 ^ w * m), (2 * j + 1) ^ e ≡
      m * ∑ j ∈ range (2 ^ w), (2 * j + 1) ^ e [MOD 2 ^ (w + 1)] := by
  induction m with
  | zero => simp [Nat.ModEq]
  | succ m ih =>
    rw [show 2 ^ w * (m + 1) = 2 ^ w * m + 2 ^ w by ring, Finset.sum_range_add, add_mul, one_mul]
    refine Nat.ModEq.add ih (sum_modEq fun j _ => ?_)
    have hj : 2 * (2 ^ w * m + j) + 1 ≡ 2 * j + 1 [MOD 2 ^ (w + 1)] := by
      unfold Nat.ModEq
      rw [show 2 * (2 ^ w * m + j) + 1 = 2 * j + 1 + 2 ^ (w + 1) * m by ring,
        Nat.add_mul_mod_self_left]
    exact hj.pow e

/-- Splitting a sum over `range (2K)` into even and odd indices. -/
lemma sum_range_two_mul (f : ℕ → ℕ) (K : ℕ) :
    ∑ i ∈ range (2 * K), f i = ∑ j ∈ range K, f (2 * j) + ∑ j ∈ range K, f (2 * j + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 2 * (K + 1) = 2 * K + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, sum_range_succ]
    ring

end OMA.A284760H2

open Finset in
theorem OMA.solution : OMA.R_oeis_a284760_R1.H2 := by
  unfold OMA.R_oeis_a284760_R1.H2
  intro n hn h4 h0
  obtain ⟨v, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have hv : 2 ≤ v := by
    by_contra hlt
    push Not at hlt
    obtain ⟨r, rfl⟩ := hm
    interval_cases v <;> norm_num at h4 <;> omega
  obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
  have hm0 : 0 < m := hm.pos
  have hpw : 2 ^ (w + 1) = 2 * 2 ^ w := by ring
  have hwlt : w < 2 ^ w := Nat.lt_two_pow_self
  have hle : 2 ^ (w + 1) ≤ 2 ^ (w + 1) * m := Nat.le_mul_of_pos_right _ hm0
  have hKpos : 1 ≤ 2 ^ w * m := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hn2K : 2 ^ (w + 1) * m = 2 * (2 ^ w * m) := by rw [hpw]; ring
  have hpos : 0 < 2 ^ (w + 1) * m := by positivity
  have he_ge : w + 1 ≤ 2 ^ (w + 1) * m - 2 := by omega
  have he_even : Even (2 ^ (w + 1) * m - 2) := ⟨2 ^ w * m - 1, by omega⟩
  have he_pos : 0 < 2 ^ (w + 1) * m - 2 := by omega
  generalize hedef : 2 ^ (w + 1) * m - 2 = e at h0 he_ge he_even he_pos
  -- `S` is the sum of its even and odd terms
  have hS : ∑ i ∈ Ico 1 (2 ^ (w + 1) * m), i ^ e =
      ∑ j ∈ range (2 ^ w * m), (2 * j) ^ e + ∑ j ∈ range (2 ^ w * m), (2 * j + 1) ^ e := by
    have hIco : ∑ i ∈ Ico 1 (2 ^ (w + 1) * m), i ^ e = ∑ i ∈ range (2 ^ (w + 1) * m), i ^ e := by
      rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hpos]
      simp [zero_pow he_pos.ne']
    have hsplit := OMA.A284760H2.sum_range_two_mul (fun i => i ^ e) (2 ^ w * m)
    rw [hIco, hn2K, hsplit]
  -- the even terms vanish modulo `2^(w+1)`
  have hev : ∑ j ∈ range (2 ^ w * m), (2 * j) ^ e ≡ 0 [MOD 2 ^ (w + 1)] := by
    rw [Nat.modEq_zero_iff_dvd]
    refine Finset.dvd_sum fun j _ => ?_
    rw [mul_pow]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 he_ge) _
  -- the odd terms sum to `2^w` modulo `2^(w+1)`
  have hodd : ∑ j ∈ range (2 ^ w * m), (2 * j + 1) ^ e ≡ 2 ^ w [MOD 2 ^ (w + 1)] := by
    have h1 := OMA.A284760H2.sum_odd_pow_periodic e w m
    have h2 := (OMA.A284760H2.sum_odd_pow_modEq e he_even w).mul_left m
    have h3 : m * 2 ^ w ≡ 2 ^ w [MOD 2 ^ (w + 1)] := by
      obtain ⟨r, rfl⟩ := hm
      unfold Nat.ModEq
      rw [show (2 * r + 1) * 2 ^ w = 2 ^ w + 2 ^ (w + 1) * r by ring, Nat.add_mul_mod_self_left]
    exact h1.trans (h2.trans h3)
  have htot : ∑ i ∈ Ico 1 (2 ^ (w + 1) * m), i ^ e ≡ 2 ^ w [MOD 2 ^ (w + 1)] := by
    rw [hS]
    have := hev.add hodd
    rwa [zero_add] at this
  -- but `2^(w+1) ∣ n ∣ n^4` divides the sum
  have hdvd : 2 ^ (w + 1) ∣ ∑ i ∈ Ico 1 (2 ^ (w + 1) * m), i ^ e :=
    dvd_trans (dvd_trans (dvd_mul_right _ m) (dvd_pow_self _ (by norm_num)))
      (Nat.dvd_of_mod_eq_zero h0)
  have hlt : 2 ^ w < 2 ^ (w + 1) := by
    have : 0 < 2 ^ w := by positivity
    omega
  have hfin := htot
  unfold Nat.ModEq at hfin
  rw [Nat.mod_eq_zero_of_dvd hdvd, Nat.mod_eq_of_lt hlt] at hfin
  exact absurd hfin.symm (by positivity)
