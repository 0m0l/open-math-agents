import OMAReductions.R_oeis_a302249_R1
import Mathlib

-- Step oeis-a302249.R1.H1: hypothesis H1 of reduction oeis-a302249.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_oeis_a302249


namespace OMA.AuxStep

open OMA.S_oeis_a302249
open scoped BigOperators

def prim : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 14 ×ˢ Finset.range 15).filter (fun p => p.1.Coprime p.2)

def norm (p : ℕ × ℕ) : ℕ := p.1 ^ 2 + p.2 ^ 2

def scales (n : ℕ) (p : ℕ × ℕ) : Finset ℕ :=
  if norm p ∣ n then (n / norm p).divisors else ∅

theorem mem_scales (n : ℕ) (hn : 0 < n) (p : ℕ × ℕ) (hp : 0 < norm p)
    (d : ℕ) : d ∈ scales n p ↔ norm p * d ∣ n := by
  unfold scales
  split_ifs with h
  · have hnq : n / norm p ≠ 0 := by
      exact Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd hn h) hp)
    rw [Nat.mem_divisors, and_iff_left hnq, Nat.dvd_div_iff_mul_dvd h]
  · simp only [Finset.notMem_empty, false_iff]
    intro hd
    exact h (dvd_trans (dvd_mul_right _ _) hd)

theorem norm_mul (d u v : ℕ) : norm (d*u, d*v) = d*d*norm (u,v) := by
  unfold norm
  dsimp
  ring

theorem gdiv_sum (n : ℕ) (hn : 0 < n) (hn' : n ≤ 200) :
    gdiv n = ∑ p ∈ prim, (scales n p).card := by
  unfold gdiv
  rw [← Finset.card_sigma]
  symm
  apply Finset.card_bij (fun a _ => (a.2 * a.1.1, a.2 * a.1.2))
  · rintro ⟨⟨u,v⟩,d⟩ ha
    rw [Finset.mem_sigma] at ha
    rw [prim, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at ha
    obtain ⟨⟨⟨hu, _⟩, _⟩, hd⟩ := ha
    change 1 ≤ u ∧ u ≤ 14 at hu
    have hupos : 0 < u := hu.1
    have hq : 0 < norm (u,v) := by unfold norm; dsimp; positivity
    rw [mem_scales n hn _ hq] at hd
    have hdpos : 0 < d := by
      by_contra h
      have : d = 0 := by omega
      subst d
      simp [hn.ne'] at hd
    have hb : norm (u,v) * d ≤ n := Nat.le_of_dvd hn hd
    have huq : u ≤ norm (u,v) := by unfold norm; dsimp; nlinarith
    have hvq : v ≤ norm (u,v) := by unfold norm; dsimp; nlinarith
    have hub := Nat.mul_le_mul_left d huq
    have hvb := Nat.mul_le_mul_left d hvq
    rw [mul_comm d (norm (u,v))] at hub hvb
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
    dsimp
    refine ⟨⟨⟨Nat.succ_le_of_lt (Nat.mul_pos hdpos hupos), by omega⟩, by omega⟩, ?_, ?_⟩
    · change norm (d*u,d*v) ∣ n*(d*u)
      rw [norm_mul]
      obtain ⟨k,hk⟩ := hd
      refine ⟨k*u, ?_⟩
      rw [hk]
      ring
    · change norm (d*u,d*v) ∣ n*(d*v)
      rw [norm_mul]
      obtain ⟨k,hk⟩ := hd
      refine ⟨k*v, ?_⟩
      rw [hk]
      ring
  · rintro ⟨⟨u,v⟩,d⟩ ha ⟨⟨u',v'⟩,d'⟩ ha' h
    rw [Finset.mem_sigma] at ha ha'
    have hc := (Finset.mem_filter.mp ha.1).2
    have hc' := (Finset.mem_filter.mp ha'.1).2
    change Nat.gcd u v = 1 at hc
    change Nat.gcd u' v' = 1 at hc'
    have he := congrArg (fun p : ℕ × ℕ => p.1.gcd p.2) h
    dsimp at he
    rw [Nat.gcd_mul_left, Nat.gcd_mul_left, hc, hc', mul_one, mul_one] at he
    subst d'
    have hu : 0 < u := by
      have := (Finset.mem_filter.mp ha.1).1
      exact (Finset.mem_Icc.mp (Finset.mem_product.mp this).1).1
    have hq : 0 < norm (u,v) := by unfold norm; dsimp; positivity
    have hd := (mem_scales n hn _ hq d).mp ha.2
    have hdpos : 0 < d := by
      by_contra h
      have : d = 0 := by omega
      subst d
      simp [hn.ne'] at hd
    have hu' := Nat.mul_left_cancel hdpos (congrArg Prod.fst h)
    have hv' := Nat.mul_left_cancel hdpos (congrArg Prod.snd h)
    change u = u' at hu'
    change v = v' at hv'
    subst u'
    subst v'
    rfl
  · rintro ⟨x,y⟩ hp
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hp
    obtain ⟨⟨⟨hx, _⟩, _⟩, hdx, hdy⟩ := hp
    let d := x.gcd y
    let u := x / d
    let v := y / d
    have hd : 0 < d := Nat.gcd_pos_of_pos_left y hx
    have hxu : d*u = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)
    have hyv : d*v = y := Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)
    have hu : 0 < u := Nat.div_gcd_pos_of_pos_left y hx
    have hc : u.Coprime v := Nat.coprime_div_gcd_div_gcd hd
    have hq : 0 < norm (u,v) := by unfold norm; dsimp; positivity
    have hdiv := Nat.dvd_gcd hdx hdy
    rw [Nat.gcd_mul_left] at hdiv
    change norm (x,y) ∣ n*d at hdiv
    have hnm : norm (x,y) = d*d*norm (u,v) := by
      rw [← norm_mul, hxu, hyv]
    rw [hnm, mul_assoc, mul_comm n d] at hdiv
    have hdn : d*norm (u,v) ∣ n := Nat.dvd_of_mul_dvd_mul_left hd hdiv
    have hb : norm (u,v) ≤ n := le_trans (Nat.le_mul_of_pos_left _ hd) (Nat.le_of_dvd hn hdn)
    have hb' : norm (u,v) ≤ 200 := hb.trans hn'
    have hub : u ≤ 14 := by
      unfold norm at hb'
      dsimp at hb'
      by_contra h
      have : 15 ≤ u := by omega
      nlinarith
    have hvb : v < 15 := by
      unfold norm at hb'
      dsimp at hb'
      by_contra h
      have : 15 ≤ v := by omega
      nlinarith
    refine ⟨⟨(u,v),d⟩, ?_, ?_⟩
    · rw [Finset.mem_sigma]
      refine ⟨?_, (mem_scales n hn _ hq d).mpr (by simpa [mul_comm] using hdn)⟩
      rw [prim, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
      exact ⟨⟨⟨hu,hub⟩,hvb⟩,hc⟩
    · exact Prod.ext hxu hyv


def row (n u : ℕ) : ℕ :=
  ((List.range 15).map (fun v =>
    if u.Coprime v then (scales n (u,v)).card else 0)).sum

def fast (n : ℕ) : ℕ :=
  ((List.range' 1 14).map (row n)).sum

theorem gdiv_fast (n : ℕ) (hn : 0 < n) (hn' : n ≤ 200) : gdiv n = fast n := by
  rw [gdiv_sum n hn hn', prim, Finset.sum_filter, Finset.sum_product]
  unfold fast
  have h₁ : (Finset.Icc 1 14 : Finset ℕ) = (List.range' 1 14).toFinset := by decide
  rw [h₁, List.sum_toFinset _ (by decide)]
  congr 1

def values : List ℕ := [
  0, 1, 3, 2, 5, 4, 6, 2, 7, 3, 12, 2, 10, 4, 6, 8, 9, 4, 9, 2,
  20, 4, 6, 2, 14, 9, 12, 4, 10, 4, 24, 2, 11, 4, 12, 8, 15, 4, 6, 8,
  28, 4, 12, 2, 10, 12, 6, 2, 18, 3, 27, 8, 20, 4, 12, 8, 14, 4, 12, 2,
  40, 4, 6, 6, 13, 16, 12, 2, 20, 4, 24, 2, 21, 4, 12, 18, 10, 4, 24, 2,
  36, 5, 12, 2, 20, 16, 6, 8, 14, 4, 36, 8, 10, 4, 6, 8, 22, 4, 9, 6,
  45, 4, 24, 2, 28, 16, 12, 2, 20, 4, 24, 8, 18, 4, 12, 8, 20, 12, 6, 8,
  56, 3, 12, 8, 10, 16, 18, 2, 15, 4, 48, 2, 20, 4, 6, 16, 28, 4, 12, 2,
  40, 4, 6, 8, 27, 16, 12, 6, 20, 4, 54, 2, 14, 12, 12, 8, 40, 4, 6, 8,
  44, 4, 15, 2, 20, 16, 6, 2, 28, 9, 48, 6, 10, 4, 24, 18, 18, 4, 12, 2,
  60, 4, 24, 8, 14, 16, 12, 8, 10, 8, 24, 2, 26, 4, 12, 32, 15, 4, 18, 2,
  63]

def earlier : List ℕ := [1, 2, 4, 6, 8, 10, 20, 30, 40, 60, 100, 120, 180]

def tblRec (n : ℕ) : Bool :=
  (decide (0 < n)) && ((values.drop 1).take (n-1)).all (fun v => decide (v < values[n]!))

theorem table_1 (n : ℕ) (h : 1 ≤ n) (h' : n ≤ 10) :
    fast n = values[n]! ∧ (tblRec n = true ↔ n = 200 ∨ n ∈ earlier) := by
  interval_cases n <;> constructor <;> decide

theorem table_11 (n : ℕ) (h : 11 ≤ n) (h' : n ≤ 20) :
    fast n = values[n]! ∧ (tblRec n = true ↔ n = 200 ∨ n ∈ earlier) := by
  interval_cases n <;> constructor <;> decide

theorem table_21 (n : ℕ) (h : 21 ≤ n) (h' : n ≤ 30) :
    fast n = values[n]! ∧ (tblRec n = true ↔ n = 200 ∨ n ∈ earlier) := by
  interval_cases n <;> constructor <;> decide

theorem table_31 (n : ℕ) (h : 31 ≤ n) (h' : n ≤ 40) :
    fast n = values[n]! ∧ (tblRec n = true ↔ n = 200 ∨ n ∈ earlier) := by
  interval_cases n <;> constructor <;> decide

theorem table_41 (n : ℕ) (h : 41 ≤ n) (h' : n ≤ 50) :
    fast n = values[n]! ∧ (tblRec n = true ↔ n = 200 ∨ n ∈ earlier) := by
  interval_cases n <;> constructor <;> decide

theorem table_51 (n : ℕ) (h : 51 ≤ n) (h' : n ≤ 60) :
    fast n = values[n]! ∧ (tblRec n = true ↔ n = 200 ∨ n ∈ earlier) := by
  interval_cases n <;> constructor <;> decide

theorem table_61 (n : ℕ) (h : 61 ≤ n) (h' : n ≤ 70) :
    fast n = values[n]! ∧ (tblRec n = true ↔ n = 200 ∨ n ∈ earlier) := by
  interval_cases n <;> constructor <;> decide

theorem table_71 (n : ℕ) (h : 71 ≤ n) (h' : n ≤ 80) :
    fast n = values[n]! ∧ (tblRec n = true ↔ n = 200 ∨ n ∈ earlier) := by
  interval_cases n <;> constructor <;> decide

theorem table_81 (n : ℕ) (h : 81 ≤ n) (h' : n ≤ 90) :
    fast n = values[n]! ∧ (tblRec n = true ↔ n = 200 ∨ n ∈ earlier) := by
  interval_cases n <;> constructor <;> decide

theorem table_91 (n : ℕ) (h : 91 ≤ n) (h' : n ≤ 100) :
    fast n = values[n]! ∧ (tblRec n = true ↔ n = 200 ∨ n ∈ earlier) := by
  interval_cases n <;> constructor <;> decide

theorem table_101 (n : ℕ) (h : 101 ≤ n) (h' : n ≤ 110) :
    fast n = values[n]! ∧ (tblRec n = true ↔ n = 200 ∨ n ∈ earlier) := by
  interval_cases n <;> constructor <;> decide

theorem table_111 (n : ℕ) (h : 111 ≤ n) (h' : n ≤ 120) :
    fast n = values[n]! ∧ (tblRec n = true ↔ n = 200 ∨ n ∈ earlier) := by
  interval_cases n <;> constructor <;> decide

theorem table_121 (n : ℕ) (h : 121 ≤ n) (h' : n ≤ 130) :
    fast n = values[n]! ∧ (tblRec n = true ↔ n = 200 ∨ n ∈ earlier) := by
  interval_cases n <;> constructor <;> decide

theorem table_131 (n : ℕ) (h : 131 ≤ n) (h' : n ≤ 140) :
    fast n = values[n]! ∧ (tblRec n = true ↔ n = 200 ∨ n ∈ earlier) := by
  interval_cases n <;> constructor <;> decide

theorem table_141 (n : ℕ) (h : 141 ≤ n) (h' : n ≤ 150) :
    fast n = values[n]! ∧ (tblRec n = true ↔ n = 200 ∨ n ∈ earlier) := by
  interval_cases n <;> constructor <;> decide

theorem table_151 (n : ℕ) (h : 151 ≤ n) (h' : n ≤ 160) :
    fast n = values[n]! ∧ (tblRec n = true ↔ n = 200 ∨ n ∈ earlier) := by
  interval_cases n <;> constructor <;> decide

theorem table_161 (n : ℕ) (h : 161 ≤ n) (h' : n ≤ 170) :
    fast n = values[n]! ∧ (tblRec n = true ↔ n = 200 ∨ n ∈ earlier) := by
  interval_cases n <;> constructor <;> decide

theorem table_171 (n : ℕ) (h : 171 ≤ n) (h' : n ≤ 180) :
    fast n = values[n]! ∧ (tblRec n = true ↔ n = 200 ∨ n ∈ earlier) := by
  interval_cases n <;> constructor <;> decide

theorem table_181 (n : ℕ) (h : 181 ≤ n) (h' : n ≤ 190) :
    fast n = values[n]! ∧ (tblRec n = true ↔ n = 200 ∨ n ∈ earlier) := by
  interval_cases n <;> constructor <;> decide

theorem table_191 (n : ℕ) (h : 191 ≤ n) (h' : n ≤ 200) :
    fast n = values[n]! ∧ (tblRec n = true ↔ n = 200 ∨ n ∈ earlier) := by
  interval_cases n <;> constructor <;> decide

theorem table_all (n : ℕ) (hn : 0 < n) (hb : n ≤ 200) :
    fast n = values[n]! ∧ (tblRec n = true ↔ n = 200 ∨ n ∈ earlier) := by
  by_cases h1 : n ≤ 10
  · exact table_1 n (by omega) h1
  by_cases h11 : n ≤ 20
  · exact table_11 n (by omega) h11
  by_cases h21 : n ≤ 30
  · exact table_21 n (by omega) h21
  by_cases h31 : n ≤ 40
  · exact table_31 n (by omega) h31
  by_cases h41 : n ≤ 50
  · exact table_41 n (by omega) h41
  by_cases h51 : n ≤ 60
  · exact table_51 n (by omega) h51
  by_cases h61 : n ≤ 70
  · exact table_61 n (by omega) h61
  by_cases h71 : n ≤ 80
  · exact table_71 n (by omega) h71
  by_cases h81 : n ≤ 90
  · exact table_81 n (by omega) h81
  by_cases h91 : n ≤ 100
  · exact table_91 n (by omega) h91
  by_cases h101 : n ≤ 110
  · exact table_101 n (by omega) h101
  by_cases h111 : n ≤ 120
  · exact table_111 n (by omega) h111
  by_cases h121 : n ≤ 130
  · exact table_121 n (by omega) h121
  by_cases h131 : n ≤ 140
  · exact table_131 n (by omega) h131
  by_cases h141 : n ≤ 150
  · exact table_141 n (by omega) h141
  by_cases h151 : n ≤ 160
  · exact table_151 n (by omega) h151
  by_cases h161 : n ≤ 170
  · exact table_161 n (by omega) h161
  by_cases h171 : n ≤ 180
  · exact table_171 n (by omega) h171
  by_cases h181 : n ≤ 190
  · exact table_181 n (by omega) h181
  exact table_191 n (by omega) hb

theorem gdiv_values (n : ℕ) (hn : 0 < n) (hb : n ≤ 200) :
    gdiv n = values[n]! :=
  (gdiv_fast n hn hb).trans (table_all n hn hb).1

theorem values_length : values.length = 201 := by rfl

theorem mem_prefix (n v : ℕ) (hn : n ≤ 200) :
    v ∈ (values.drop 1).take (n-1) ↔ ∃ k, 0 < k ∧ k < n ∧ values[k]! = v := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, he⟩
    have hi' := hi
    rw [List.length_take, List.length_drop, values_length] at hi'
    have hk : 1 + i < n := by omega
    refine ⟨1+i, by omega, hk, ?_⟩
    rw [List.getElem_take, List.getElem_drop] at he
    rw [getElem!_pos values (1+i) (by rw [values_length]; omega)]
    exact he
  · rintro ⟨k, hk, hkn, he⟩
    have hi : k-1 < ((values.drop 1).take (n-1)).length := by
      rw [List.length_take, List.length_drop, values_length]
      omega
    refine ⟨k-1, hi, ?_⟩
    rw [List.getElem_take, List.getElem_drop]
    have heq : 1+(k-1) = k := by omega
    rw [← getElem!_pos values _ (by rw [values_length]; omega), heq]
    exact he

theorem isRec_tbl (n : ℕ) (hn : n ≤ 200) : IsRec n ↔ tblRec n = true := by
  unfold IsRec tblRec
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  apply and_congr_right
  intro hp
  simp only [decide_eq_true_eq]
  constructor
  · intro h v hv
    obtain ⟨k, hk, hkn, rfl⟩ := (mem_prefix n v hn).mp hv
    rw [← gdiv_values k hk (by omega), ← gdiv_values n hp hn]
    exact h k hk hkn
  · intro h k hk hkn
    rw [gdiv_values k hk (by omega), gdiv_values n hp hn]
    exact h _ ((mem_prefix n _ hn).mpr ⟨k, hk, hkn, rfl⟩)

theorem record_iff (n : ℕ) (hn : n ≤ 200) : IsRec n ↔ n = 200 ∨ n ∈ earlier := by
  by_cases hp : 0 < n
  · exact (isRec_tbl n hn).trans (table_all n hp hn).2
  · have he : n = 0 := by omega
    subst n
    simp [IsRec, earlier]

theorem earlier_lt (n : ℕ) (hn : n ∈ earlier) : n < 200 := by
  simp only [earlier, List.mem_cons, List.not_mem_nil, or_false] at hn
  omega

theorem nth_record : Nat.nth IsRec 13 = 200 := by
  classical
  have hrec : IsRec 200 := (record_iff 200 (by decide)).mpr (Or.inl rfl)
  have hset : (Finset.range 200).filter IsRec = earlier.toFinset := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
    constructor
    · rintro ⟨hn, hr⟩
      rcases (record_iff n (by omega)).mp hr with he | he
      · omega
      · exact he
    · intro he
      have hn := earlier_lt n he
      exact ⟨hn, (record_iff n (by omega)).mpr (Or.inr he)⟩
  have hcount : Nat.count IsRec 200 = 13 := by
    rw [Nat.count_eq_card_filter_range, hset]
    decide
  rw [← hcount]
  exact Nat.nth_count hrec

end OMA.AuxStep

theorem OMA.solution : OMA.R_oeis_a302249_R1.H1 := by
  unfold OMA.R_oeis_a302249_R1.H1 OMA.S_oeis_a302249.a OMA.S_oeis_a302249.A279254
  change OMA.S_oeis_a302249.gdiv (Nat.nth OMA.S_oeis_a302249.IsRec 13) = 63
  rw [OMA.AuxStep.nth_record, OMA.AuxStep.gdiv_values 200 (by decide) (by decide)]
  decide
