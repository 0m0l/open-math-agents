import OMAReductions.R_oeis_a262982_R1

-- Credit: @connoranderson
-- Finite two-witness verification for Zhi-Wei Sun’s OEIS A262982.
namespace TotientCoverage

private def shifts (value : α → ℕ) (mask : ℕ) : List α → ℕ
  | [] => 0
  | x :: xs => (mask <<< value x) ||| shifts value mask xs

private def unionBits (mask : α → ℕ) : List α → ℕ
  | [] => 0
  | x :: xs => mask x ||| unionBits mask xs

private def weight (y : ℕ) : ℕ :=
  y * ((y / ∏ p ∈ y.primeFactors, p) * ∏ p ∈ y.primeFactors, (p-1))

private def tri (z : ℕ) : ℕ := z*(z+1)/2
private def xs := List.range 18
private def ys := ((List.range 630).map Nat.succ).filter (fun y => weight y ≤ 100000)
private def zs := (List.range 446).map Nat.succ
private def triangleMask := shifts tri 1 zs
private def yMask (Y : List ℕ) := shifts weight triangleMask Y
private def spectrum (X Y : List ℕ) := shifts (fun x : ℕ => x^4) (yMask Y) X

private def side (b : ℕ) (s : Bool) : ℕ :=
  if b < 3 then spectrum (xs.filter (fun x => x.testBit b == s)) ys
  else spectrum xs (ys.filter (fun y => y.testBit (b-3) == s))

private def duplicated : ℕ := unionBits (fun b => side b true &&& side b false) (List.range 6)
private def exceptional : List ℕ := [2,6,20,26,40,82,89,105,305,416,470,725,6135,25430,90285]
private def low : ℕ := 2^99999-1
private def single : ℕ := spectrum xs ys
private def valid : ℕ := duplicated ||| shifts id 1 exceptional

set_option maxRecDepth 8000 in
private theorem coverage :
    ((single >>> 2) &&& low) = low ∧ ((valid >>> 2) &&& low) = low := by
  decide +kernel

private theorem shifts_sound {value : α → ℕ} {mask n : ℕ} {xs : List α}
    (h : (shifts value mask xs).testBit n = true) :
    ∃ x ∈ xs, ∃ j, mask.testBit j = true ∧ n = value x + j := by
  induction xs with
  | nil => simp [shifts] at h
  | cons x xs ih =>
    simp only [shifts, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hx,hbit⟩ | h
    · exact ⟨x,List.mem_cons_self,n-value x,hbit,by omega⟩
    · obtain ⟨y,hy,j,hj,eq⟩ := ih h
      exact ⟨y,List.mem_cons_of_mem x hy,j,hj,eq⟩

private theorem unionBits_sound {f : α → ℕ} {L : List α} {n : ℕ}
    (h : (unionBits f L).testBit n = true) : ∃ k ∈ L, (f k).testBit n = true := by
  induction L with
  | nil => simp [unionBits] at h
  | cons a l ih =>
    simp only [unionBits, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with ha | hl
    · exact ⟨a,List.mem_cons_self,ha⟩
    · obtain ⟨k,hk,h⟩ := ih hl
      exact ⟨k,List.mem_cons_of_mem a hk,h⟩

private theorem phi_square {y : ℕ} (hy : 0 < y) : (y^2).totient = y*y.totient := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr hy)
  simpa [pow_two, Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using
    Nat.totient_gcd_mul_totient_mul y y

private theorem weight_eq (y : ℕ) : weight y = (y^2).totient := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp [weight]
  · rw [phi_square hy, weight, ← Nat.totient_eq_div_primeFactors_mul]

private def representations (n : ℕ) : Set (ℕ × ℕ × ℕ) :=
  {p | 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.1^4 + (p.2.1^2).totient + tri p.2.2 = n}

private theorem finite_representations (n : ℕ) : (representations n).Finite := by
  refine ((Set.finite_Iic n).prod ((Set.finite_Iic n).prod (Set.finite_Iic n))).subset ?_
  rintro ⟨x,y,z⟩ ⟨hy,hz,h⟩
  change 0 < y at hy
  change 0 < z at hz
  change x^4+(y^2).totient+tri z=n at h
  change x ≤ n ∧ y ≤ n ∧ z ≤ n
  rw [phi_square hy] at h
  have hx := Nat.le_self_pow (by decide : 4≠0) x
  have hyy : y ≤ y*y.totient := Nat.le_mul_of_pos_right _ (Nat.totient_pos.mpr hy)
  have hzz : z ≤ tri z := by
    have : z*2 ≤ z*(z+1) := Nat.mul_le_mul_left _ (by omega)
    unfold tri; omega
  omega

private theorem y_pos {y : ℕ} (h : y ∈ ys) : 0 < y := by
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp h).1
  omega

private theorem spectrum_sound {X Y : List ℕ} {n : ℕ} (h : (spectrum X Y).testBit n = true) :
    ∃ x ∈ X, ∃ y ∈ Y, ∃ z, 0 < z ∧ x^4+(y^2).totient+tri z=n := by
  obtain ⟨x,hx,j,hj,hn⟩ := shifts_sound (xs := X) h
  obtain ⟨y,hy,k,hk,hj'⟩ := shifts_sound (xs := Y) hj
  obtain ⟨z,hz,l,hl,hk'⟩ := shifts_sound (xs := zs) hk
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
  refine ⟨x,hx,y,hy,_,Nat.succ_pos i,?_⟩
  have hzero := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hl
  rw [weight_eq] at hj'
  omega

private def bitClass (b : ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  if b < 3 then t.1.testBit b else t.2.1.testBit (b-3)

private theorem side_sound {n b : ℕ} {s : Bool} (h : (side b s).testBit n = true) :
    ∃ t ∈ representations n, bitClass b t = s := by
  unfold side at h
  split at h
  · rename_i hb
    obtain ⟨x,hx,y,hy,z,hz,H⟩ := spectrum_sound h
    refine ⟨⟨x,y,z⟩, ⟨y_pos hy,hz,H⟩, ?_⟩
    simpa [bitClass,hb] using (List.mem_filter.mp hx).2
  · rename_i hb
    obtain ⟨x,_,y,hy,z,hz,H⟩ := spectrum_sound h
    refine ⟨⟨x,y,z⟩, ⟨y_pos (List.mem_filter.mp hy).1,hz,H⟩, ?_⟩
    simpa [bitClass,hb] using (List.mem_filter.mp hy).2

private theorem two_sound {n : ℕ} (h : duplicated.testBit n = true) :
    2 ≤ (representations n).ncard := by
  obtain ⟨b,_,hb⟩ := unionBits_sound (L := List.range 6) h
  change ((side b true &&& side b false).testBit n) = true at hb
  rw [Nat.testBit_and, Bool.and_eq_true] at hb
  obtain ⟨p,hp,ht⟩ := side_sound hb.1
  obtain ⟨q,hq,hf⟩ := side_sound hb.2
  have hpq : p ≠ q := fun eq => by subst q; simp_all
  rw [← Set.ncard_pair hpq]
  exact Set.ncard_le_ncard (Set.pair_subset hp hq) (finite_representations n)

private theorem set_bit {n m : ℕ} (hn : 1 < n) (hn' : n ≤ 100000)
    (h : ((m >>> 2) &&& low) = low) : m.testBit n = true := by
  have hbit := congrArg (fun z : ℕ => z.testBit (n-2)) h
  have hi : n-2 < 99999 := by omega
  have e : 2 + (n-2) = n := by omega
  simpa only [low,Nat.testBit_and,Nat.testBit_two_pow_sub_one,decide_eq_true hi,
    Bool.and_true,Nat.testBit_shiftRight,e] using hbit

set_option maxRecDepth 8000 in
theorem solution : OMA.R_oeis_a262982_R1.H1 := by
  intro n hn hn'
  change 0 < (representations n).ncard ∧ ((representations n).ncard = 1 → _)
  constructor
  · obtain ⟨x,_,y,hy,z,hz,H⟩ := spectrum_sound (X := xs) (Y := ys) (set_bit (m := single) hn hn' coverage.1)
    exact (Set.ncard_pos (finite_representations n)).mpr ⟨⟨x,y,z⟩,y_pos hy,hz,H⟩
  · intro hcard
    have h := set_bit (m := valid) hn hn' coverage.2
    rw [valid, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · have := two_sound h
      omega
    · obtain ⟨v,hv,j,hj,e⟩ := shifts_sound h
      have ej := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hj
      have : n=v := by simpa [ej] using e
      subst v
      simpa [exceptional] using hv

end TotientCoverage

theorem OMA.solution : OMA.R_oeis_a262982_R1.H1 := TotientCoverage.solution

