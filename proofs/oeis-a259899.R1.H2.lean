import OMAReductions.R_oeis_a259899_R1

-- Weak unimodality of the maximum-height distribution on Dyck paths.
-- The spectral expansion gives strict ascent for small heights.
-- Reflection gives the signs at large heights and in the transition interval.
-- The remaining finite interval is certified by integer binomial sums.
--
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bba70fd894188eeea2902ceb753231c0edb41091/proofs/oeis-a259899.R1.H1.lean (via LTS Wiki)
-- The DyckSpectrum namespace, including the common path recursion and
-- height layer formula, is reproduced from the linked proof.

open Real Finset
namespace DyckSpectrum
noncomputable section

def angle (h j : ℕ) : ℝ := Real.pi*((j:ℝ)+1)/((h:ℝ)+2)
def cosineSum (h k : ℕ) : ℝ := ∑ j ∈ range (h+1), Real.cos ((k:ℝ)*angle h j)

lemma telescope (a : ℝ) (d : ℕ) :
    2 * Real.sin (a/2) * (∑ j ∈ range d, Real.cos (((j:ℝ)+1)*a)) =
      Real.sin (((d:ℝ)+1/2)*a)-Real.sin (a/2) := by
  induction d with
  | zero => simp; ring_nf
  | succ d ih =>
    rw [sum_range_succ,mul_add,ih,Nat.cast_succ]
    have h₁ : ((d:ℝ)+1+1/2)*a = ((d:ℝ)+1)*a+a/2 := by ring
    have h₂ : ((d:ℝ)+1/2)*a = ((d:ℝ)+1)*a-a/2 := by ring
    rw [h₁,h₂,Real.sin_add,Real.sin_sub]
    ring

lemma cosineSum_value {h k : ℕ} (hk : 0 < k) (hkl : k < 2*(h+2)) :
    2*cosineSum h k = -1-Real.cos ((k:ℝ)*Real.pi) := by
  let a := (k:ℝ)*Real.pi/((h:ℝ)+2)
  have hal : 0 < a/2 := by dsimp [a]; positivity
  have hau : a/2 < Real.pi := by
    dsimp [a]
    rw [div_lt_iff₀ (by norm_num : (0:ℝ)<2),div_lt_iff₀ (by positivity)]
    have hk' : (k:ℝ) < 2*((h:ℝ)+2) := by exact_mod_cast hkl
    nlinarith only [mul_lt_mul_of_pos_right hk' Real.pi_pos]
  have hs := Real.sin_pos_of_pos_of_lt_pi hal hau
  have hc : cosineSum h k = ∑ j ∈ range (h+1), Real.cos (((j:ℝ)+1)*a) := by
    unfold cosineSum
    apply sum_congr rfl
    intro j _
    congr 1
    dsimp [a,angle]; ring
  rw [hc]
  have eq := telescope a (h+1)
  have hr : (((h+1:ℕ):ℝ)+1/2)*a = (k:ℝ)*Real.pi-a/2 := by
    dsimp [a]; push_cast; field_simp; ring
  rw [hr,Real.sin_sub,Real.sin_nat_mul_pi] at eq
  apply mul_right_cancel₀ hs.ne'
  linarith only [eq]

lemma cosineSum_skip {h k : ℕ} (hk : 0 < k) (hkl : k+2 < 2*(h+2)) :
    cosineSum h k = cosineSum h (k+2) := by
  have a := cosineSum_value hk (by omega : k < 2*(h+2))
  have b := cosineSum_value (by omega : 0 < k+2) hkl
  rw [show ((k+2:ℕ):ℝ)*π = (k:ℝ)*π+2*π by push_cast; ring,Real.cos_add_two_pi] at b
  linarith

def kernel (h t x : ℕ) : ℝ :=
  2 / ((h:ℝ)+2) * ∑ j ∈ range (h+1),
    let a := angle h j
    Real.sin a * Real.sin ((x:ℝ)*a) * (2*Real.cos a)^t

lemma initial (h k : ℕ) (hk : k ≤ h) :
    kernel h 0 (k+1) = if k=0 then 1 else 0 := by
  have prod (j : ℕ) :
      2 * (Real.sin (angle h j) * Real.sin (((k:ℝ)+1)*angle h j)) =
        Real.cos ((k:ℝ)*angle h j)-Real.cos (((k:ℝ)+2)*angle h j) := by
    let a := angle h j
    change 2*(sin a*sin (((k:ℝ)+1)*a)) = cos ((k:ℝ)*a)-cos (((k:ℝ)+2)*a)
    rw [show (k:ℝ)*a = ((k:ℝ)+1)*a-a by ring, show ((k:ℝ)+2)*a = ((k:ℝ)+1)*a+a by ring, cos_sub,cos_add]
    ring
  have sums : ((h:ℝ)+2)*kernel h 0 (k+1) = cosineSum h k-cosineSum h (k+2) := by
    unfold kernel cosineSum
    simp only [pow_zero,mul_one,Nat.cast_succ]
    rw [← mul_assoc, show ((h:ℝ)+2)*(2/((h:ℝ)+2)) = 2 by field_simp, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact sum_congr rfl fun j _ => by convert prod j using 1; ring_nf
  split_ifs with h0
  · subst k
    have z : cosineSum h 0 = (h:ℝ)+1 := by simp [cosineSum]
    have b := cosineSum_value (h:=h) (by decide : 0 < 2) (by omega)
    simp at b
    rw [z] at sums
    apply mul_left_cancel₀ (by positivity : (h:ℝ)+2 ≠ 0)
    nlinarith
  · rw [cosineSum_skip (by omega : 0<k) (by omega),sub_self] at sums
    exact (mul_eq_zero.mp sums).resolve_left (by positivity)

lemma left_boundary (h t : ℕ) : kernel h t 0 = 0 := by simp [kernel]

lemma right_boundary (h t : ℕ) : kernel h t (h+2) = 0 := by
  unfold kernel
  suffices hh : ∀ j, Real.sin (((h+2:ℕ):ℝ)*angle h j) = 0 by simp only [hh,mul_zero,zero_mul,Finset.sum_const_zero]
  intro j
  rw [show ((h+2:ℕ):ℝ)*angle h j = ((j+1:ℕ):ℝ)*Real.pi by
    unfold angle; push_cast; field_simp,Real.sin_nat_mul_pi]

lemma propagate (h t k : ℕ) : kernel h (t+1) (k+1) = kernel h t k + kernel h t (k+2) := by
  unfold kernel
  rw [← mul_add,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro j _
  let a := angle h j
  have ht : sin ((k:ℝ)*a)+sin (((k:ℝ)+2)*a) = 2*cos a*sin (((k:ℝ)+1)*a) := by
    rw [show (k:ℝ)*a = ((k:ℝ)+1)*a-a by ring,show ((k:ℝ)+2)*a = ((k:ℝ)+1)*a+a by ring,sin_add,sin_sub]
    ring
  change sin a*sin (((k+1:ℕ):ℝ)*a)*(2*cos a)^(t+1) = _
  push_cast
  change _ = sin a*sin ((k:ℝ)*a)*(2*cos a)^t + sin a*sin (((k:ℝ)+2)*a)*(2*cos a)^t
  rw [pow_succ]
  linear_combination -(sin a * (2*cos a)^t)*ht

def paths (h : ℕ) : ℕ → ℕ → ℕ
  | 0, x => if x=1 then 1 else 0
  | t+1, x => if x=0 ∨ h+2 ≤ x then 0 else paths h t (x-1)+paths h t (x+1)

lemma paths_left (h t : ℕ) : paths h t 0 = 0 := by cases t <;> simp [paths]
lemma paths_right (h t : ℕ) : paths h t (h+2) = 0 := by
  cases t <;> simp [paths,show h+2 ≠ 1 by omega]

lemma kernel_eq (h t x : ℕ) (hx : x ≤ h+2) : kernel h t x = (paths h t x : ℝ) := by
  induction t generalizing x with
  | zero =>
    rcases x with _|k
    · simp [left_boundary,paths_left]
    · by_cases hb : k=h+1
      · subst k; simp [right_boundary,paths_right]
      · rw [initial h k (by omega)]; simp [paths]
  | succ t ih =>
    rcases x with _|k
    · simp [left_boundary,paths_left]
    · by_cases hb : k=h+1
      · subst k; simp [right_boundary,paths_right]
      · rw [propagate,ih k (by omega),ih (k+2) (by omega)]
        simp [paths,show ¬h+2 ≤ k+1 by omega]

theorem returns (h n : ℕ) : (paths h (2*n) 1 : ℝ) =
    2 / ((h:ℝ)+2) * ∑ j ∈ range (h+1),
      let a := Real.pi*((j:ℝ)+1)/((h:ℝ)+2)
      (Real.sin a)^2 * (2*Real.cos a)^(2*n) := by
  rw [← kernel_eq h (2*n) 1 (by omega)]
  simp [kernel,angle,pow_two]

end
end DyckSpectrum
open Finset
namespace DyckSpectrum
noncomputable section

def edges {t h : ℕ} (p : Fin (t+1) → Fin (h+1)) : Prop :=
  ∀ i : Fin t, (p i.castSucc).val+1 = (p i.succ).val ∨ (p i.succ).val+1 = (p i.castSucc).val
def ends (h t x : ℕ) : Finset (Fin (t+1) → Fin (h+1)) := by
  classical
  exact univ.filter fun p => (p 0).val=0 ∧ edges p ∧ (p (Fin.last t)).val+1=x

lemma ends_mem {h t x : ℕ} (p : Fin (t+1) → Fin (h+1)) :
    p ∈ ends h t x ↔ (p 0).val=0 ∧ edges p ∧ (p (Fin.last t)).val+1=x := by
  classical
  simp [ends]

lemma edges_snoc {h t : ℕ} (p : Fin (t+1) → Fin (h+1)) (v : Fin (h+1)) :
    edges (Fin.snoc p v) ↔ edges p ∧
      ((p (Fin.last t)).val+1=v.val ∨ v.val+1=(p (Fin.last t)).val) := by
  unfold edges
  rw [Fin.forall_fin_succ']
  simp only [Fin.succ_castSucc,Fin.snoc_castSucc,Fin.snoc_last,Fin.succ_last]

lemma ends_succ {h t k : ℕ} (hk : k ≤ h) :
    (ends h (t+1) (k+1)).card = (ends h t k).card + (ends h t (k+2)).card := by
  classical
  let v : Fin (h+1) := ⟨k,by omega⟩
  let append : (Fin (t+1) → Fin (h+1)) ↪ (Fin (t+2) → Fin (h+1)) :=
    ⟨fun p => Fin.snoc p v,Fin.snoc_left_injective (α:=fun _ => Fin (h+1)) v⟩
  have he : ends h (t+1) (k+1) = ((ends h t k) ∪ (ends h t (k+2))).map append := by
    ext z
    constructor
    · intro hz
      obtain ⟨ha,hb,hc⟩ := (ends_mem z).1 hz
      have hv : z (Fin.last (t+1)) = v := Fin.ext (by dsimp [v]; omega)
      have restore : Fin.snoc (Fin.init z) v = z := by rw [← hv,Fin.snoc_init_self]
      have h := (edges_snoc (Fin.init z) v).1 (by rw [restore]; exact hb)
      apply mem_map.mpr
      refine ⟨Fin.init z,?_,restore⟩
      have hh : (Fin.init z 0).val = 0 := ha
      rcases h.2 with hl|hr
      · exact mem_union_left _ ((ends_mem _).2 ⟨hh,h.1,hl⟩)
      · apply mem_union_right; apply (ends_mem _).2
        exact ⟨hh,h.1,by change k+1 = _ at hr; omega⟩
    · rintro hz
      obtain ⟨p,hp,rfl⟩ := mem_map.mp hz
      change Fin.snoc p v ∈ ends _ _ _
      apply (ends_mem _).2
      simp only [Fin.snoc_apply_zero,Fin.snoc_last,edges_snoc]
      rcases mem_union.mp hp with hp|hp <;> obtain ⟨ha,hb,hc⟩ := (ends_mem _).1 hp
      · exact ⟨ha,⟨hb,Or.inl hc⟩,rfl⟩
      · exact ⟨ha,⟨hb,Or.inr (by change k+1 = _; omega)⟩,rfl⟩
  rw [he,card_map,card_union_of_disjoint]
  apply Finset.disjoint_left.mpr
  intro p ha hb
  have h1 := ((ends_mem _).mp ha).2.2
  have h2 := ((ends_mem _).mp hb).2.2
  omega

lemma ends_bound {h t x : ℕ} (p : Fin (t+1) → Fin (h+1)) (hp : p ∈ ends h t x) :
    1 ≤ x ∧ x ≤ h+1 := by
  have he := ((ends_mem _).1 hp).2.2
  have := (p (Fin.last t)).isLt
  omega

lemma word_count (h t x : ℕ) : (ends h t x).card = paths h t x := by
  classical
  by_cases hb : x=0 ∨ h+2 ≤ x
  · have emp : ends h t x = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      have := ends_bound p hp
      omega
    rw [emp,card_empty]
    cases t <;> simp [paths,hb,show x ≠ 1 by omega]
  · obtain ⟨k,rfl⟩ : ∃ k, x=k+1 := ⟨x-1,by omega⟩
    induction t generalizing k with
    | zero =>
      by_cases hk : k=0
      · subst k
        have eqs : ends h 0 1 = {fun _ => 0} := by
          ext p
          simp only [ends_mem,mem_singleton]
          constructor
          · rintro ⟨ha,_,_⟩
            funext i
            have hh : i=0 := Fin.ext (by have := i.isLt; change i.val = 0; omega)
            subst i; exact Fin.ext ha
          · rintro rfl
            exact ⟨rfl,fun i => Fin.elim0 i,rfl⟩
        simp [eqs,paths]
      · have he : ends h 0 (k+1) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro p hp
          obtain ⟨ha,_,hc⟩ := (ends_mem p).mp hp
          rw [show Fin.last 0 = 0 by rfl,ha] at hc
          omega
        simp [he,paths,hk]
    | succ t ih =>
      rw [ends_succ (by omega : k ≤ h),paths,if_neg hb]
      simp only [Nat.add_sub_cancel]
      have one (y : ℕ) : (ends h t y).card = paths h t y := by
        by_cases hy : y=0 ∨ h+2 ≤ y
        · have emp : ends h t y = ∅ := by
            apply eq_empty_iff_forall_notMem.mpr
            intro p hp
            have := ends_bound p hp
            omega
          cases t <;> simp [emp,paths,hy,show y ≠ 1 by omega]
        · obtain ⟨v,rfl⟩ : ∃ v, y=v+1 := ⟨y-1,by omega⟩
          exact ih v hy
      rw [one k,one (k+2)]

lemma travel {h t : ℕ} (p : Fin (t+1) → Fin (h+1)) (he : edges p) :
    ∀ i j : Fin (t+1), i ≤ j →
      (p j).val ≤ (p i).val+(j.val-i.val) ∧ (p i).val ≤ (p j).val+(j.val-i.val) := by
  intro i
  have aux (m : ℕ) (hm : i.val ≤ m) : ∀ ht : m < t+1,
      (p ⟨m,ht⟩).val ≤ (p i).val+(m-i.val) ∧ (p i).val ≤ (p ⟨m,ht⟩).val+(m-i.val) := by
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      intro ht
      let j : Fin t := ⟨m,by omega⟩
      have hp := he j
      have hh := ih (by omega)
      change (p ⟨m,_⟩).val+1 = (p ⟨m+1,_⟩).val ∨ (p ⟨m+1,_⟩).val+1=(p ⟨m,_⟩).val at hp
      omega
  exact fun j hij => aux j.val hij j.isLt

lemma midpoint_bound {h n : ℕ} (p : Fin (2*n+1) → Fin (h+1)) (hp : p ∈ ends h (2*n) 1) :
    ∀ i, (p i).val ≤ n := by
  intro i
  obtain ⟨ha,he,hb⟩ := (ends_mem p).mp hp
  have l := (travel p he 0 i (Fin.zero_le _)).1
  have r := (travel p he i (Fin.last _) (Fin.le_last _)).2
  simp only [Fin.val_zero,Fin.val_last,ha,Nat.zero_add,Nat.sub_zero] at l r
  omega


def capped (n h : ℕ) : Finset (Fin (2*n+1) → Fin (n+1)) := by
  classical
  exact (ends n (2*n) 1).filter (fun p => ∀ i, (p i).val ≤ h)

def resize {t u : ℕ} (h : ℕ) (p : Fin (t+1) → Fin (u+1)) (i : Fin (t+1)) : Fin (h+1) :=
  ⟨min (p i).val h,by have := min_le_right (p i).val h; omega⟩

lemma resize_val {t u h : ℕ} (p : Fin (t+1) → Fin (u+1)) (hp : ∀ i, (p i).val ≤ h) (i) :
    (resize h p i).val = (p i).val := min_eq_left (hp i)

lemma move_end {u h t x : ℕ} {p : Fin (t+1) → Fin (u+1)}
    (hp : p ∈ ends u t x) (hb : ∀ i, (p i).val ≤ h) : resize h p ∈ ends h t x := by
  rw [ends_mem] at hp ⊢
  simpa only [edges,resize_val p hb] using hp

lemma capped_card (n h : ℕ) : (capped n h).card = (ends h (2*n) 1).card := by
  classical
  unfold capped
  apply card_nbij' (resize h) (resize n)
  · intro p hp
    obtain ⟨he,hb⟩ := mem_filter.mp hp
    exact move_end he hb
  · intro p hp
    have hb := midpoint_bound p hp
    exact mem_filter.mpr ⟨move_end hp hb,fun i => by rw [resize_val p hb i]; have := (p i).isLt; omega⟩
  · intro p hp
    have hb := (mem_filter.mp hp).2
    funext i
    apply Fin.ext
    have hh := (p i).isLt
    simp [resize,min_eq_left (hb i),min_eq_left (by omega : (p i).val ≤ n)]
  · intro p hp
    have hb := midpoint_bound p hp
    funext i
    apply Fin.ext
    have hh := (p i).isLt
    simp [resize,min_eq_left (hb i),min_eq_left (by omega : (p i).val ≤ h)]

open OMA.S_oeis_a259899

lemma layer (n k : ℕ) :
    dyckHeightCount n (k+1)+(capped n k).card = (capped n (k+1)).card := by
  classical
  let hit (p : Fin (2*n+1) → Fin (n+1)) := ∃ i, (p i).val=k+1
  have pos : ((capped n (k+1)).filter hit).card = dyckHeightCount n (k+1) := by
    unfold dyckHeightCount
    congr 1
    ext p
    simp only [capped,mem_filter,ends_mem,mem_univ,true_and,edges,hit]
    constructor
    · rintro ⟨⟨⟨ha,hb,hc⟩,hd⟩,he⟩
      exact ⟨ha,by omega,hb,hd,he⟩
    · rintro ⟨ha,hb,hc,hd,he⟩
      exact ⟨⟨⟨ha,hc,by omega⟩,hd⟩,he⟩
  have neg : (capped n (k+1)).filter (fun p => ¬hit p) = capped n k := by
    ext p
    simp only [capped,mem_filter,hit,not_exists]
    constructor
    · rintro ⟨⟨he,ha⟩,hb⟩
      exact ⟨he,fun i => by have := ha i; have := hb i; omega⟩
    · rintro ⟨he,hb⟩
      exact ⟨⟨he,fun i => (hb i).trans (by omega)⟩,fun i => by have := hb i; omega⟩
  simpa only [pos,neg] using (capped n (k+1)).card_filter_add_card_filter_not hit

theorem height_spectral (n k : ℕ) :
    (dyckHeightCount n (k+1) : ℝ) = kernel (k+1) (2*n) 1 - kernel k (2*n) 1 := by
  have h := layer n k
  rw [capped_card,capped_card,word_count,word_count] at h
  rw [kernel_eq (k+1) (2*n) 1 (by omega),kernel_eq k (2*n) 1 (by omega)]
  exact (eq_sub_iff_add_eq).2 (by exact_mod_cast h)

end
end DyckSpectrum


open OMA.S_oeis_a259899
-- Low heights. Pair complementary frequencies before proving strict convexity.
namespace DyckLow
noncomputable section
def a (c x : ℝ) := c/x
def U (c x : ℝ) := a c x * cos (a c x) / sin (a c x)
def V (n : ℕ) (c x : ℝ) := (n:ℝ) * a c x * sin (a c x) / cos (a c x)
def Y (n : ℕ) (c x : ℝ) := 2 * V n c x - 2 * U c x - 1
def F (n : ℕ) (c x : ℝ) := 2/x * sin (a c x)^2 * (2*cos (a c x))^(2*n)

lemma da (c x : ℝ) (hx : 0 < x) : HasDerivAt (a c) (-a c x/x) x := by
  refine ((hasDerivAt_const x c).fun_div (hasDerivAt_id' x) hx.ne').congr_deriv ?_
  dsimp [a]
  field_simp
  ring

lemma dU (c x : ℝ) (hx : 0 < x) (hs : sin (a c x) ≠ 0) :
    HasDerivAt (U c) (((a c x)^2 + (U c x)^2 - U c x)/x) x := by
  have e := da c x hx
  refine ((e.fun_mul e.cos).fun_div e.sin hs).congr_deriv ?_
  dsimp [U]
  field_simp
  ring

lemma dV (n : ℕ) (c x : ℝ) (hn : 0 < (n:ℝ)) (hx : 0 < x) (hc : cos (a c x) ≠ 0) :
    HasDerivAt (V n c) ((-V n c x - (n:ℝ)*(a c x)^2 - (V n c x)^2/n)/x) x := by
  have e := da c x hx
  refine (((e.const_mul (n:ℝ)).fun_mul e.sin).fun_div e.cos hc).congr_deriv ?_
  dsimp [V]
  field_simp
  ring

def Z (n : ℕ) (c x : ℝ) :=
  2*(U c x - V n c x - (U c x)^2 - (a c x)^2 - (n:ℝ)*(a c x)^2 - (V n c x)^2/n)

lemma dY (n : ℕ) (c x : ℝ) (hn : 0 < (n:ℝ)) (hx : 0 < x)
    (hs : sin (a c x) ≠ 0) (hc : cos (a c x) ≠ 0) :
    HasDerivAt (Y n c) (Z n c x / x) x := by
  refine ((((dV n c x hn hx hc).const_mul 2).fun_sub
    ((dU c x hx hs).const_mul 2)).fun_sub (hasDerivAt_const x 1)).congr_deriv ?_
  unfold Z
  ring

lemma dF (n : ℕ) (c x : ℝ) (hn : 0 < n) (hx : 0 < x)
    (hs : sin (a c x) ≠ 0) (hc : cos (a c x) ≠ 0) :
    HasDerivAt (F n c) (F n c x * Y n c x / x) x := by
  have e := da c x hx
  have ds : HasDerivAt (fun t => sin (a c t)^2)
      (sin (a c x)^2 * (-2*U c x) / x) x := by
    refine (e.sin.fun_pow 2).congr_deriv ?_
    norm_num [U]
    field_simp
  have dc : HasDerivAt (fun t => (2*cos (a c t))^(2*n))
      ((2*cos (a c x))^(2*n) * (2*V n c x) / x) x := by
    refine ((e.cos.const_mul 2).fun_pow (2*n)).congr_deriv ?_
    dsimp [V]
    push_cast
    rw [show (2*cos (a c x))^(2*n) = (2*cos (a c x))^(2*n-1)*(2*cos (a c x)) by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
    field_simp
  refine (((da 2 x hx).fun_mul ds).fun_mul dc).congr_deriv ?_
  unfold F Y
  dsimp only [a]
  ring

lemma algebra (m u v z : ℝ) (hm : 32 ≤ m) (hu : u ≤ 1)
    (hv : 19/5 ≤ v) (hz : m*z^2 ≤ v) :
    0 < (2*v-2*u-1)^2 - (2*v-2*u-1) + 2*(u-v-u^2-z^2-m*z^2-v^2/m) := by
  have hp : 0 < m := by linarith
  have h1 : 0 ≤ (1-u)*(4*v-u-5) := mul_nonneg (by linarith) (by linarith)
  have h2 : z^2 ≤ v/m := (le_div_iff₀ hp).2 (by linarith)
  have h3 : (v+v^2)/m ≤ (v+v^2)/32 := by
    apply div_le_div_of_nonneg_left (by nlinarith) (by norm_num) (by linarith)
  have h4 : 0 < 12 - 18*v + 4*v^2 - 2*(v+v^2)/32 := by
    nlinarith [sq_nonneg (v-19/5)]
  rw [add_div] at h3
  linarith

lemma bounds (c x : ℝ) (hc : π ≤ c) (hx : 2*c < π*x) :
    0 < x ∧ 0 < a c x ∧ a c x < π/2 ∧ 0 < sin (a c x) ∧ 0 < cos (a c x) := by
  have hc' : 0 < c := lt_of_lt_of_le pi_pos hc
  have hx' : 0 < x := pos_of_mul_pos_right (by linarith : 0 < π*x) pi_pos.le
  have ha : 0 < a c x := div_pos hc' hx'
  have hb : a c x < π/2 := (div_lt_iff₀ hx').2 (by linarith)
  exact ⟨hx',ha,hb,Real.sin_pos_of_pos_of_lt_pi ha (by linarith),
    Real.cos_pos_of_mem_Ioo ⟨by linarith, hb⟩⟩

lemma curvature (n : ℕ) (c x : ℝ) (hn : 32 ≤ n) (hc : π ≤ c) (hx : 2*c < π*x)
    (hb : 25*x^2 ≤ 64*n) : 0 < Y n c x ^ 2 - Y n c x + Z n c x := by
  have hm : (32:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨hp,ha,hd,hs,hh⟩ := bounds c x hc hx
  have ht := Real.le_tan ha.le hd
  rw [Real.tan_eq_sin_div_cos,le_div_iff₀ hh] at ht
  have hu : U c x ≤ 1 := (div_le_iff₀ hs).2 (by linarith)
  have hz : (n:ℝ) * (a c x)^2 ≤ V n c x := by
    apply (le_div_iff₀ hh).2
    nlinarith only [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (n:ℝ)*a c x)]
  have hv : 19/5 ≤ V n c x := by
    apply le_trans _ hz
    unfold a
    rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
    have hg : 49/5 ≤ c^2 := by nlinarith [Real.pi_gt_d2]
    nlinarith [mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg n)]
  exact algebra n (U c x) (V n c x) (a c x) hm hu hv hz

lemma deriv_two (n : ℕ) (c x : ℝ) (hn : 32 ≤ n) (hc : π ≤ c) (hx : 2*c < π*x)
    (hb : 25*x^2 ≤ 64*n) : 0 < deriv^[2] (F n c) x := by
  obtain ⟨hp,_,_,hs,hh⟩ := bounds c x hc hx
  have hn' : 0 < n := by omega
  have hf := dF n c x hn' hp hs.ne' hh.ne'
  have hy := dY n c x (by positivity) hp hs.ne' hh.ne'
  have eq : HasDerivAt (deriv (F n c))
      (F n c x * (Y n c x ^ 2 - Y n c x + Z n c x) / x^2) x := by
    apply HasDerivAt.congr_of_eventuallyEq (f := fun t => F n c t * Y n c t / t)
    · refine ((hf.fun_mul hy).fun_div (hasDerivAt_id' x) hp.ne').congr_deriv ?_
      field_simp
      ring
    · filter_upwards [Ioi_mem_nhds (show 2*c/π < x from
          (div_lt_iff₀ pi_pos).2 (by linarith))] with t ht
      have h : 2*c < π*t := by
        have := (div_lt_iff₀ pi_pos).1 ht
        linarith
      obtain ⟨htp,_,_,hts,hth⟩ := bounds c t hc h
      exact (dF n c t hn' htp hts.ne' hth.ne').deriv
  have hpos : 0 < F n c x := by unfold F; positivity
  have hz := curvature n c x hn hc hx hb
  change 0 < deriv (deriv (F n c)) x
  rw [eq.deriv]
  positivity

lemma term_convex (n : ℕ) (c x : ℝ) (hn : 32 ≤ n) (hc : π ≤ c)
    (hx : 2*c ≤ π*(x-1)) (hb : 25*(x+1)^2 ≤ 64*n) :
    2 * F n c x < F n c (x-1) + F n c (x+1) := by
  have hpos : 0 < x-1 := pos_of_mul_pos_right (by linarith [pi_pos] : 0 < π*(x-1)) pi_pos.le
  have H : StrictConvexOn ℝ (Set.Icc (x-1) (x+1)) (F n c) := by
    apply strictConvexOn_of_deriv2_pos (convex_Icc _ _)
    · intro t ht
      have ht' : 0 < t := hpos.trans_le ht.1
      have hne : t ≠ 0 := ht'.ne'
      unfold F a
      exact (by fun_prop : ContinuousAt
        (fun z : ℝ => 2/z * sin (c/z)^2 * (2*cos (c/z))^(2*n)) t).continuousWithinAt
    · rw [interior_Icc]
      intro t ht
      have h1 := ht.1
      have h2 := ht.2
      apply deriv_two n c t hn hc
      · linarith [mul_lt_mul_of_pos_left h1 pi_pos]
      · nlinarith
  have h := H.2 (show x-1 ∈ Set.Icc (x-1) (x+1) from ⟨le_rfl,by linarith⟩)
    (show x+1 ∈ Set.Icc (x-1) (x+1) from ⟨by linarith,le_rfl⟩)
    (by linarith) (by norm_num : (0:ℝ)<1/2) (by norm_num : (0:ℝ)<1/2) (by norm_num)
  simp only [smul_eq_mul,show (1:ℝ)/2*(x-1)+1/2*(x+1) = x by ring] at h
  linarith

def freq (j : ℕ) := π*((j:ℝ)+1)
def term (n h j : ℕ) := F n (freq j) ((h:ℝ)+2)
def active (n h j : ℕ) := if 2*(j+1)<h+2 then term n h j else 0

lemma term_zero (n h j : ℕ) (hn : 0 < n) (hj : 2*(j+1)=h+2) : term n h j = 0 := by
  have e : a (freq j) ((h:ℝ)+2) = π/2 := by
    have h' : 2*((j:ℝ)+1)=(h:ℝ)+2 := by exact_mod_cast hj
    unfold a freq
    rw [← h']
    field_simp
  unfold term F
  rw [e, Real.cos_pi_div_two, mul_zero, zero_pow (by omega : 2*n ≠ 0), mul_zero]

lemma symmetry (n h j : ℕ) (hj : j ≤ h) : term n h (h-j) = term n h j := by
  have e : a (freq (h-j)) ((h:ℝ)+2) = π - a (freq j) ((h:ℝ)+2) := by
    unfold a freq
    rw [Nat.cast_sub hj]
    field_simp
    ring
  unfold term F
  rw [e,sin_pi_sub,cos_pi_sub,mul_neg,Even.neg_pow (even_two_mul n)]

lemma pair (n h j : ℕ) (hn : 0 < n) (hj : j ≤ h) :
    term n h j = active n h j + active n h (h-j) := by
  unfold active
  rw [symmetry n h j hj]
  rcases lt_trichotomy (2*(j+1)) (h+2) with l|e|g
  · rw [if_pos l,if_neg (by omega),add_zero]
  · rw [if_neg (by omega),if_neg (by omega),term_zero n h j hn e,add_zero]
  · rw [if_neg (by omega),if_pos (by omega),zero_add]

lemma pos_active (n h j : ℕ) : 0 ≤ active n h j := by
  unfold active term F
  split
  · exact mul_nonneg (by positivity) ((even_two_mul n).pow_nonneg _)
  · rfl

lemma agree (n h j : ℕ) (hn : 0 < n) (hj : 2*(j+1) ≤ h+2) :
    active n h j = term n h j := by
  rcases hj.eq_or_lt with e|l
  · simp [active, term_zero n h j hn e]
  · simp [active, l]

lemma active_strict (n k j : ℕ) (hn : 32 ≤ n) (hb : 25*(k+4)^2 ≤ 64*n)
    (hj : 2*(j+1)<k+3) :
    2*active n (k+1) j < active n k j + active n (k+2) j := by
  have hn' : 0 < n := by omega
  rw [agree _ _ _ hn' (by omega),agree _ _ _ hn' (by omega),agree _ _ _ hn' (by omega)]
  have hc : π ≤ freq j := by
    unfold freq
    nlinarith [mul_nonneg pi_pos.le (Nat.cast_nonneg (α:=ℝ) j)]
  have hx : 2*freq j ≤ π*((k:ℝ)+3-1) := by
    have hj' : 2*((j:ℝ)+1) ≤ (k:ℝ)+2 := by exact_mod_cast (show 2*(j+1) ≤ k+2 by omega)
    unfold freq
    linarith [mul_le_mul_of_nonneg_left hj' pi_pos.le]
  have hb' : 25*((k:ℝ)+3+1)^2 ≤ 64*n := by
    rw [show (k:ℝ)+3+1=k+4 by ring]
    exact_mod_cast hb
  have e := term_convex n (freq j) ((k:ℝ)+3) hn hc hx hb'
  unfold term
  push_cast
  rw [show (k:ℝ)+1+2 = k+3 by ring,show (k:ℝ)+2+2 = k+3+1 by ring]
  rw [show (k:ℝ)+3-1 = k+2 by ring] at e
  exact e

lemma active_weak (n k j : ℕ) (hn : 32 ≤ n) (hb : 25*(k+4)^2 ≤ 64*n) :
    2*active n (k+1) j ≤ active n k j + active n (k+2) j := by
  by_cases hj : 2*(j+1)<k+3
  · exact (active_strict _ _ _ hn hb hj).le
  have hz : active n (k+1) j = 0 := if_neg hj
  rw [hz,mul_zero]
  exact add_nonneg (pos_active _ _ _) (pos_active _ _ _)

lemma spectral (n h : ℕ) (hn : 0 < n) :
    DyckSpectrum.kernel h (2*n) 1 = 2 * ∑ j ∈ range (h+1), active n h j := by
  have hsum : DyckSpectrum.kernel h (2*n) 1 = ∑ j ∈ range (h+1), term n h j := by
    unfold DyckSpectrum.kernel
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    simp only [term,F,a,freq,DyckSpectrum.angle,Nat.cast_one,one_mul]
    ring
  rw [hsum]
  calc
    _ = ∑ j ∈ range (h+1), (active n h j + active n h (h+1-1-j)) := by
      apply sum_congr rfl
      intro j hj
      have := mem_range.mp hj
      exact pair n h j hn (by omega)
    _ = _ := by rw [sum_add_distrib,sum_range_reflect,two_mul]

lemma spectral_ext (n h r : ℕ) (hn : 0 < n) (hr : h+1 ≤ r) :
    DyckSpectrum.kernel h (2*n) 1 = 2 * ∑ j ∈ range r, active n h j := by
  rw [spectral n h hn]
  congr 1
  apply sum_subset (range_mono hr)
  intro j _ hj
  have h' : h+1 ≤ j := by simpa using hj
  exact if_neg (by omega : ¬ 2*(j+1)<h+2)

lemma ascend (n k : ℕ) (hn : 32 ≤ n) (hb : 25*(k+4)^2 ≤ 64*n) :
    dyckHeightCount n (k+1) < dyckHeightCount n (k+2) := by
  have hn' : 0 < n := by omega
  have hlt : (∑ j ∈ range (k+3), 2*active n (k+1) j) <
      ∑ j ∈ range (k+3), (active n k j + active n (k+2) j) := by
    apply sum_lt_sum
    · exact fun j _ => active_weak n k j hn hb
    · exact ⟨0,mem_range.mpr (by omega),active_strict n k 0 hn hb (by omega)⟩
  rw [← mul_sum,sum_add_distrib] at hlt
  have hreal : (dyckHeightCount n (k+1) : ℝ) < dyckHeightCount n (k+2) := by
    rw [DyckSpectrum.height_spectral n k,DyckSpectrum.height_spectral n (k+1),
        spectral_ext n k (k+3) hn' (by omega),spectral_ext n (k+1) (k+3) hn' (by omega),
        spectral_ext n (k+2) (k+3) hn' le_rfl]
    linarith
  exact_mod_cast hreal

end
end DyckLow

namespace DyckImages
noncomputable section
open DyckSpectrum (paths paths_left paths_right capped_card word_count layer)

-- The following lemmas establish the reflection formula.

def C (t : ℕ) (k : ℤ) : ℤ := if k < 0 then 0 else Nat.choose t k.toNat

lemma C_add (t : ℕ) (k : ℤ) : C (t+1) (k+1) = C t k + C t (k+1) := by
  by_cases hk : k < 0
  · by_cases hf : k+1 < 0
    · simp [C,hf,hk]
    · have : k = -1 := by omega
      subst k
      norm_num [C]
  · have he : (k+1).toNat = k.toNat+1 := by omega
    simp [C,hk,show ¬ k+1 < 0 by omega,he,Nat.choose_succ_succ]

def U (t : ℕ) (x : ℤ) : ℤ :=
  if ((t:ℤ)+x)%2 = 0 then C t (((t:ℤ)+x)/2) else 0

lemma U_zero (x : ℤ) : U 0 x = if x = 0 then 1 else 0 := by
  by_cases hx : x = 0
  · simp [U,C,hx]
  unfold U C
  split_ifs <;> try omega
  rw [Nat.choose_eq_zero_of_lt (by omega)]
  rfl

lemma U_step (t : ℕ) (x : ℤ) : U (t+1) x = U t (x-1) + U t (x+1) := by
  have he : ((t:ℤ)+1+x)/2 = ((t:ℤ)+(x-1))/2 + 1 := by omega
  have ha : (t:ℤ)+(x+1) = (t:ℤ)+1+x := by omega
  simp only [U,Nat.cast_add,Nat.cast_one,ha,he]
  split_ifs <;> first | omega | exact C_add t _

lemma U_neg (t : ℕ) (x : ℤ) : U t (-x) = U t x := by
  induction t generalizing x with
  | zero => simp [U_zero]
  | succ t ih =>
    rw [U_step,U_step t x, show -x-1 = -(x+1) by omega,show -x+1 = -(x-1) by omega,
      ih, ih, add_comm]

lemma U_support (t : ℕ) (x : ℤ) (hx : (t:ℤ) < x) : U t x = 0 := by
  unfold U C
  split_ifs <;> try rfl
  rw [Nat.choose_eq_zero_of_lt (by omega)]
  rfl

def D (t : ℕ) (x : ℤ) : ℤ := U t (x-1) - U t (x+1)

lemma D_left (t : ℕ) : D t 0 = 0 := by simp [D,U_neg]

lemma D_support (t : ℕ) (x : ℤ) (hx : (t:ℤ) + 1 < x) : D t x = 0 := by
  rw [D, U_support _ _ (by omega), U_support _ _ (by omega), sub_self]

lemma D_step (t : ℕ) (x : ℤ) : D (t+1) x = D t (x-1) + D t (x+1) := by
  simp only [D,U_step]
  ring_nf

def L (n h t : ℕ) (x : ℤ) : ℤ :=
  D t x + ∑ j ∈ Icc 1 (n+2),
    (D t (2*(j:ℤ)*(h+2)+x) - D t (2*(j:ℤ)*(h+2)-x))

lemma L_left (n h t : ℕ) : L n h t 0 = 0 := by simp [L,D_left]

lemma L_right (n h t : ℕ) (ht : t ≤ 2*n) : L n h t ((h:ℤ)+2) = 0 := by
  let f (j : ℕ) := D t ((2*(j:ℤ)-1)*(h+2))
  have htelescope : ∑ j ∈ Icc 1 (n+2), (f (j+1) - f j) = f (n+3) - f 1 :=
    Finset.sum_Icc_sub (by omega) f
  have hz : f (n+3) = 0 := by
    apply D_support
    push_cast
    nlinarith
  have h1 : f 1 = D t ((h:ℤ)+2) := by norm_num [f]
  unfold L
  have hf (j : ℕ) : D t (2*(j:ℤ)*(h+2)+(h+2)) - D t (2*(j:ℤ)*(h+2)-(h+2)) =
      f (j+1) - f j := by
    unfold f
    push_cast
    ring_nf
  simp_rw [hf]
  rw [htelescope,h1]
  omega

lemma L_step (n h t : ℕ) (x : ℤ) : L n h (t+1) x = L n h t (x-1) + L n h t (x+1) := by
  unfold L
  rw [D_step,add_add_add_comm (D t (x-1)) _ (D t (x+1)),← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [D_step,D_step]
  ring_nf

lemma L_zero (n h : ℕ) (x : ℤ) (hx : 0 ≤ x) (hxh : x ≤ (h:ℤ)+2) :
    L n h 0 x = if x=1 then 1 else 0 := by
  unfold L
  have aux (j : ℕ) (hj : j ∈ Icc 1 (n+2)) :
      D 0 (2*(j:ℤ)*(h+2)+x) - D 0 (2*(j:ℤ)*(h+2)-x) = 0 := by
    have hj' : 1 ≤ (j:ℤ) := by exact_mod_cast (mem_Icc.mp hj).1
    have hb : 2*((h:ℤ)+2) ≤ 2*j*((h:ℤ)+2) := by nlinarith
    rw [D_support _ _ (by omega), D_support _ _ (by omega), sub_self]
  rw [sum_eq_zero aux,add_zero,D,U_zero,U_zero]
  split_ifs <;> omega

lemma L_paths (n h t x : ℕ) (ht : t ≤ 2*n) (hx : x ≤ h+2) :
    L n h t x = (paths h t x : ℤ) := by
  induction t generalizing x with
  | zero =>
    rw [L_zero _ _ _ (by omega) (by omega)]
    simp [paths]
  | succ t ih =>
    rcases x with _|k
    · simp [L_left,paths_left]
    · by_cases hb : k=h+1
      · subst k
        push_cast
        rw [show (h:ℤ)+1+1 = (h:ℤ)+2 by omega,L_right _ _ _ ht, paths_right]
        rfl
      · have hl := ih k (by omega) (by omega)
        have hr := ih (k+2) (by omega) (by omega)
        rw [L_step, show ((k+1:ℕ):ℤ)-1 = (k:ℤ) by omega,
          show ((k+1:ℕ):ℤ)+1 = ((k+2:ℕ):ℤ) by omega, hl,hr]
        simp [paths,show ¬h+2 ≤ k+1 by omega]

def P (m k : ℕ) : ℤ := Nat.choose m k

lemma up (m k : ℕ) : ((m:ℤ)+1)*P m k = P (m+1) (k+1)*((k:ℤ)+1) := by
  unfold P
  exact_mod_cast Nat.add_one_mul_choose_eq m k

lemma flat (m k : ℕ) : ((m:ℤ)+1)*P m (k+1) = P (m+1) (k+1)*((m:ℤ)-k) := by
  have h : P (m+1) (k+1) = P m k + P m (k+1) := by simp [P,Nat.choose_succ_succ]
  have a := up m k
  rw [h] at a ⊢
  linarith

def diff : ℕ → ℕ → ℕ → ℤ
  | 0,m,k => P m k
  | r+1,m,k => diff r m (k+1) - diff r m k

def scale : ℕ → ℕ → ℤ
  | 0,_ => 1
  | r+1,m => ((m:ℤ)+r+1) * scale r m

lemma diff_one (m k : ℕ) :
    scale 1 m * diff 1 m k = P (m+1) (k+1) * ((m:ℤ)-2*k-1) := by
  simp only [scale,diff,Nat.cast_zero,add_zero,mul_one,mul_sub,flat,up]
  ring

lemma diff_two (m k : ℕ) :
    scale 2 m * diff 2 m k =
      P (m+2) (k+2) * (((m:ℤ)-2*k-2)^2 - (m+2)) := by
  rw [scale,diff,mul_assoc,mul_sub,diff_one,diff_one,mul_sub,
      ← mul_assoc,← mul_assoc _ (P _ _) _]
  have a := flat (m+1) (k+1)
  have b := up (m+1) (k+1)
  push_cast at a b ⊢
  rw [a,b]
  ring

lemma diff_three (m k : ℕ) :
    scale 3 m * diff 3 m k =
      P (m+3) (k+3) * (((m:ℤ)-2*k-3)^3 - (3*(m+3)-2)*(m-2*k-3)) := by
  rw [scale,diff,mul_assoc,mul_sub,diff_two,diff_two,mul_sub,
      ← mul_assoc,← mul_assoc _ (P _ _) _]
  have a := flat (m+2) (k+2)
  have b := up (m+2) (k+2)
  push_cast at a b ⊢
  rw [a,b]
  ring

lemma diff_four (m k : ℕ) :
    scale 4 m * diff 4 m k = P (m+4) (k+4) *
      (((m:ℤ)-2*k-4)^4 - (6*(m+4)-8)*(m-2*k-4)^2 + 3*(m+4)*(m+2)) := by
  rw [scale,diff,mul_assoc,mul_sub,diff_three,diff_three,mul_sub,
      ← mul_assoc,← mul_assoc _ (P _ _) _]
  have a := flat (m+3) (k+3)
  have b := up (m+3) (k+3)
  push_cast at a b ⊢
  rw [a,b]
  ring

def K (n k : ℕ) : ℤ :=
  (Nat.choose (2*n+4) (n+k+2) : ℤ) *
    (16*(k:ℤ)^4 - (48*(n:ℤ)+64)*(k:ℤ)^2 + 12*(n:ℤ)^2 + 36*(n:ℤ) + 24)

lemma kernel (n x : ℕ) : K n (x+2) = scale 4 (2*n) * diff 4 (2*n) (n+x) := by
  rw [diff_four,K,P,show n+(x+2)+2 = n+x+4 by omega]
  push_cast
  ring

def A (n k : ℕ) : ℤ := diff 2 (2*n) (n+k)
def G (n h : ℕ) : ℤ := ∑ j ∈ Icc 1 (n+2), A n (j*(h+2)-1)

lemma U_even (n k : ℕ) : U (2*n) (2*(k:ℤ)) = P (2*n) (n+k) := by
  unfold U C P
  rw [if_pos (by omega),if_neg (by omega),show ((((2*n:ℕ):ℤ)+2*k)/2).toNat = n+k by omega]

lemma image (n k : ℕ) (hk : 1 ≤ k) :
    D (2*n) (2*(k:ℤ)+1) - D (2*n) (2*(k:ℤ)-1) = -A n (k-1) := by
  obtain ⟨r,rfl⟩ : ∃ r, k = r+1 := ⟨k-1,by omega⟩
  simp only [D,A,diff,Nat.add_sub_cancel]
  rw [show 2*((r+1:ℕ):ℤ)+1-1 = 2*((r+1:ℕ):ℤ) by omega,
    show 2*((r+1:ℕ):ℤ)+1+1 = 2*((r+2:ℕ):ℤ) by omega,
    show 2*((r+1:ℕ):ℤ)-1-1 = 2*(r:ℤ) by omega,
    show 2*((r+1:ℕ):ℤ)-1+1 = 2*((r+1:ℕ):ℤ) by omega]
  simp only [U_even, Nat.add_assoc]
  ring_nf

lemma returns (n h : ℕ) : (paths h (2*n) 1 : ℤ) = D (2*n) 1 - G n h := by
  rw [← L_paths n h (2*n) 1 le_rfl (by omega),Nat.cast_one,L,G,sub_eq_add_neg,
      ← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro j hj
  have hj' := (mem_Icc.mp hj).1
  have b : 1 ≤ j*(h+2) := Nat.mul_pos hj' (by omega)
  simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,mul_assoc] using image n (j*(h+2)) b

lemma layer_value (n k : ℕ) :
    (dyckHeightCount n (k+1) : ℤ) = G n k - G n (k+1) := by
  have e := layer n k
  rw [capped_card,capped_card,word_count,word_count] at e
  have he : (dyckHeightCount n (k+1) : ℤ) + paths k (2*n) 1 = paths (k+1) (2*n) 1 := by
    exact_mod_cast e
  rw [returns,returns] at he
  linarith

-- A j-step second difference is a triangular combination of unit differences.

lemma triangular (j : ℕ) (hj : 1 ≤ j) (f : ℕ → ℤ) :
    (∑ u ∈ range (2*j-1), (min (u+1) (2*j-1-u) : ℕ) *
      (f (u+2) - 2*f (u+1) + f u)) = f (2*j) - 2*f j + f 0 := by
  let a (u : ℕ) := (min (u+1) (2*j-1-u) : ℕ) * (f (u+2) - 2*f (u+1) + f u)
  let p (u : ℕ) := (u:ℤ) * (f (u+1)-f u) - f u
  let q (u : ℕ) := (2*(j:ℤ)-u) * (f (u+1)-f u) + f u
  have hp (u : ℕ) (hu : u ∈ range j) : a u = p (u+1)-p u := by
    have := mem_range.mp hu
    dsimp [p,a]
    rw [min_eq_left (by omega : u+1 ≤ 2*j-1-u)]
    push_cast
    ring_nf
  have hq (u : ℕ) (hu : u ∈ range j) : a (j+u) = q (j+(u+1))-q (j+u) := by
    have := mem_range.mp hu
    dsimp [q,a]
    rw [min_eq_right (by omega : 2*j-1-(j+u) ≤ j+u+1),
        Nat.cast_sub (by omega : j+u ≤ 2*j-1),Nat.cast_sub (by omega : 1 ≤ 2*j)]
    push_cast
    ring_nf
  have hz : a (2*j-1) = 0 := by simp [a]; omega
  have ext : (∑ u ∈ range (2*j-1), a u) = ∑ u ∈ range (j+j), a u := by
    rw [show j+j = 2*j-1+1 by omega,sum_range_succ,hz,add_zero]
  have high : ∑ u ∈ range j, a (j+u) = q (j+j) - q (j+0) :=
    (sum_congr rfl hq).trans (sum_range_sub (fun i => q (j+i)) j)
  rw [ext,sum_range_add,sum_congr rfl hp,sum_range_sub,high]
  dsimp [p,q]
  rw [two_mul j]
  ring_nf

lemma piece (n k j : ℕ) (hj : 1 ≤ j) :
    (∑ u ∈ range (2*j-1), (min (u+1) (2*j-1-u) : ℕ) * K n (j*(k+2)+1+u)) =
      scale 4 (2*n) *
        (A n (j*(k+4)-1) - 2*A n (j*(k+3)-1) + A n (j*(k+2)-1)) := by
  let x := j*(k+2)-1
  let f (u : ℕ) := A n (x+u)
  have pos : 1 ≤ j*(k+2) := Nat.mul_pos hj (by omega)
  have he (u : ℕ) : K n (j*(k+2)+1+u) =
      scale 4 (2*n) * (f (u+2) - 2*f (u+1) + f u) := by
    rw [show j*(k+2)+1+u = x+u+2 by unfold x; omega,kernel]
    unfold f A
    simp only [diff, Nat.add_assoc]
    ring_nf
  have f0 : f 0 = A n (j*(k+2)-1) := rfl
  have f1 : f j = A n (j*(k+3)-1) := by
    have h3 : j*(k+3) = j*(k+2)+j := by ring
    rw [h3,show j*(k+2)+j-1 = x+j by unfold x; omega]
  have f2 : f (2*j) = A n (j*(k+4)-1) := by
    have h4 : j*(k+4) = j*(k+2)+2*j := by ring
    rw [h4,show j*(k+2)+2*j-1 = x+2*j by unfold x; omega]
  rw [← f0,← f1,← f2,← triangular j hj f,mul_sum]
  apply sum_congr rfl
  intro u _
  rw [he]
  ring

lemma combine (n k : ℕ) :
    (∑ j ∈ Icc 1 (n+2), ∑ u ∈ range (2*j-1),
      (min (u+1) (2*j-1-u) : ℕ) * K n (j*(k+2)+1+u)) =
      scale 4 (2*n) * ((dyckHeightCount n (k+1):ℤ) - dyckHeightCount n (k+2)) := by
  rw [layer_value,layer_value,show G n k - G n (k+1) - (G n (k+1) - G n (k+2)) =
    G n (k+2) - 2*G n (k+1) + G n k by ring]
  unfold G
  rw [mul_sum,← sum_sub_distrib,← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro j hj
  exact piece n k j (mem_Icc.mp hj).1

end
end DyckImages

-- The first image dominates the sum of the remaining fifth differences.
namespace DyckMiddle
noncomputable section
open DyckImages (K P up flat triangular)

def B (n k : ℕ) : ℝ := Nat.choose (2*n+5) (n+k+3)
def W (k : ℕ) : ℝ := 2*(k:ℝ)+1
def D (n : ℕ) : ℝ := (n:ℝ)+3
def R (d w : ℝ) : ℝ :=
  -w^5 + (20*d-30)*w^3 - (60*d^2-160*d+89)*w

lemma B_nonneg (n k : ℕ) : 0 ≤ B n k := by unfold B; positivity
lemma W_pos (k : ℕ) : 0 < W k := by unfold W; positivity
lemma D_pos (n : ℕ) : 0 < D n := by unfold D; positivity

lemma fifth (n k : ℕ) :
    (2*(n:ℝ)+5)*((K n (k+1) : ℝ)-K n k) = B n k * R (D n) (W k) := by
  have h₀ := flat (2*n+4) (n+k+2)
  have h₁ := up (2*n+4) (n+k+2)
  have a : (2*(n:ℝ)+5)*(Nat.choose (2*n+4) (n+(k+1)+2):ℝ) =
      B n k * (n+2-(k:ℝ)) := by
    have h : (2*(n:ℤ)+5)*P (2*n+4) (n+(k+1)+2) =
        P (2*n+5) (n+k+3) * ((n:ℤ)+2-k) := by
      push_cast at h₀
      rw [show n+(k+1)+2=n+k+2+1 by omega]
      linarith
    unfold P at h
    unfold B
    exact_mod_cast h
  have b : (2*(n:ℝ)+5)*(Nat.choose (2*n+4) (n+k+2):ℝ) =
      B n k * ((n:ℝ)+k+3) := by
    have h : (2*(n:ℤ)+5)*P (2*n+4) (n+k+2) =
        P (2*n+5) (n+k+3) * ((n:ℤ)+k+3) := by
      push_cast at h₁
      linarith
    unfold P at h
    unfold B
    exact_mod_cast h
  unfold K R D W
  push_cast
  rw [mul_sub,← mul_assoc,← mul_assoc (2*(n:ℝ)+5) _ _,a,b]
  ring

lemma shift (n k : ℕ) : B n (k+1) * (D n + (k+1)) = B n k * (D n - (k+1)) := by
  have e := up (2*n+4) (n+k+3)
  have f := flat (2*n+4) (n+k+2)
  have h : P (2*n+5) (n+(k+1)+3) * ((n:ℤ)+3+(k+1)) =
      P (2*n+5) (n+k+3) * ((n:ℤ)+3-(k+1)) := by
    rw [show n+(k+1)+3 = n+k+3+1 by omega]
    push_cast at e f
    linarith
  unfold P at h
  unfold B D
  exact_mod_cast h

lemma exp_ratio (x : ℝ) (hx : 0 ≤ x) : 1-x ≤ (1+x)*exp (-(2*x)) := by
  let f (u : ℝ) := 1+u-(1-u)*exp (2*u)
  have hf : MonotoneOn f (Set.univ : Set ℝ) := by
    apply monotoneOn_of_deriv_nonneg convex_univ
    · unfold f; fun_prop
    · unfold f; fun_prop
    intro u _
    have e : HasDerivAt f (1-(1-2*u)*exp (2*u)) u := by
      have du := hasDerivAt_id' u
      refine ((du.const_add 1).fun_sub
        ((du.const_sub 1).fun_mul (du.const_mul 2).exp)).congr_deriv ?_
      ring
    rw [e.deriv]
    have h : 1-2*u ≤ exp (-(2*u)) := by linarith [add_one_le_exp (-(2*u))]
    rw [exp_neg] at h
    rw [← one_div] at h
    have z := (le_div_iff₀ (exp_pos (2*u))).1 h
    exact sub_nonneg.mpr z
  have hh := hf (Set.mem_univ 0) (Set.mem_univ x) hx
  simp [f] at hh
  rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  linarith

lemma B_next (n k : ℕ) :
    B n (k+1) ≤ B n k * exp (-(2*((k+1)/D n))) := by
  have hd := D_pos n
  have b := B_nonneg n k
  have e := exp_ratio (((k:ℝ)+1)/D n) (by positivity)
  have eh : D n - ((k:ℝ)+1) ≤ (D n + ((k:ℝ)+1))*exp (-(2*((k+1)/D n))) := by
    field_simp at e
    simpa only [mul_comm ((k:ℝ)+1) 2,← mul_div_assoc] using e
  apply le_of_mul_le_mul_right _ (show 0 < D n + ((k:ℝ)+1) by positivity)
  rw [shift]
  nlinarith only [mul_le_mul_of_nonneg_left eh b]

lemma B_decay (n s k : ℕ) (h : s ≤ k) :
    B n k ≤ B n s * exp ((W s ^ 2 - W k ^ 2)/(4*D n)) := by
  induction k, h using Nat.le_induction with
  | base => simp
  | succ k _ ih =>
    have e : (W s ^ 2 - W (k+1) ^ 2)/(4*D n) =
        (W s ^ 2 - W k ^ 2)/(4*D n) + -(2*((k+1)/D n)) := by
      unfold W
      push_cast
      ring
    rw [e,exp_add,← mul_assoc]
    exact (B_next n k).trans (mul_le_mul_of_nonneg_right ih (exp_pos _).le)

lemma scales (n s : ℕ) (hn : 360 ≤ n) (hl : 64*n < 25*(s+1)^2)
    (hu : 2500*s^2 < 6889*n) :
    61 ≤ W s ∧ 49/5 * D n ≤ W s ^ 2 ∧ W s ^ 2 ≤ 284/25 * D n := by
  have m : (360:ℝ) ≤ n := by exact_mod_cast hn
  have a : 64*(n:ℝ) < 25*((s:ℝ)+1)^2 := by exact_mod_cast hl
  have b : 2500*(s:ℝ)^2 < 6889*n := by exact_mod_cast hu
  have hs : 30 ≤ s := by
    by_contra! hs
    have he := Nat.pow_le_pow_left (show s+1 ≤ 30 by omega) 2
    omega
  have hr : (30:ℝ) ≤ s := by exact_mod_cast hs
  unfold W D
  refine ⟨by linarith,?_,?_⟩
  · nlinarith [sq_nonneg ((s:ℝ)-30)]
  · nlinarith [sq_nonneg ((s:ℝ)-32)]

lemma principal (d w : ℝ) (hd : 363 ≤ d) (hw : 61 ≤ w)
    (hl : 49/5*d ≤ w^2) (hu : w^2 ≤ 284/25*d) : 7/25 * w^5 < R d w := by
  have a : 0 ≤ (w^2-49/5*d)*(284/25*d-w^2) := mul_nonneg (by linarith) (by linarith)
  have b : 0 ≤ (284/25*d-w^2)*d := mul_nonneg (by linarith) (by linarith)
  have c : 199/10*d*w^2 ≤ (20*d-30)*w^2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    linarith
  have h : 7/25*w^4 < -w^4 + (20*d-30)*w^2 - (60*d^2-160*d+89) := by
    nlinarith only [a,b,c,hd,sq_nonneg d]
  unfold R
  nlinarith only [mul_lt_mul_of_pos_right h (show 0 < w by linarith)]

lemma rem_bound (d w : ℝ) (hd : 363 ≤ d) (hw : 0 < w)
    (hl : 49/5*d ≤ w^2) : -w^5 ≤ R d w := by
  have h : 0 ≤ (20*d-30)*w^2 - (60*d^2-160*d+89) := by
    nlinarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ 20*d-30 by linarith)]
  unfold R
  nlinarith only [mul_nonneg h hw.le]

lemma near_bound (s j k : ℕ) (hs : 61 ≤ W s) (hj : 2 ≤ j)
    (hk : j*(s-1)+1 ≤ k) :
    s ≤ k ∧ (19*(j:ℝ)+1)/20 ≤ W k/W s := by
  have hm : s-1 ≤ j*(s-1) := by simpa using Nat.mul_le_mul_right (s-1) (show 1 ≤ j by omega)
  refine ⟨by omega, (le_div_iff₀ (W_pos s)).2 ?_⟩
  have sp : 1 ≤ s := by unfold W at hs; norm_cast at hs; omega
  have jp : (2:ℝ) ≤ j := by exact_mod_cast hj
  have hr : (j:ℝ)*((s:ℝ)-1)+1 ≤ k := by
    have e : (j:ℝ)*↑(s-1:ℕ)+1 ≤ k := by exact_mod_cast hk
    rw [Nat.cast_sub sp,Nat.cast_one] at e
    exact e
  unfold W at *
  nlinarith [mul_nonneg (show 0 ≤ (j:ℝ)-1 by linarith)
    (show 0 ≤ 2*(s:ℝ)-59 by linarith)]

lemma exp_numbers : 8 * (39/20:ℝ)^5 * exp (-(27/4)) ≤ 27/100 ∧
    exp (-4) ≤ 1/40 := by
  have h1 : (2718:ℝ)/1000 ≤ exp 1 := by linarith [exp_one_gt_d9]
  have h2 : (164:ℝ)/100 ≤ exp (1/2) := by
    have h : exp (1/2)^2 = exp 1 := by rw [pow_two,← exp_add]; norm_num
    nlinarith [exp_pos (1/2)]
  have h4 : (128:ℝ)/100 ≤ exp (1/4) := by
    have h : exp (1/4)^2 = exp (1/2) := by rw [pow_two,← exp_add]; norm_num
    nlinarith [exp_pos (1/4)]
  constructor
  · have h : exp (27/4) = exp 1 ^ 6 * exp (1/2) * exp (1/4) := by
      rw [← exp_nat_mul,← exp_add,← exp_add]
      norm_num
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),h]
    have b := mul_le_mul (mul_le_mul
      (pow_le_pow_left₀ (by norm_num) h1 6) h2 (by norm_num) (by positivity)) h4
        (by norm_num) (by positivity)
    linarith
  · rw [exp_neg,← one_div,div_le_div_iff₀ (exp_pos _) (by norm_num)]
    have h : exp 4 = exp 1 ^ 4 := by rw [← exp_nat_mul]; norm_num
    rw [h]
    linarith [pow_le_pow_left₀ (by norm_num) h1 4]

lemma majorant (m z : ℝ) (hm : 2 ≤ m) (hz : (19*m+1)/20 ≤ z) :
    m^3 * z^5 * exp (-(49/20)*(z^2-1)) ≤
      8*(39/20)^5 * exp (-(27/4) + (m-2)*(-4)) := by
  have hp : 39/20 ≤ z := by linarith
  have a : m ≤ 2 * exp (m/2-1) := by linarith [add_one_le_exp (m/2-1)]
  have b : z ≤ 39/20 * exp (z/(39/20)-1) := by
    linarith [add_one_le_exp (z/(39/20)-1)]
  have h : 3*(m/2-1)+5*(z/(39/20)-1)+ -(49/20)*(z^2-1) ≤
      -(27/4)+(m-2)*(-4) := by
    nlinarith only [hm,hz,sq_nonneg (z-39/20)]
  have c := mul_le_mul (pow_le_pow_left₀ (by linarith) a 3)
    (pow_le_pow_left₀ (by linarith) b 5) (by positivity) (by positivity)
  apply le_trans (mul_le_mul_of_nonneg_right c (exp_pos (-(49/20)*(z^2-1))).le)
  rw [mul_pow,mul_pow,← exp_nat_mul,← exp_nat_mul]
  have e := mul_le_mul_of_nonneg_left (exp_le_exp.mpr h)
    (by positivity : 0 ≤ 8*(39/20:ℝ)^5)
  rw [exp_add,exp_add] at e
  push_cast
  convert e using 1
  ring

lemma gauss (j : ℕ) (z : ℝ) (hj : 2 ≤ j) (hz : (19*(j:ℝ)+1)/20 ≤ z) :
    (j:ℝ)^3 * z^5 * exp (-(49/20)*(z^2-1)) ≤
      (27/100) * (1/40)^(j-2) := by
  have hr : (2:ℝ) ≤ j := by exact_mod_cast hj
  apply (majorant j z hr hz).trans
  rw [exp_add,← mul_assoc,show (j:ℝ)-2 = ((j-2:ℕ):ℝ) by
    rw [Nat.cast_sub hj]; norm_num,exp_nat_mul]
  exact mul_le_mul exp_numbers.1 (pow_le_pow_left₀ (exp_pos _).le exp_numbers.2 _) (by positivity)
    (by positivity)

def M (n s : ℕ) : ℝ := B n s * W s ^ 5
def E (n s j : ℕ) : ℝ := M n s * (27/100) * (1/40)^(j-2) / (j:ℝ)^3
def delta (n k : ℕ) : ℝ := (2*(n:ℝ)+5)*((K n (k+1):ℝ)-K n k)

lemma main_term (n s : ℕ) (hn : 360 ≤ n) (hs : s ≤ n+2)
    (hl : 64*n < 25*(s+1)^2) (hu : 2500*s^2 < 6889*n) :
    7/25 * M n s < delta n s := by
  obtain ⟨a,b,c⟩ := scales n s hn hl hu
  have hd : 363 ≤ D n := by unfold D; norm_cast; omega
  have hpos : 0 < B n s := by
    unfold B
    exact_mod_cast Nat.choose_pos (show n+s+3 ≤ 2*n+5 by omega)
  unfold M delta
  rw [fifth]
  linarith only [mul_lt_mul_of_pos_left (principal _ _ hd a b c) hpos]

lemma tail_term (n s j k : ℕ) (hn : 360 ≤ n)
    (hl : 64*n < 25*(s+1)^2) (hu : 2500*s^2 < 6889*n)
    (hj : 2 ≤ j) (hk : j*(s-1)+1 ≤ k) : -E n s j ≤ delta n k := by
  obtain ⟨a,b,_⟩ := scales n s hn hl hu
  obtain ⟨hs,hr⟩ := near_bound s j k a hj hk
  let z := W k / W s
  have hjs : (2:ℝ) ≤ j := by exact_mod_cast hj
  have hz : (19*(j:ℝ)+1)/20 ≤ z := hr
  have hz' : 1 ≤ z := by linarith
  have hpos := W_pos s
  have he : W k = W s * z := by unfold z; field_simp
  have hd := D_pos n
  have h1 : (W s ^ 2 - W k ^ 2)/(4*D n) ≤ -(49/20)*(z^2-1) := by
    rw [he,div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right b (show 0 ≤ z^2-1 by nlinarith)]
  have h2 : B n k ≤ B n s * exp (-(49/20)*(z^2-1)) :=
    (B_decay n s k hs).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr h1) (B_nonneg n s))
  have h3 : B n k * W k ^ 5 ≤ E n s j := by
    have hM : 0 ≤ M n s := mul_nonneg (B_nonneg n s) (by positivity)
    apply le_trans (mul_le_mul_of_nonneg_right h2 (pow_nonneg (W_pos k).le 5))
    unfold E
    rw [le_div_iff₀ (by positivity),he]
    have h := mul_le_mul_of_nonneg_left (gauss j z hj hz) hM
    unfold M at h ⊢
    linarith only [h]
  have h4 : 49/5 * D n ≤ W k ^ 2 := by
    apply b.trans
    exact pow_le_pow_left₀ (W_pos s).le (by unfold W; gcongr) 2
  have hd' : 363 ≤ D n := by unfold D; norm_cast; omega
  have h5 := mul_le_mul_of_nonneg_left (rem_bound _ _ hd' (W_pos k) h4) (B_nonneg n k)
  unfold delta
  rw [fifth]
  linarith only [h3,h5]

def block (n s j : ℕ) : ℝ :=
  ∑ u ∈ range (2*j-1), (min (u+1) (2*j-1-u) : ℕ) *
      ((2*(n:ℝ)+5)*((K n (j*(s+1-1)+1+u):ℝ)-K n (j*(s-1)+1+u)))

lemma block_one (n s : ℕ) (hs : 1 ≤ s) : block n s 1 = delta n s := by
  simp [block,delta,Nat.sub_add_cancel hs]

lemma sum_block (n s j u : ℕ) (hs : 1 ≤ s) :
    (2*(n:ℝ)+5)*((K n (j*(s+1-1)+1+u):ℝ)-K n (j*(s-1)+1+u)) =
      ∑ i ∈ range j, delta n (j*(s-1)+1+u+i) := by
  let f (i : ℕ) := (K n (j*(s-1)+1+u+i):ℝ)
  have hh : j*(s+1-1)+1+u = j*(s-1)+1+u+j := by
    rw [Nat.add_sub_cancel]
    have h : j*(s-1) + j = j*s := by rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hs]
    omega
  unfold delta
  rw [← mul_sum,hh]
  change _ = _ * (∑ i ∈ range j, (f (i+1) - f i))
  rw [sum_range_sub]
  rfl

lemma mass (j : ℕ) (hj : 1 ≤ j) :
    (∑ u ∈ range (2*j-1), ((min (u+1) (2*j-1-u) : ℕ):ℝ)) = (j:ℝ)^2 := by
  have h := triangular j hj (fun i => (i:ℤ)^2)
  have h2 (u : ℕ) : ((u+2:ℕ):ℤ)^2 - 2*((u+1:ℕ):ℤ)^2 + (u:ℤ)^2 = 2 := by
    push_cast; ring
  simp_rw [h2] at h
  rw [← sum_mul] at h
  have t : (∑ u ∈ range (2*j-1), ((min (u+1) (2*j-1-u) : ℕ):ℤ)) = (j:ℤ)^2 := by
    norm_num only [Nat.cast_zero,Nat.cast_mul,Nat.cast_ofNat] at h
    linarith
  exact_mod_cast t

def balance (n s j : ℕ) : ℝ :=
    M n s * (27/100) * (40/39) * (1/40)^(j-2)

lemma tail_block (n s j : ℕ) (hn : 360 ≤ n) (hs : 1 ≤ s)
    (hl : 64*n < 25*(s+1)^2) (hu : 2500*s^2 < 6889*n)
    (hj : 2 ≤ j) : balance n s (j+1) - balance n s j ≤ block n s j := by
  have hr : (2:ℝ) ≤ j := by exact_mod_cast hj
  have hj' : (j:ℝ) ≠ 0 := by linarith
  calc
    _ = (j:ℝ)^2 * ((j:ℝ) * -E n s j) := by
      unfold E balance
      rw [show j+1-2 = j-2+1 by omega,pow_succ]
      field_simp
      ring
    _ = ∑ u ∈ range (2*j-1), ((min (u+1) (2*j-1-u) : ℕ):ℝ) *
        ((j:ℝ) * -E n s j) := by rw [← sum_mul,mass _ (by omega)]
    _ ≤ _ := by
      apply sum_le_sum
      intro u _
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [sum_block _ _ _ _ hs]
      have h : (j:ℝ) * -E n s j = ∑ _i ∈ range j, -E n s j := by simp
      rw [h]
      apply sum_le_sum
      intro i _
      exact tail_term n s j _ hn hl hu hj (by omega)

lemma total_pos (n s : ℕ) (hn : 360 ≤ n) (hs : 1 ≤ s) (hsn : s ≤ n+2)
    (hl : 64*n < 25*(s+1)^2) (hu : 2500*s^2 < 6889*n) :
    0 < ∑ j ∈ Icc 1 (n+2), block n s j := by
  have hsub : balance n s (n+3) - balance n s 2 ≤ ∑ j ∈ Icc 2 (n+2), block n s j := by
    rw [← Finset.sum_Icc_sub (show 2 ≤ n+2 by omega) (balance n s)]
    exact sum_le_sum fun j hj => tail_block n s j hn hs hl hu (mem_Icc.mp hj).1
  have hm : 0 ≤ M n s := mul_nonneg (B_nonneg _ _) (pow_nonneg (W_pos _).le _)
  have he : 0 ≤ balance n s (n+3) := by unfold balance; positivity
  have h0 : balance n s 2 ≤ 7/25*M n s := by
    norm_num [balance]
    linarith
  have hmain := main_term n s hn hsn hl hu
  have hset : Icc 1 (n+2) = insert 1 (Icc 2 (n+2)) := by
    ext i
    simp only [mem_Icc,mem_insert]
    omega
  rw [hset,sum_insert (by simp),block_one n s hs]
  linarith

def WS (n s : ℕ) : ℤ :=
  ∑ j ∈ Icc 1 (n+2), ∑ u ∈ range (2*j-1),
    (min (u+1) (2*j-1-u) : ℕ) * K n (j*(s-1)+1+u)

lemma middle (n s : ℕ) (hn : 360 ≤ n) (hs : 1 ≤ s) (hsn : s ≤ n+2)
    (hl : 64*n < 25*(s+1)^2) (hu : 2500*s^2 < 6889*n) :
    WS n s < WS n (s+1) := by
  have h : 0 < (2*(n:ℝ)+5) * ((WS n (s+1):ℝ) - WS n s) := by
    apply lt_of_lt_of_eq (total_pos n s hn hs hsn hl hu)
    unfold WS
    simp only [Int.cast_sum,Int.cast_mul,Int.cast_natCast]
    rw [← sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro j _
    unfold block
    rw [← sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro u _
    ring
  have hpos : 0 < (2*(n:ℝ)+5) := by positivity
  have hlt := sub_pos.mp (pos_of_mul_pos_right h hpos.le)
  exact_mod_cast hlt

end
end DyckMiddle

-- Truncate the reflection sum on its exact nonzero range.
namespace DyckFinite

def bin (n k : ℕ) : ℕ :=
  if k ≤ n then (2*n).factorial / ((n+k).factorial * (n-k).factorial) else 0

def off (n s : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => off n s j + bin n ((j+1)*s-1) + bin n ((j+1)*s+1)

def ctr (n s : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => ctr n s j + 2 * bin n ((j+1)*s)

def up (n s : ℕ) : ℕ := off n s ((n+1)/s)
def dn (n s : ℕ) : ℕ := ctr n s ((n+1)/s)
def descends (n k : ℕ) : Bool :=
  decide (dn n (k+2) + 2 * up n (k+3) + dn n (k+4) ≤
          up n (k+2) + 2 * dn n (k+3) + up n (k+4))

def rowTest (n : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 =>
    rowTest n k &&
    ((32 ≤ n && (25*(k+4)^2 ≤ 64*n || 3*n ≤ (k+4)^2)) ||
      k+2 ≥ n || !descends n k || descends n (k+1))

def verify : ℕ → Bool
  | 0 => true
  | n+1 => verify n && rowTest n (if 32 ≤ n then 2*n.sqrt+2 else n)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem verified : verify 360 = true := by decide +kernel

lemma bin_eq (n k : ℕ) : bin n k = Nat.choose (2*n) (n+k) := by
  unfold bin
  by_cases hk : k ≤ n
  · rw [if_pos hk, Nat.choose_eq_factorial_div_factorial (show n+k ≤ 2*n by omega),
        show 2*n-(n+k) = n-k by omega]
  · rw [if_neg hk, Nat.choose_eq_zero_of_lt (show 2*n < n+k by omega)]

lemma partial_eq (n s b : ℕ) (hs : 1 ≤ s) :
    (off n s b : ℤ) - ctr n s b =
    ∑ j ∈ Icc 1 b, DyckImages.A n (j*s-1) := by
  induction b with
  | zero => simp [off,ctr]
  | succ b ih =>
    have hj : 1 ≤ (b+1)*s := Nat.mul_pos (by omega) hs
    rw [sum_Icc_succ_top (by omega), ← ih]
    simp only [off, ctr, bin_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
               DyckImages.A, DyckImages.diff, DyckImages.P]
    rw [show n+((b+1)*s-1)+1 = n+(b+1)*s by omega,
        show n+((b+1)*s+1) = n+(b+1)*s+1 by omega]
    ring

lemma images_eq (n h : ℕ) : DyckImages.G n h = (up n (h+2) : ℤ) - dn n (h+2) := by
  unfold up dn DyckImages.G
  rw [partial_eq n (h+2) _ (by omega)]
  symm
  apply sum_subset
  · intro i hi
    simp only [mem_Icc] at *
    have := Nat.div_le_self (n+1) (h+2)
    omega
  · intro i hi hni
    simp only [mem_Icc] at hi hni
    have hi' := (Nat.div_lt_iff_lt_mul (show 0 < h+2 by omega)).mp
      (show (n+1)/(h+2) < i by omega)
    have hs : 2*n < n+(i*(h+2)-1) := by omega
    simp only [DyckImages.A, DyckImages.diff, DyckImages.P,
      Nat.choose_eq_zero_of_lt hs, Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt hs),
      Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hs))]
    simp

lemma descends_iff (n k : ℕ) :
    descends n k = true ↔ dyckHeightCount n (k+2) ≤ dyckHeightCount n (k+1) := by
  unfold descends
  rw [decide_eq_true_eq]
  have a := DyckImages.layer_value n k
  have b := DyckImages.layer_value n (k+1)
  simp only [images_eq, Nat.add_assoc, show 1+1=2 from rfl, show 1+2=3 from rfl,
    show 2+2=4 from rfl] at a b
  omega

lemma verify_at {n b : ℕ} (hb : n < b) (hv : verify b = true) :
    rowTest n (if 32 ≤ n then 2*n.sqrt+2 else n) = true := by
  induction b with
  | zero => omega
  | succ b ih =>
    rw [verify, Bool.and_eq_true] at hv
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hb) with rfl | h
    · exact hv.2
    · exact ih h hv.1

lemma test_at {n k b : ℕ} (hb : k < b) (hv : rowTest n b = true)
    (hk : k+2 < n) (lo : 32 ≤ n → 64*n < 25*(k+4)^2)
    (hi : 32 ≤ n → (k+4)^2 < 3*n)
    (hd : descends n k = true) : descends n (k+1) = true := by
  induction b with
  | zero => omega
  | succ b ih =>
    rw [rowTest, Bool.and_eq_true] at hv
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hb) with rfl | h
    · by_cases hn : 32 ≤ n
      · simpa [hn,not_le.mpr (lo hn),not_le.mpr (hi hn),not_le.mpr hk,hd] using hv.2
      · simpa [hn,not_le.mpr hk,hd] using hv.2
    · exact ih h hv.1

lemma high (n h : ℕ) (hn : 32 ≤ n)
    (hh : 3*n ≤ (h+3)^2 ∨ (140 ≤ n ∧ 6889*n ≤ 2500*(h+3)^2)) :
    dyckHeightCount n (h+2) ≤ dyckHeightCount n (h+1) := by
  have kpos (k : ℕ) (hk : h+3 ≤ k) : 0 ≤ DyckImages.K n k := by
    have hn' : (32:ℤ) ≤ n := by exact_mod_cast hn
    unfold DyckImages.K
    apply mul_nonneg (by positivity)
    rcases hh with hh | ⟨hlarge,hh⟩
    · have hb : 3*n ≤ k^2 := hh.trans (Nat.pow_le_pow_left hk _)
      have hi : 3*(n:ℤ) ≤ (k:ℤ)^2 := by exact_mod_cast hb
      nlinarith only [sq_nonneg ((k:ℤ)^2-3*n),
        mul_nonneg (show 0 ≤ 48*(n:ℤ)-64 by omega) (sub_nonneg.mpr hi),
        mul_nonneg (show 0 ≤ (n:ℤ) by omega) (show 0 ≤ (n:ℤ)-13 by omega)]
    · have hb := hh.trans (Nat.mul_le_mul_left 2500 (Nat.pow_le_pow_left hk 2))
      have hi : 6889*(n:ℤ) ≤ 2500*(k:ℤ)^2 := by exact_mod_cast hb
      have hz : 0 ≤ 4*(k:ℤ)^2-11*(n:ℤ) := by linarith
      nlinarith only [sq_nonneg (4*(k:ℤ)^2-11*(n:ℤ)),
        mul_nonneg (show 0 ≤ 10*(n:ℤ)-16 by omega) hz,
        mul_nonneg (show 0 ≤ (n:ℤ) by omega) (show 0 ≤ (n:ℤ)-140 by omega)]
  have hw : 0 ≤ DyckImages.scale 4 (2*n) *
      ((dyckHeightCount n (h+1) : ℤ) - dyckHeightCount n (h+2)) := by
    rw [← DyckImages.combine n h]
    refine sum_nonneg fun j hj => sum_nonneg fun u _ => mul_nonneg (by positivity) ?_
    have ht : h+2 ≤ j*(h+2) := Nat.le_mul_of_pos_left _ (mem_Icc.mp hj).1
    exact kpos _ (by omega)
  have hs : 0 < DyckImages.scale 4 (2*n) := by
    simp only [DyckImages.scale]
    positivity
  have := nonneg_of_mul_nonneg_right hw hs
  omega

lemma finite_step (n h : ℕ) (hn : n < 360) (hh : 1 ≤ h) (hs : h+1 < n)
    (hl : 32 ≤ n → 64*n < 25*(h+3)^2)
    (hd : dyckHeightCount n (h+1) ≤ dyckHeightCount n h) :
    dyckHeightCount n (h+2) ≤ dyckHeightCount n (h+1) := by
  obtain ⟨k,rfl⟩ : ∃ k, h=k+1 := ⟨h-1,by omega⟩
  by_cases hi : 32 ≤ n → (k+4)^2 < 3*n
  · have ht : k < (if 32 ≤ n then 2*n.sqrt+2 else n) := by
      split
      · rename_i hn'
        have hs' : n < (n.sqrt+1)*(n.sqrt+1) := Nat.sqrt_lt.mp (by omega)
        by_contra! hbig
        have hsq := Nat.pow_le_pow_left (show 2*(n.sqrt+1) ≤ k+4 by omega) 2
        nlinarith [hi hn']
      · omega
    exact (descends_iff n (k+1)).mp
      (test_at ht (verify_at hn verified) hs hl hi ((descends_iff n k).mpr hd))
  · push Not at hi
    exact high n (k+1) hi.1 (Or.inl hi.2)

end DyckFinite

namespace DyckDescent

lemma sign (n h : ℕ) (hh : 1 ≤ h) :
    0 ≤ DyckMiddle.WS n (h+2) ↔ dyckHeightCount n (h+1) ≤ dyckHeightCount n h := by
  obtain ⟨k,rfl⟩ : ∃ k, h=k+1 := ⟨h-1,by omega⟩
  have eq : DyckMiddle.WS n (k+1+2) = DyckImages.scale 4 (2*n) *
      ((dyckHeightCount n (k+1):ℤ) - dyckHeightCount n (k+2)) :=
    DyckImages.combine n k
  have hs : 0 < DyckImages.scale 4 (2*n) := by
    simp only [DyckImages.scale]
    positivity
  rw [eq, mul_nonneg_iff_of_pos_left hs, sub_nonneg]
  simp

lemma advance (n h : ℕ) (hh : 1 ≤ h) (hb : h+1 < n)
    (hp : dyckHeightCount n (h+1) ≤ dyckHeightCount n h) :
    dyckHeightCount n (h+2) ≤ dyckHeightCount n (h+1) := by
  have hl (hn : 32 ≤ n) : 64*n < 25*(h+3)^2 := by
    by_contra! le
    obtain ⟨k,rfl⟩ : ∃ k, h=k+1 := ⟨h-1,by omega⟩
    exact (not_le_of_gt (DyckLow.ascend n k hn le)) hp
  by_cases hn : n < 360
  · exact DyckFinite.finite_step n h hn hh hb hl hp
  by_cases hu : 2500*(h+2)^2 < 6889*n
  · have inc := DyckMiddle.middle n (h+2) (by omega) (by omega)
      (by omega) (hl (by omega)) hu
    exact (sign n (h+1) (by omega)).mp (((sign n h hh).mpr hp).trans inc.le)
  · exact DyckFinite.high n h (by omega) (Or.inr ⟨by omega,
      (le_of_not_gt hu).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))⟩)

end DyckDescent

theorem OMA.solution : OMA.R_oeis_a259899_R1.H2 := by
  intro n i j hi hij hj prev
  have chain (t : ℕ) (ht : i ≤ t) : t < n →
      dyckHeightCount n (t+1) ≤ dyckHeightCount n t := by
    induction t, ht using Nat.le_induction with
    | base => intro _; exact prev
    | succ t hit ih => intro hb; exact DyckDescent.advance n t (by omega) hb (ih (by omega))
  exact chain j hij.le hj
