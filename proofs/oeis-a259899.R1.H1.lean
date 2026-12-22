import OMAReductions.R_oeis_a259899_R1

-- Credit: @nixhound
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

theorem OMA.solution : OMA.R_oeis_a259899_R1.H1 := by
  intro n _ k
  have he := DyckSpectrum.height_spectral n k
  rw [DyckSpectrum.kernel_eq (k+1) (2*n) 1 (by omega),
    DyckSpectrum.kernel_eq k (2*n) 1 (by omega),
    DyckSpectrum.returns,DyckSpectrum.returns] at he
  exact he
