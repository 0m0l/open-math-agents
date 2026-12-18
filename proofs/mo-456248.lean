import OMAStatements.S_mo_456248

namespace OMA.S_mo_456248

open Matrix

noncomputable def baseH : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1,1,1; 1,2,1+Complex.I; 1,1-Complex.I,2]

private def swapGroup (a b : Fin 3) : Subgroup (Equiv.Perm (Fin 3)) where
  carrier := {p | p=1 ∨ p=Equiv.swap a b}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro p q (rfl | rfl) (rfl | rfl) <;> simp
  inv_mem' := by
    rintro p (rfl | rfl) <;> simp

def G₀ := swapGroup 0 1
def K₀ := swapGroup 1 2

open scoped Classical in
private lemma sum_swap (a b : Fin 3) (hn : a ≠ b) [Fintype (swapGroup a b)] (F : Equiv.Perm (Fin 3) → ℂ) :
    (∑ p : swapGroup a b, F p.val) = F 1+F (Equiv.swap a b) := by
  classical
  let e : Bool → swapGroup a b := fun v => if v then ⟨Equiv.swap a b,Or.inr rfl⟩ else ⟨1,Or.inl rfl⟩
  have he : Function.Bijective e := by
    constructor
    · intro i j hij
      have h := congrArg (fun p : swapGroup a b => p.val a) hij
      cases i <;> cases j <;> first | rfl | simp [e,hn,Ne.symm hn] at h
    · rintro ⟨p,(rfl|rfl)⟩
      · exact ⟨false,rfl⟩
      · exact ⟨true,rfl⟩
  let ζ := Equiv.ofBijective e he
  calc
    _ = ∑ v : Bool, F (e v).val := (Fintype.sum_equiv ζ _ _ fun _ => rfl).symm
    _ = _ := by simp [e,add_comm]

set_option maxHeartbeats 2000000 in
lemma local_value : twoSided baseH G₀ K₀ = 9 - Complex.I := by
  classical
  let _ : Fintype (Equiv.Perm (Fin 3)) := @Equiv.instFintype (Fin 3) (Fin 3)
    (fun a b => Classical.propDecidable (a=b)) (fun a b => Classical.propDecidable (a=b)) _ _
  let F := fun (p q : Equiv.Perm (Fin 3)) => ∏ i, baseH (p i) (q i)
  unfold twoSided G₀ K₀
  conv_lhs =>
    enter [2,p]
    rw [sum_swap 1 2 (by decide) (F p.val)]
  rw [sum_swap 0 1 (by decide) (fun p => F p 1+F p (Equiv.swap 1 2))]
  simp only [F,Fin.prod_univ_three]
  change (1*2*2 + 1*(1+Complex.I)*(1-Complex.I)) +
    (1*1*2 + 1*1*(1-Complex.I)) = _
  linear_combination -Complex.I_sq
lemma local_partition : IsPartitionGroup G₀ ∧ IsPartitionGroup K₀ := by
  constructor
  · refine ⟨![0,0,2],?_⟩
    change ∀ σ : Equiv.Perm (Fin 3), (σ=1 ∨ σ=Equiv.swap 0 1) ↔ _
    decide
  · refine ⟨![0,1,1],?_⟩
    change ∀ σ : Equiv.Perm (Fin 3), (σ=1 ∨ σ=Equiv.swap 1 2) ↔ _
    decide

end OMA.S_mo_456248

namespace OMA.S_mo_456248
open Matrix
open scoped ComplexOrder

noncomputable def witnessH : Matrix (Fin 16 × Fin 3) (Fin 16 × Fin 3) ℂ :=
  fun i j => baseH i.2 j.2

lemma gram_data : witnessH.PosSemidef ∧ witnessH.rank=2 ∧ (∀ i, 0 < (witnessH i i).re) := by
  let U : Matrix (Fin 2) (Fin 3) ℂ := !![1,1,1; 0,1,Complex.I]
  let V : Matrix (Fin 2) (Fin 16 × Fin 3) ℂ := fun i j => U i j.2
  have he : witnessH = V.conjTranspose * V := by
    ext ⟨_,i⟩ ⟨_,j⟩
    rw [Matrix.mul_apply,Fin.sum_univ_two]
    simp only [Matrix.conjTranspose_apply]
    fin_cases i <;> fin_cases j <;>
      norm_num [witnessH,baseH,U,V,sub_eq_add_neg]
  refine ⟨by rw [he]; exact Matrix.posSemidef_conjTranspose_mul_self V,?_,?_⟩
  · rw [he, Matrix.rank_conjTranspose_mul_self]
    apply le_antisymm (by simpa using V.rank_le_card_height)
    let sel : Fin 2 → Fin 16 × Fin 3 := fun j => (0,j.castSucc)
    have hd : (V.submatrix id sel).det ≠ 0 := by
      rw [Matrix.det_fin_two]
      change (1:ℂ)*1-1*0 ≠ 0
      norm_num
    simpa [Matrix.rank_of_det_ne_zero hd] using V.rank_submatrix_le id sel
  · rintro ⟨_,i⟩
    fin_cases i <;> norm_num [witnessH,baseH]

end OMA.S_mo_456248

namespace OMA.S_mo_456248

def blockActionHom (ι : Type) {α : Type} (G : Subgroup (Equiv.Perm α)) :
    (ι → G) →* Equiv.Perm (ι × α) where
  toFun σ :=
    { toFun := fun p => (p.1, (σ p.1).val p.2)
      invFun := fun p => (p.1, (σ p.1).val.symm p.2)
      left_inv := by intro p; simp
      right_inv := by intro p; simp }
  map_one' := by apply Equiv.ext; intro p; rfl
  map_mul' := by intros; apply Equiv.ext; intro p; rfl

@[simp] lemma blockActionHom_apply (ι : Type) {α : Type} (G : Subgroup (Equiv.Perm α))
    (σ : ι → G) (p : ι × α) : blockActionHom ι G σ p = (p.1, (σ p.1).val p.2) := rfl

def blockGroup (ι : Type) {α : Type} (G : Subgroup (Equiv.Perm α)) :
    Subgroup (Equiv.Perm (ι × α)) := (blockActionHom ι G).range

lemma blockGroup_mem {ι α : Type} {G : Subgroup (Equiv.Perm α)} {π : Equiv.Perm (ι × α)} :
    π ∈ blockGroup ι G ↔ ∃ σ : ι → G, blockActionHom ι G σ = π := Iff.rfl

lemma blockActionHom_injective (ι : Type) {α : Type} (G : Subgroup (Equiv.Perm α)) :
    Function.Injective (blockActionHom ι G) := by
  intro σ τ h
  funext b
  apply Subtype.ext
  apply Equiv.ext
  intro x
  exact congrArg (fun π : Equiv.Perm (ι × α) => (π (b,x)).2) h

private lemma twoSided_reindex {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (H : Matrix α α ℂ) (G K : Subgroup (Equiv.Perm α)) (e : β ≃ G) (d : γ ≃ K) :
    twoSided H G K = ∑ σ : β, ∑ τ : γ, ∏ x, H ((e σ).val x) ((d τ).val x) := by
  classical
  unfold twoSided
  symm
  refine Fintype.sum_equiv e _ _ (fun σ => ?_)
  exact d.sum_comp (fun τ : K => ∏ x, H ((e σ).val x) (τ.val x))

open scoped Classical in
private lemma block_factor {ι β γ : Type} [Fintype ι] [Fintype β] [Fintype γ]
    (f : β → γ → ℂ) :
    (∑ σ : ι → β, ∑ τ : ι → γ, ∏ i, f (σ i) (τ i)) =
        (∑ σ : β, ∑ τ : γ, f σ τ) ^ Fintype.card ι := by
  classical
  have h₁ (σ : ι → β) := Fintype.prod_sum (fun (i : ι) (t : γ) => f (σ i) t)
  have h₂ := Fintype.prod_sum (fun (_ : ι) (s : β) => ∑ t : γ, f s t)
  simp_rw [← h₁]
  rw [← h₂]
  simp

lemma block_sum (ι : Type) {α : Type} [Fintype ι] [Fintype α] (H : Matrix α α ℂ)
    (G K : Subgroup (Equiv.Perm α)) :
    twoSided (fun i j : ι × α => H i.2 j.2) (blockGroup ι G) (blockGroup ι K) =
      (twoSided H G K) ^ Fintype.card ι := by
  classical
  let eG : (ι → G) ≃ blockGroup ι G := (MonoidHom.ofInjective (blockActionHom_injective ι G)).toEquiv
  let eK : (ι → K) ≃ blockGroup ι K := (MonoidHom.ofInjective (blockActionHom_injective ι K)).toEquiv
  let HH : Matrix (ι × α) (ι × α) ℂ := Matrix.of (fun i j => H i.2 j.2)
  calc
    _ = ∑ σ : ι → G, ∑ τ : ι → K, ∏ p, HH ((eG σ).val p) ((eK τ).val p) :=
      twoSided_reindex HH (blockGroup ι G) (blockGroup ι K) eG eK
    _ = ∑ σ : ι → G, ∑ τ : ι → K, ∏ b : ι, ∏ x : α, H ((σ b).val x) ((τ b).val x) := by
      apply Finset.sum_congr rfl
      intro σ _
      apply Finset.sum_congr rfl
      intro τ _
      exact Fintype.prod_prod_type (fun p : ι × α => H ((σ p.1).val p.2) ((τ p.1).val p.2))
    _ = _ := block_factor (ι := ι) (fun (s : G) (t : K) => ∏ x, H (s.val x) (t.val x))

end OMA.S_mo_456248

namespace OMA.S_mo_456248

lemma block_partition {α : Type} [Fintype α] (ι : Type) [Fintype ι]
    (G : Subgroup (Equiv.Perm α)) (hG : IsPartitionGroup G) :
    IsPartitionGroup (blockGroup ι G) := by
  classical
  obtain ⟨c,hc⟩ := hG
  let color (u : ι × α) := (u.1,c u.2)
  refine ⟨color,?_⟩
  intro π
  constructor
  · rintro ⟨s,rfl⟩ ⟨b,x⟩
    change (b,c ((s b).val x))=(b,c x)
    rw [(hc _).mp (s b).property x]
  · intro h
    have hfst (b : ι) (x : α) : (π (b,x)).1=b := congrArg Prod.fst (h (b,x))
    have hcolor (b : ι) (x : α) : c (π (b,x)).2=c x := congrArg Prod.snd (h (b,x))
    let F (b : ι) (x : α) := (π (b,x)).2
    have hinj (b : ι) : Function.Injective (F b) := by
      intro x y he
      have he' : π (b,x)=π (b,y) := Prod.ext ((hfst b x).trans (hfst b y).symm) he
      exact congrArg Prod.snd (π.injective he')
    let s (b : ι) : Equiv.Perm α := Equiv.ofBijective (F b) (Finite.injective_iff_bijective.mp (hinj b))
    have hs (b : ι) : s b ∈ G := (hc _).mpr (hcolor b)
    refine ⟨fun b => ⟨s b,hs b⟩,?_⟩
    ext ⟨b,x⟩ : 1
    exact Prod.ext (hfst b x).symm rfl

end OMA.S_mo_456248

theorem OMA.solution : type_of% @OMA.S_mo_456248.main := by
  classical
  intro bound
  let G := OMA.S_mo_456248.blockGroup (Fin 16) OMA.S_mo_456248.G₀
  let K := OMA.S_mo_456248.blockGroup (Fin 16) OMA.S_mo_456248.K₀
  obtain ⟨hp,hr,hd⟩ := OMA.S_mo_456248.gram_data
  obtain ⟨c,hc,hbound⟩ := bound _ G K
    (OMA.S_mo_456248.block_partition _ _ OMA.S_mo_456248.local_partition.1)
    (OMA.S_mo_456248.block_partition _ _ OMA.S_mo_456248.local_partition.2)
  have hb := hbound OMA.S_mo_456248.witnessH hp hr
  have hpos := mul_pos hc (Finset.prod_pos (s := Finset.univ) fun i _ => hd i)
  have hreal := lt_of_lt_of_le hpos hb
  have he := OMA.S_mo_456248.block_sum (Fin 16) OMA.S_mo_456248.baseH
    OMA.S_mo_456248.G₀ OMA.S_mo_456248.K₀
  change OMA.S_mo_456248.twoSided OMA.S_mo_456248.witnessH G K = _ at he
  rw [he,OMA.S_mo_456248.local_value,Fintype.card_fin] at hreal
  norm_num [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,pow_succ] at hreal
