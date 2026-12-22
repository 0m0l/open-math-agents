import OMAReductions.R_arxiv_2309_16252_R2_H1_R1

-- Credit: @vubui

open RegularWreathProduct
open scoped commutatorElement

namespace WreathCover

variable {D Q : Type*} [Group D] [Group Q]

def base : (Q → D) →* D ≀ᵣ Q where
  toFun u := ⟨u,1⟩
  map_one' := rfl
  map_mul' u v := by ext <;> simp

@[simp] theorem base_left (u : Q → D) : (base u).left = u := rfl
@[simp] theorem base_right (u : Q → D) : (base u).right = 1 := rfl

def lamp [DecidableEq Q] (i : Q) : D →* D ≀ᵣ Q :=
  base.comp (MonoidHom.mulSingle (fun _ : Q => D) i)

@[simp] theorem lamp_left [DecidableEq Q] (i : Q) (a : D) : (lamp i a).left = Pi.mulSingle i a := rfl
@[simp] theorem lamp_right [DecidableEq Q] (i : Q) (a : D) : (lamp i a).right = 1 := rfl

theorem shift [DecidableEq Q] (j i : Q) (a : D) :
    (inl j : D ≀ᵣ Q) * lamp i a * (inl j)⁻¹ = lamp (j*i) a := by
  ext k
  · by_cases hk : k = j*i
    · subst k; simp
    · have hk' : j⁻¹ * k ≠ i := by
        intro he
        apply hk
        rw [← he]
        group
      simp [Pi.mulSingle_eq_of_ne hk, Pi.mulSingle_eq_of_ne hk']
  · simp

private theorem base_le [Finite Q] [DecidableEq Q] (H : Subgroup (D ≀ᵣ Q))
    (hl : ∀ (i : Q) (a : D), lamp i a ∈ H) : base.range ≤ H := by
  let _ := Fintype.ofFinite Q
  rintro _ ⟨u,rfl⟩
  change u ∈ H.comap base
  rw [← Finset.noncommProd_mulSingle u]
  apply Subgroup.noncommProd_mem
  intro i _
  exact hl i (u i)

theorem product_decomp (g : D ≀ᵣ Q) : base g.left * inl g.right = g := by
  ext <;> simp

/-- For a nontrivial centerless lamp group, only the identity centralizes the base. -/
theorem centralizes_base [Nontrivial D] (hZ : Subgroup.center D = ⊥) (w : D ≀ᵣ Q)
    (hc : ∀ b : Q → D, w * base b = base b * w) : w = 1 := by
  classical
  have eqn (b : Q → D) (i : Q) : w.left i * b (w.right⁻¹*i) = b i * w.left i := by
    simpa using congrArg (fun y : D ≀ᵣ Q => y.left i) (hc b)
  have hr : w.right = 1 := by
    by_contra hn
    obtain ⟨a,ha⟩ := exists_ne (1 : D)
    have h := eqn (Pi.mulSingle (1 : Q) a) w.right
    simp [Pi.mulSingle_eq_of_ne hn] at h
    exact ha h
  have hl (i : Q) : w.left i = 1 := by
    apply Subgroup.mem_bot.mp
    rw [← hZ, Subgroup.mem_center_iff]
    intro a
    simpa [hr] using (eqn (fun _ => a) i).symm
  ext i
  · exact hl i
  · exact hr

theorem one_lamp_commutator [DecidableEq Q] (u : Q → D) (i : Q) (a : D) :
    ⁅base u,lamp i a⁆ = lamp i ⁅u i,a⁆ := by
  ext j
  · by_cases hj : j=i
    · subst j; simp [commutatorElement_def]
    · simp [commutatorElement_def, Pi.mulSingle_eq_of_ne hj]
  · simp [commutatorElement_def]

/-- Every nontrivial normal subgroup of a finite regular wreath product of a simple
nonabelian group contains its full base. -/
theorem base_le_normal [Finite Q] [IsSimpleGroup D] (hZ : Subgroup.center D = ⊥)
    (N : Subgroup (D ≀ᵣ Q)) [N.Normal] (hN : N ≠ ⊥) : base.range ≤ N := by
  classical
  obtain ⟨⟨w,hwN⟩,hw1'⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hN
  have hw1 : w ≠ 1 := fun he => hw1' (Subtype.ext he)
  have hnot : ¬ ∀ b : Q → D, w * base b = base b * w := fun c => hw1 (centralizes_base hZ w c)
  obtain ⟨b,hb⟩ := not_forall.mp hnot
  let v := ⁅w, base b⁆
  have hv : v ∈ N := Subgroup.commutator_le_left N ⊤ (Subgroup.commutator_mem_commutator hwN (Subgroup.mem_top _))
  have hvr : v.right = 1 := by simp [v, commutatorElement_def]
  have hve : base v.left = v := by ext <;> simp [hvr]
  have hvne : v ≠ 1 := fun he => hb (commutatorElement_eq_one_iff_mul_comm.mp he)
  obtain ⟨i,hi⟩ : ∃ i, v.left i ≠ 1 := by
    by_contra! hh
    apply hvne
    ext i
    · exact hh i
    · exact hvr
  have hh : v.left i ∉ Subgroup.center D := by simpa [hZ] using hi
  rw [Subgroup.mem_center_iff] at hh
  obtain ⟨a,ha⟩ := not_forall.mp hh
  let L := N.comap (lamp i : D →* D ≀ᵣ Q)
  have hL : ⁅v.left i,a⁆ ∈ L := by
    change lamp i ⁅v.left i,a⁆ ∈ N
    rw [← one_lamp_commutator, hve]
    exact Subgroup.commutator_le_left N ⊤ (Subgroup.commutator_mem_commutator hv (Subgroup.mem_top _))
  have hLt : L = ⊤ := (IsSimpleGroup.eq_bot_or_eq_top_of_normal L inferInstance).resolve_left (by
    intro hbot
    rw [hbot, Subgroup.mem_bot] at hL
    exact ha (commutatorElement_eq_one_iff_mul_comm.mp hL).symm)
  apply base_le N
  intro j t
  have hl : lamp i t ∈ N := show t ∈ L from hLt ▸ Subgroup.mem_top _
  have hcon := (inferInstance : N.Normal).conj_mem _ hl (inl (j*i⁻¹))
  rw [shift] at hcon
  simpa using hcon

private theorem injective_base : Function.Injective (base : (Q → D) →* D ≀ᵣ Q) :=
  fun _ _ h => congrArg RegularWreathProduct.left h

theorem normal_base : (base : (Q → D) →* D ≀ᵣ Q).range.Normal := by
  have he : (base : (Q → D) →* D ≀ᵣ Q).range = rightHom.ker := by
    ext g
    constructor
    · rintro ⟨u,rfl⟩; rfl
    · intro hg
      change g.right = 1 at hg
      exact ⟨g.left, by ext <;> simp [hg]⟩
  rw [he]
  infer_instance

theorem base_nontrivial [Nontrivial D] : (base : (Q → D) →* D ≀ᵣ Q).range ≠ ⊥ := by
  obtain ⟨a,ha⟩ := exists_ne (1 : D)
  intro he
  have hm : base (fun _ : Q => a) ∈ (base : (Q → D) →* D ≀ᵣ Q).range := ⟨_,rfl⟩
  rw [he, Subgroup.mem_bot] at hm
  exact ha (congrArg (fun w : D ≀ᵣ Q => w.left 1) hm)

theorem generated_from_identity [Finite Q] [DecidableEq Q] (H : Subgroup (D ≀ᵣ Q))
    (ha : ∀ a : D, lamp 1 a ∈ H) (hq : ∀ q : Q, inl q ∈ H) : H = ⊤ := by
  have hl (j : Q) (a : D) : lamp j a ∈ H := by
    simpa [shift] using H.mul_mem (H.mul_mem (hq j) (ha a)) (H.inv_mem (hq j))
  apply (Subgroup.eq_top_iff' _).mpr
  intro w
  rw [← product_decomp w]
  exact H.mul_mem (base_le H hl ⟨_,rfl⟩) (hq _)

private theorem range_le_derived {A C : Type*} [Group A] [Group C] (f : A →* C)
    (hp : commutator A = ⊤) : f.range ≤ commutator C := by
  rw [MonoidHom.range_eq_map, ← hp, map_commutator_eq]
  exact Subgroup.commutator_mono le_top le_top

theorem wreath_perfect [Finite Q] (hD : commutator D = ⊤) (hQ : commutator Q = ⊤) :
    commutator (D ≀ᵣ Q) = ⊤ := by
  classical
  apply generated_from_identity
  · exact fun a => range_le_derived (lamp (1 : Q)) hD ⟨a,rfl⟩
  · exact fun q => range_le_derived inl hQ ⟨q,rfl⟩

theorem generator_bound [Finite Q] (A : Finset D) (B : Finset Q)
    (hA : Subgroup.closure (A : Set D) = ⊤) (hB : Subgroup.closure (B : Set Q) = ⊤) :
    ∃ T : Finset (D ≀ᵣ Q), T.card ≤ A.card + B.card ∧ Subgroup.closure (T : Set (D ≀ᵣ Q)) = ⊤ := by
  classical
  let T : Finset (D ≀ᵣ Q) := A.image (lamp (1 : Q)) ∪ B.image inl
  refine ⟨T, (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le), ?_⟩
  let H := Subgroup.closure (T : Set (D ≀ᵣ Q))
  apply generated_from_identity H
  · have he : Subgroup.closure (A : Set D) ≤ H.comap (lamp 1) := by
      apply (Subgroup.closure_le _).mpr
      intro a ha
      exact Subgroup.subset_closure (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha))
    rw [hA] at he
    exact fun a => he (Subgroup.mem_top a)
  · have he : Subgroup.closure (B : Set Q) ≤ H.comap inl := by
      apply (Subgroup.closure_le _).mpr
      intro q hq
      exact Subgroup.subset_closure (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq))
    rw [hB] at he
    exact fun q => he (Subgroup.mem_top q)

end WreathCover

namespace A5Certificate

abbrev A5 := alternatingGroup (Fin 5)
abbrev Triple := Fin 5 × Fin 5 × Fin 5

def five : A5 := ⟨finRotate 5, Equiv.Perm.finRotate_bit1_mem_alternatingGroup (n := 2)⟩

def three : A5 := ⟨Equiv.swap (0 : Fin 5) 1 * Equiv.swap 1 2, by
  apply Equiv.Perm.mul_mem_alternatingGroup_of_isSwap
  · exact ⟨0,1,by decide,rfl⟩
  · exact ⟨1,2,by decide,rfl⟩⟩

def act (a : A5) (t : Triple) : Triple := (a.val t.1, a.val t.2.1, a.val t.2.2)

def orbitBall : ℕ → Finset Triple
  | 0 => {(0,1,2)}
  | n + 1 => let X := orbitBall n; X ∪ X.image (act five) ∪ X.image (act three)

theorem orbitBall_range (n : ℕ) (H : Subgroup A5) (ha : five ∈ H) (hb : three ∈ H) :
    ∀ t ∈ orbitBall n, ∃ g : H, act g.val (0,1,2) = t := by
  induction n with
  | zero =>
    intro t ht
    have he : t = (0,1,2) := Finset.mem_singleton.mp ht
    exact ⟨1,by rw [he]; rfl⟩
  | succ n ih =>
    intro t ht
    rcases Finset.mem_union.mp ht with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact ih t h
      · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
        obtain ⟨g,rfl⟩ := ih v hv
        exact ⟨(⟨five,ha⟩ : H) * g,rfl⟩
    · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨g,rfl⟩ := ih v hv
      exact ⟨(⟨three,hb⟩ : H) * g,rfl⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem orbitBall_eight : (orbitBall 8).card = 60 := by decide

theorem generators : ∃ A : Finset A5, A.card ≤ 2 ∧ Subgroup.closure (A : Set A5) = ⊤ := by
  classical
  let A : Finset A5 := {five,three}
  let H := Subgroup.closure (A : Set A5)
  have ha : five ∈ H := Subgroup.subset_closure (by simp [A])
  have hb : three ∈ H := Subgroup.subset_closure (by simp [A])
  let coord (g : H) := act g.val (0,1,2)
  have hin : orbitBall 8 ⊆ Finset.univ.image coord := by
    intro t ht
    obtain ⟨g,hg⟩ := orbitBall_range 8 H ha hb t ht
    exact Finset.mem_image.mpr ⟨g, Finset.mem_univ _, hg⟩
  have low := (Finset.card_le_card hin).trans Finset.card_image_le
  rw [orbitBall_eight, Finset.card_univ, ← Nat.card_eq_fintype_card] at low
  refine ⟨A, Finset.card_le_two, H.eq_top_of_card_eq (H.card_le_card_group.antisymm ?_)⟩
  change Nat.card (alternatingGroup (Fin 5)) ≤ Nat.card H
  rw [nat_card_alternatingGroup, Nat.card_fin]
  exact low


end A5Certificate

/-- The explicit cofinal wreath construction, with two extra generators. -/
theorem OMA.solution : OMA.R_arxiv_2309_16252_R2_H1_R1.H2 := by
  classical
  intro H _ _ d hH hgen
  obtain ⟨B, hd, hB⟩ := hgen
  obtain ⟨A, ha, hA⟩ := A5Certificate.generators
  let D := alternatingGroup (Fin 5)
  let _ : IsSimpleGroup D := alternatingGroup.isSimpleGroup (by simp)
  have hD : commutator D = ⊤ := commutator_alternatingGroup_eq_top (by simp)
  have hZ : Subgroup.center D = ⊥ := (IsSimpleGroup.eq_bot_or_eq_top_of_normal
    (Subgroup.center D) inferInstance).resolve_right (by
      intro he
      have hh := (commutator_eq_bot_iff_center_eq_top D).mpr he
      rw [hD] at hh
      exact top_ne_bot hh)
  obtain ⟨T,hT,hgenT⟩ := WreathCover.generator_bound A B hA hB
  let M := (WreathCover.base : (H → D) →* D ≀ᵣ H).range
  refine ⟨WreathCover.wreath_perfect hD hH, ⟨T,by omega,hgenT⟩,
    M,WreathCover.normal_base,WreathCover.base_nontrivial,?_,?_⟩
  · exact ⟨(MonoidHom.ofInjective (f := (WreathCover.base : (H → D) →* D ≀ᵣ H))
        (fun _ _ e => congrArg RegularWreathProduct.left e)).symm⟩
  · intro N _ hn
    exact WreathCover.base_le_normal hZ N hn
