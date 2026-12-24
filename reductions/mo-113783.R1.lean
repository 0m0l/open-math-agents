import OMAStatements.S_mo_113783

-- Reduction mo-113783.R1
-- Credit: @Oceanswave

namespace OMA.R_mo_113783_R1
open OMA.S_mo_113783


-- Three marked generators determine every homomorphism out of their subgroup.
private theorem orbit_bound (a b c : Equiv.Perm ℤ) (m : ℕ)
    (K := Subgroup.closure ({a,b,c} : Set (Equiv.Perm ℤ))) [Finite K]
    (hK : K = Subgroup.closure ({a,b,c} : Set (Equiv.Perm ℤ)))
    (horb : ∀ x : ℤ, Nat.card (MulAction.orbit K x) ≤ m) :
    Nat.card K ≤ m.factorial ^ (m.factorial ^ 3) := by
  classical
  subst K
  let S := ({a,b,c} : Set (Equiv.Perm ℤ))
  let K := Subgroup.closure S
  let T := Equiv.Perm (Fin m)
  have ha : a ∈ K := Subgroup.subset_closure (by simp [S])
  have hb : b ∈ K := Subgroup.subset_closure (by simp [S])
  have hc : c ∈ K := Subgroup.subset_closure (by simp [S])
  let evalGen (ρ : K →* T) : T × T × T := (ρ ⟨a,ha⟩,ρ ⟨b,hb⟩,ρ ⟨c,hc⟩)
  have inj : Function.Injective evalGen := by
    intro ρ σ heq
    have h₁ := congrArg Prod.fst heq
    have h₂ := congrArg (fun t : T × T × T => t.2.1) heq
    have h₃ := congrArg (fun t : T × T × T => t.2.2) heq
    ext ⟨v,hv⟩ : 1
    apply Subgroup.closure_induction (p := fun v hv => ρ ⟨v,hv⟩ = σ ⟨v,hv⟩) _ _ _ _ hv
    · intro v hv
      rcases hv with rfl|rfl|hv
      · exact h₁
      · exact h₂
      · change v = c at hv
        subst v
        exact h₃
    · exact (map_one ρ).trans (map_one σ).symm
    · intro x y hx hy h₁ h₂
      exact (map_mul ρ ⟨x,hx⟩ ⟨y,hy⟩).trans <| (congrArg₂ (· * ·) h₁ h₂).trans (map_mul σ _ _).symm
    · intro x hx ih
      exact (map_inv ρ ⟨x,hx⟩).trans <| (congrArg Inv.inv ih).trans (map_inv σ _).symm
  let _ : Finite (K →* T) := Finite.of_injective _ inj
  have homs : Nat.card (K →* T) ≤ m.factorial ^ 3 := by
    have h := Nat.card_le_card_of_injective _ inj
    simpa [T,Nat.card_prod,Fintype.card_perm,pow_succ,Nat.mul_assoc] using h
  let ev (g : K) (ρ : K →* T) := ρ g
  have sep : Function.Injective ev := by
    intro g h hgh
    apply Subtype.ext
    ext x
    let O := MulAction.orbit K x
    let _ : Finite O := Finite.of_surjective (fun g : K => (⟨g • x, MulAction.mem_orbit _ _⟩ : O))
      (by rintro ⟨y,g,hy⟩; exact ⟨g,Subtype.ext hy⟩)
    let _ := Fintype.ofFinite O
    have cardO : Fintype.card O ≤ m := by simpa only [←Nat.card_eq_fintype_card] using horb x
    let emb : O ↪ Fin m := (Fintype.equivFin O).toEmbedding.trans (Fin.castLEEmb cardO)
    let ρ := (Equiv.Perm.viaEmbeddingHom emb).comp (MulAction.toPermHom K O)
    have eqr := Equiv.Perm.viaEmbeddingHom_injective emb (congrFun hgh ρ)
    have ee := congrArg (fun f : Equiv.Perm O => (f ⟨x,MulAction.mem_orbit_self x⟩ : ℤ)) eqr
    exact ee
  have bound := Nat.card_le_card_of_injective _ sep
  change Nat.card K ≤ _
  exact bound.trans <| by
    rw [Nat.card_fun]
    simp only [T,Nat.card_perm,Nat.card_fin]
    exact Nat.pow_le_pow_right (Nat.factorial_pos _) homs



private theorem invol {a : Equiv.Perm ℤ} (ha : IsClassTransposition a) : a * a = 1 := by
  obtain ⟨p,m,q,n,_,_,_,forth,back,away⟩ := ha
  ext x
  change a (a x) = x
  by_cases left : ∃ k : ℤ, x = p+k*m
  · obtain ⟨k,rfl⟩ := left
    rw [forth,back]
  by_cases right : ∃ k : ℤ, x = q+k*n
  · obtain ⟨k,rfl⟩ := right
    rw [back,forth]
  have hx := away x (fun k => ⟨fun h => left ⟨k,h⟩,fun h => right ⟨k,h⟩⟩)
  rw [hx,hx]

private theorem inactive_orbit (a b c : Equiv.Perm ℤ) (x : ℤ)
    (aa : a*a=1) (bb : b*b=1) (cc : c*c=1)
    (K : Subgroup (Equiv.Perm ℤ)) [Finite K]
    (hK : K = Subgroup.closure ({a,b,c} : Set (Equiv.Perm ℤ)))
    (inactive : ∀ y ∈ MulAction.orbit K x, c y = y) :
    Nat.card (MulAction.orbit K x) ≤ 2 * orderOf (a*b) := by
  classical
  have ha : a ∈ K := hK ▸ Subgroup.subset_closure (by simp)
  have hb : b ∈ K := hK ▸ Subgroup.subset_closure (by simp)
  let r : K := ⟨a*b,K.mul_mem ha hb⟩
  let Z := Subgroup.zpowers r
  let step : Z := ⟨r, Subgroup.mem_zpowers r⟩
  let O := MulAction.orbit K x
  let f (p : Bool × Z) : O := if p.1 then
    ⟨(⟨a,ha⟩ * p.2.1 : K) • x, MulAction.mem_orbit _ _⟩ else
    ⟨p.2.1 • x, MulAction.mem_orbit _ _⟩
  let S : Set ℤ := Set.range (fun p : Bool × Z => (f p : ℤ))
  have a_in : ∀ y ∈ S, a y ∈ S := by
    rintro _ ⟨⟨t,z⟩,rfl⟩
    cases t
    · exact ⟨(true,z),rfl⟩
    · refine ⟨(false,z),?_⟩
      change ((z.1 : K) : Equiv.Perm ℤ) x = (a*a) (((z.1 : K) : Equiv.Perm ℤ) x)
      rw [aa]; rfl
  have ainv : a⁻¹ = a := inv_eq_of_mul_eq_one_left aa
  have binv : b⁻¹ = b := inv_eq_of_mul_eq_one_left bb
  have cinv : c⁻¹ = c := inv_eq_of_mul_eq_one_left cc
  have b_in : ∀ y ∈ S, b y ∈ S := by
    rintro _ ⟨⟨t,z⟩,rfl⟩
    cases t
    · refine ⟨(true,step*z),?_⟩
      change (a * (a*b)) (((z.1 : K) : Equiv.Perm ℤ) x) = b (((z.1 : K) : Equiv.Perm ℤ) x)
      rw [←mul_assoc,aa,one_mul]
    · refine ⟨(false,step⁻¹*z),?_⟩
      change ((a*b)⁻¹) (((z.1 : K) : Equiv.Perm ℤ) x) = (b*a) (((z.1 : K) : Equiv.Perm ℤ) x)
      rw [mul_inv_rev,ainv,binv]
  have c_in : ∀ y ∈ S, c y ∈ S := by
    rintro _ ⟨p,rfl⟩
    rw [inactive _ (f p).property]
    exact ⟨p,rfl⟩
  have move : ∀ v ∈ ({a,b,c} : Set (Equiv.Perm ℤ)), ∀ y ∈ S, v y ∈ S := by
    intro v hv
    rcases hv with rfl | rfl | hv
    · exact a_in
    · exact b_in
    · exact (show v = c from hv) ▸ c_in
  have cover : Function.Surjective f := by
    rintro ⟨y,⟨g,hg⟩,rfl⟩
    have hg' := hK ▸ hg
    have reach : g x ∈ S := by
      apply Subgroup.closure_induction_left (p := fun u _ => u x ∈ S) _ _ _ hg'
      · exact ⟨(false,1),rfl⟩
      · exact fun w hw y _ ih => move w hw (y x) ih
      · intro w hw y _ ih
        have inv : w⁻¹ = w := by
          rcases hw with rfl|rfl|hw
          · exact ainv
          · exact binv
          · exact (show w = c from hw) ▸ cinv
        rw [inv]
        exact move w hw _ ih
    obtain ⟨p,hp⟩ := reach
    exact ⟨p,Subtype.ext hp⟩
  have bound := Nat.card_le_card_of_surjective f cover
  have hr : orderOf (a*b) = orderOf r := orderOf_injective K.subtype Subtype.coe_injective r
  simpa [O,Z,Nat.card_prod,Nat.card_zpowers,hr] using bound



private theorem common_orbit (a b c : Equiv.Perm ℤ) (x : ℤ)
    (m : ℕ) (hm : 0 < m)
    (common : ∀ s ∈ ({a,b,c} : Set (Equiv.Perm ℤ)), ∃ u v : Fin m,
      ∀ (k : ℤ) (r : Fin m), s ((r:ℤ) + k*m) = ((Equiv.swap u v r : Fin m):ℤ) + k*m)
    (selfInv : ∀ s ∈ ({a,b,c} : Set (Equiv.Perm ℤ)), s⁻¹ = s) :
    Nat.card (MulAction.orbit (Subgroup.closure ({a,b,c} : Set (Equiv.Perm ℤ))) x) ≤ 7 := by
  classical
  obtain ⟨a₁,a₂,ha⟩ := common a (by simp)
  obtain ⟨b₁,b₂,hb⟩ := common b (by simp)
  obtain ⟨c₁,c₂,hc⟩ := common c (by simp)
  have hm' : (0:ℤ) < m := by exact_mod_cast hm
  let r : Fin m := ⟨(x % m).toNat, by
    have hn := Int.emod_nonneg x (ne_of_gt hm')
    have hl := Int.emod_lt_of_pos x hm'
    omega⟩
  let k : ℤ := x / m
  let f (j : Fin m) : ℤ := (j:ℤ) + k*m
  have hx : f r = x := by
    dsimp [r,f,k]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg x (ne_of_gt hm')), mul_comm]
    exact Int.emod_add_mul_ediv _ _
  let F : Finset (Fin m) := {r,a₁,a₂,b₁,b₂,c₁,c₂}
  have hF : F.card ≤ 7 := by
    dsimp only [F]
    calc
      _ ≤ _ := Finset.card_insert_le _ _
      _ ≤ _ := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
      _ ≤ 7 := by
        have h := Finset.card_insert_le b₁ ({b₂,c₁,c₂}:Finset (Fin m))
        have h' := Finset.card_insert_le b₂ ({c₁,c₂}:Finset (Fin m))
        have h'' := Finset.card_le_two (a := c₁) (b := c₂)
        omega
  have swap_closed {u v j : Fin m} (hu : u∈F) (hv : v∈F) (hj : j∈F) : Equiv.swap u v j ∈ F := by
    by_cases a : j=u <;> by_cases b : j=v <;> simp_all [Equiv.swap_apply_def]
  let A := F.image f
  have start : x ∈ A := Finset.mem_image.mpr ⟨r,by simp [F],hx⟩
  have stable (t : Equiv.Perm ℤ) (ht : t ∈ ({a,b,c} : Set (Equiv.Perm ℤ))) :
      ∀ y ∈ A, t y ∈ A := by
    intro y hy
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    rcases ht with rfl|rfl|ht
    · exact Finset.mem_image.mpr ⟨_,swap_closed (by simp [F]) (by simp [F]) hj,(ha k j).symm⟩
    · exact Finset.mem_image.mpr ⟨_,swap_closed (by simp [F]) (by simp [F]) hj,(hb k j).symm⟩
    · change t = c at ht
      subst t
      exact Finset.mem_image.mpr ⟨_,swap_closed (by simp [F]) (by simp [F]) hj,(hc k j).symm⟩
  let K := Subgroup.closure ({a,b,c} : Set (Equiv.Perm ℤ))
  have contained : MulAction.orbit K x ⊆ (A : Set ℤ) := by
    rintro _ ⟨⟨g,hg⟩,rfl⟩
    apply Subgroup.closure_induction_left (p := fun u _ => u x ∈ A) start _ _ hg
    · exact fun t ht y _ ih => stable t ht (y x) ih
    · intro t ht y _ ih
      rw [selfInv t ht]
      exact stable t ht (y x) ih
  have le := Nat.card_le_card_of_injective (Set.inclusion contained) (Set.inclusion_injective _)
  apply le.trans
  change (A : Set ℤ).ncard ≤ 7
  rw [Set.ncard_coe_finset]
  exact Finset.card_image_le.trans hF


-- The finite-order two-transposition case is the arithmetic input for an orbit
-- on which one of the three generators acts trivially.
def H1 : Prop := ∃ q : ℕ, ∀ a b : Equiv.Perm ℤ,
    IsClassTransposition a → IsClassTransposition b → IsOfFinOrder (a*b) →
    orderOf (a*b) ≤ q

-- Only individual orbits on which all three involutions move points remain.
-- On a common modulus they act as three ordinary transpositions inside one block.
def H2 : Prop := ∃ n : ℕ, ∀ a b c : Equiv.Perm ℤ,
    IsClassTransposition a → IsClassTransposition b → IsClassTransposition c →
    a ≠ b → a ≠ c → b ≠ c →
    let S := ({a,b,c} : Set (Equiv.Perm ℤ))
    let K := Subgroup.closure S
    Finite K →
    (¬∃ m : ℕ, 0 < m ∧ ∀ s ∈ S, ∃ u v : Fin m,
      ∀ (k : ℤ) (r : Fin m), s ((r:ℤ) + k*m) = ((Equiv.swap u v r : Fin m):ℤ) + k*m) →
    ∀ x : ℤ, (∀ s ∈ S, ∃ y ∈ MulAction.orbit K x, s y ≠ y) →
    Nat.card (MulAction.orbit K x) ≤ n

theorem main : H1 → H2 → type_of% @OMA.S_mo_113783.main := by
  rintro ⟨q,pairs⟩ ⟨n,active⟩
  let m := max 7 (max (2*q) n)
  refine ⟨m.factorial ^ (m.factorial ^ 3),?_⟩
  intro a b c ha hb hc ab ac bc hfinite
  let S := ({a,b,c} : Set (Equiv.Perm ℤ))
  let K := Subgroup.closure S
  let _ : Finite K := hfinite
  apply orbit_bound a b c m K rfl
  intro x
  have bound7 : 7 ≤ m := le_max_left _ _
  have bound2 : 2*q ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have boundn : n ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  by_cases uniform : ∃ d : ℕ, 0 < d ∧ ∀ s ∈ S, ∃ u v : Fin d,
      ∀ (k : ℤ) (r : Fin d), s ((r:ℤ)+k*d) = ((Equiv.swap u v r : Fin d):ℤ)+k*d
  · obtain ⟨d,hd,rep⟩ := uniform
    apply (common_orbit a b c x d hd rep _).trans bound7
    intro s hs
    apply inv_eq_of_mul_eq_one_left
    rcases hs with rfl|rfl|hs
    · exact invol ha
    · exact invol hb
    · exact (show s=c from hs) ▸ invol hc
  by_cases allMove : ∀ s ∈ S, ∃ y ∈ MulAction.orbit K x, s y ≠ y
  · exact (active a b c ha hb hc ab ac bc hfinite uniform x allMove).trans boundn
  push Not at allMove
  obtain ⟨t,ht,fixed⟩ := allMove
  have two (u v w : Equiv.Perm ℤ) (hu : IsClassTransposition u) (hv : IsClassTransposition v)
      (hw : IsClassTransposition w) (same : K = Subgroup.closure ({u,v,w} : Set (Equiv.Perm ℤ)))
      (fix : ∀ y ∈ MulAction.orbit K x, w y = y) : Nat.card (MulAction.orbit K x) ≤ m := by
    have uv : u*v ∈ K := by
      rw [same]
      exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
    have finiteOrder : IsOfFinOrder (u*v) := by
      rw [←orderOf_pos_iff]
      have h := orderOf_injective K.subtype Subtype.coe_injective (⟨u*v,uv⟩ : K)
      exact h.symm ▸ orderOf_pos _
    exact (inactive_orbit u v w x (invol hu) (invol hv) (invol hw) K same fix).trans
      ((Nat.mul_le_mul_left 2 (pairs u v hu hv finiteOrder)).trans bound2)
  rcases ht with rfl|rfl|ht
  · apply two b c t hb hc ha _ fixed
    apply congrArg Subgroup.closure
    ext g
    simp only [S,Set.mem_insert_iff,Set.mem_singleton_iff]
    tauto
  · apply two a c t ha hc hb _ fixed
    apply congrArg Subgroup.closure
    ext g
    simp only [S,Set.mem_insert_iff,Set.mem_singleton_iff]
    tauto
  · change t=c at ht
    subst t
    exact two a b c ha hb hc rfl fixed

end OMA.R_mo_113783_R1
