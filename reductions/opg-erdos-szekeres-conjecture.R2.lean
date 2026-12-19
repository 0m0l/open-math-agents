import OMAStatements.S_opg_erdos_szekeres_conjecture
import Mathlib

/-! The five-point case follows by the parity of the signs of the four-point determinants.
Carathéodory's theorem upgrades convexity of every quadruple to convexity of the whole
set. The remaining quantitative problem concerns only integer lattice configurations. -/
namespace OMA.R_opg_erdos_szekeres_conjecture_R2
open OMA.S_opg_erdos_szekeres_conjecture
section
variable {orient : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2)) → ℝ}
variable {quad : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2)) → ℝ}
variable (hO : ∀ a b c, orient a b c = (b 0-a 0)*(c 1-a 1)-(b 1-a 1)*(c 0-a 0))
variable (hQ : ∀ a b c d, quad a b c d = orient a b c * orient a b d * orient a c d * orient b c d)
include hO in
theorem orient_swap (a b c : (EuclideanSpace ℝ (Fin 2))) : orient b a c = -orient a b c := by simp only [hO]; ring

include hO in
theorem orient_cycle (a b c : (EuclideanSpace ℝ (Fin 2))) : orient b c a = orient a b c := by simp only [hO]; ring

include hO in
theorem orient_ne {a b c : (EuclideanSpace ℝ (Fin 2))} (hab : a ≠ b) (h : ¬ Collinear ℝ ({a,b,c} : Set (EuclideanSpace ℝ (Fin 2)))) :
    orient a b c ≠ 0 := by
  intro hz
  apply h
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a,b-a,?_⟩
  rintro p (rfl|rfl|hp)
  · exact ⟨0,by simp⟩
  · exact ⟨1,by simp⟩
  · have eq : p=c := hp
    subst p
    simp only [hO] at hz
    by_cases h0 : b 0 - a 0 = 0
    · have h1 : b 1 - a 1 ≠ 0 := by
        intro z
        apply hab
        ext j
        fin_cases j <;> first | exact (sub_eq_zero.mp h0).symm | exact (sub_eq_zero.mp z).symm
      refine ⟨(c 1-a 1)/(b 1-a 1),?_⟩
      ext j
      change c j = (c 1-a 1)/(b 1-a 1) * (b j-a j)+a j
      fin_cases j
      · change c 0 = (c 1-a 1)/(b 1-a 1) * (b 0-a 0) + a 0
        field_simp [h1]
        nlinarith only [hz]
      · change c 1 = (c 1-a 1)/(b 1-a 1) * (b 1-a 1) + a 1
        field_simp [h1]
        nlinarith only [hz]
    · refine ⟨(c 0-a 0)/(b 0-a 0),?_⟩
      ext j
      change c j = (c 0-a 0)/(b 0-a 0) * (b j-a j)+a j
      fin_cases j
      · change c 0 = (c 0-a 0)/(b 0-a 0) * (b 0-a 0) + a 0
        field_simp [h0]
        nlinarith only [hz]
      · change c 1 = (c 0-a 0)/(b 0-a 0) * (b 1-a 1) + a 1
        field_simp [h0]
        nlinarith only [hz]

include hO in
theorem same_side {a b c p : (EuclideanSpace ℝ (Fin 2))} (hp : p ∈ convexHull ℝ ({a,b,c} : Set (EuclideanSpace ℝ (Fin 2)))) :
    0 ≤ orient a b c * orient a b p := by
  let H := {x : (EuclideanSpace ℝ (Fin 2)) | 0 ≤ orient a b c * orient a b x}
  have cv : Convex ℝ H := by
    intro x hx y hy u v hu hv huv
    change 0 ≤ orient a b c * orient a b (u • x + v • y)
    change 0 ≤ orient a b c * orient a b x at hx
    change 0 ≤ orient a b c * orient a b y at hy
    have aff : orient a b (u • x + v • y) = u * orient a b x + v * orient a b y := by
      simp only [hO]
      change (b 0-a 0)*(u*x 1+v*y 1-a 1) - (b 1-a 1)*(u*x 0+v*y 0-a 0) = _
      linear_combination ((b 0-a 0)*a 1-(b 1-a 1)*a 0) * (huv)
    rw [aff]
    nlinarith [mul_nonneg hu hx,mul_nonneg hv hy]
  apply convexHull_min (t := H) _ cv hp
  rintro x (rfl|rfl|hx)
  · simp [H,hO]
  · simp [H,hO,mul_comm]
  · have eq : x=c := hx
    subst x
    change 0 ≤ orient a b c * orient a b c
    exact mul_self_nonneg _

private theorem rotate_triangle (a b c : (EuclideanSpace ℝ (Fin 2))) :
    ({a,b,c} : Set (EuclideanSpace ℝ (Fin 2))) = {b,c,a} := by ext x; simp; tauto

include hO hQ in
theorem triangle_quad_nonpos {a b c p : (EuclideanSpace ℝ (Fin 2))} (hp : p ∈ convexHull ℝ ({a,b,c} : Set (EuclideanSpace ℝ (Fin 2))))
    (nz : orient a b c ≠ 0) : quad a b c p ≤ 0 := by
  have h₁ := (same_side hO) hp
  rw [rotate_triangle a b c] at hp
  have h₂ := (same_side hO) hp
  rw [rotate_triangle b c a] at hp
  have h₃ := (same_side hO) hp
  rw [(orient_cycle hO) a b c] at h₂
  rw [(orient_cycle hO) b c a,(orient_cycle hO) a b c,(orient_swap hO) a c p] at h₃
  have hh := mul_nonneg (mul_nonneg h₁ h₂) h₃
  by_contra! pos
  have bad := mul_pos (sq_pos_of_ne_zero nz) pos
  simp only [hQ] at bad
  nlinarith only [hh,bad]

include hO in
theorem orient_swap_last (a b c : (EuclideanSpace ℝ (Fin 2))) : orient a c b = -orient a b c := by simp only [hO]; ring

include hO hQ in
theorem quad_swap_ab (a b c d : (EuclideanSpace ℝ (Fin 2))) : quad b a c d = quad a b c d := by
  simp only [hQ]
  rw [(orient_swap hO) a b c,(orient_swap hO) a b d]
  ring

include hO hQ in
theorem quad_swap_bc (a b c d : (EuclideanSpace ℝ (Fin 2))) : quad a c b d = quad a b c d := by
  simp only [hQ]
  rw [(orient_swap_last hO) a b c,(orient_swap hO) b c d]
  ring

include hO hQ in
theorem quad_swap_cd (a b c d : (EuclideanSpace ℝ (Fin 2))) : quad a b d c = quad a b c d := by
  simp only [hQ]
  rw [(orient_swap_last hO) a c d,(orient_swap_last hO) b c d]
  ring

include hO hQ in
theorem outside_last {a b c d : (EuclideanSpace ℝ (Fin 2))} (pos : 0 < quad a b c d) :
    d ∉ convexHull ℝ ({a,b,c} : Set (EuclideanSpace ℝ (Fin 2))) := by
  have nz : orient a b c ≠ 0 := by intro z; simp [hQ,z] at pos
  exact fun hd ↦ (not_lt_of_ge ((triangle_quad_nonpos hO hQ) hd nz)) pos

include hO hQ in
theorem rotate_quad (a b c d : (EuclideanSpace ℝ (Fin 2))) : quad b c d a = quad a b c d := by
  rw [(quad_swap_cd hO hQ) b c a d,(quad_swap_bc hO hQ) b a c d,(quad_swap_ab hO hQ) a b c d]

theorem erase_to_triangle (a b c d : (EuclideanSpace ℝ (Fin 2))) :
    ((↑(({a,b,c,d} : Finset (EuclideanSpace ℝ (Fin 2))).erase d)) : Set (EuclideanSpace ℝ (Fin 2))) ⊆ {a,b,c} := by
  classical
  intro x hx
  simp only [Finset.mem_coe,Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton] at hx
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  tauto

include hO hQ in
theorem convex_four {a b c d : (EuclideanSpace ℝ (Fin 2))} (pos : 0 < quad a b c d) :
    ∀ p ∈ ({a,b,c,d} : Finset (EuclideanSpace ℝ (Fin 2))), p ∉ convexHull ℝ ((↑(({a,b,c,d} : Finset (EuclideanSpace ℝ (Fin 2))).erase p)) : Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  have last {x y z t : (EuclideanSpace ℝ (Fin 2))} (pos : 0 < quad x y z t) :
      t ∉ convexHull ℝ ((↑(({x,y,z,t} : Finset (EuclideanSpace ℝ (Fin 2))).erase t)) : Set (EuclideanSpace ℝ (Fin 2))) :=
    fun h ↦ (outside_last hO hQ) pos (convexHull_mono (erase_to_triangle x y z t) h)
  have rotate (x y z t : (EuclideanSpace ℝ (Fin 2))) : ({x,y,z,t} : Finset (EuclideanSpace ℝ (Fin 2))) = {y,z,t,x} := by
    ext v
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with hp|hp|hp|hp <;> subst p
  · rw [rotate]
    apply last
    rwa [(rotate_quad hO hQ)]
  · rw [rotate a b c d,rotate b c d a]
    apply last
    rwa [(rotate_quad hO hQ),(rotate_quad hO hQ)]
  · rw [rotate a b c d,rotate b c d a,rotate c d a b]
    apply last
    rwa [(rotate_quad hO hQ),(rotate_quad hO hQ),(rotate_quad hO hQ)]
  · exact last pos

include hQ in
theorem five_product (a b c d e : (EuclideanSpace ℝ (Fin 2))) :
    quad a b c d * quad a b c e * quad a b d e * quad a c d e * quad b c d e =
    (orient a b c * orient a b d * orient a b e * orient a c d * orient a c e *
     orient a d e * orient b c d * orient b c e * orient b d e * orient c d e)^2 := by
  simp only [hQ]
  ring

include hQ in
theorem positive_selector (v : Fin 5 → (EuclideanSpace ℝ (Fin 2)))
    (nz : ∀ i j k : Fin 5, i < j → j < k → orient (v i) (v j) (v k) ≠ 0) :
    ∃ i j k t : Fin 5, i < j ∧ j < k ∧ k < t ∧ 0 < quad (v i) (v j) (v k) (v t) := by
  by_contra failure
  have small (i j k t : Fin 5) (a : i < j) (b : j < k) (c : k < t) :
      quad (v i) (v j) (v k) (v t) ≤ 0 := le_of_not_gt (fun h ↦ failure ⟨i,j,k,t,a,b,c,h⟩)
  have h0123 := small 0 1 2 3 (by decide) (by decide) (by decide)
  have h0124 := small 0 1 2 4 (by decide) (by decide) (by decide)
  have h0134 := small 0 1 3 4 (by decide) (by decide) (by decide)
  have h0234 := small 0 2 3 4 (by decide) (by decide) (by decide)
  have h1234 := small 1 2 3 4 (by decide) (by decide) (by decide)
  have h := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg_of_nonpos_of_nonpos h0123 h0124) h0134) h0234) h1234
  rw [(five_product hQ)] at h
  apply (sq_pos_of_ne_zero (a := _) _).not_ge h
  repeat' apply mul_ne_zero
  all_goals exact nz _ _ _ (by decide) (by decide)
end

theorem four_of_five (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (gp : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → b ≠ c → a ≠ c → ¬ Collinear ℝ ({a,b,c} : Set (EuclideanSpace ℝ (Fin 2))))
    (card : 5 ≤ S.card) :
    ∃ T : Finset (EuclideanSpace ℝ (Fin 2)), T ⊆ S ∧ T.card = 4 ∧
      ∀ p ∈ T, p ∉ convexHull ℝ ((↑(T.erase p)) : Set (EuclideanSpace ℝ (Fin 2))) := by
  let orient (a b c : (EuclideanSpace ℝ (Fin 2))) : ℝ := (b 0-a 0)*(c 1-a 1)-(b 1-a 1)*(c 0-a 0)
  let quad (a b c d : (EuclideanSpace ℝ (Fin 2))) : ℝ := orient a b c * orient a b d * orient a c d * orient b c d
  have hO (a b c : (EuclideanSpace ℝ (Fin 2))) : orient a b c = (b 0-a 0)*(c 1-a 1)-(b 1-a 1)*(c 0-a 0) := rfl
  have hQ (a b c d : (EuclideanSpace ℝ (Fin 2))) : quad a b c d = orient a b c * orient a b d * orient a c d * orient b c d := rfl
  classical
  let e : Fin 5 ↪ (EuclideanSpace ℝ (Fin 2)) := (Fin.castLEEmb (show 5 ≤ Fintype.card (↥S) by simpa using card)).trans
    ((Fintype.equivFin (↥S)).symm.toEmbedding.trans (Function.Embedding.subtype _))
  have mem (i : Fin 5) : e i ∈ S := ((Fintype.equivFin (↥S)).symm _).property
  have nz (i j k : Fin 5) (ij : i < j) (jk : j < k) : orient (e i) (e j) (e k) ≠ 0 :=
    (orient_ne hO) (e.injective.ne ij.ne) (gp _ (mem i) _ (mem j) _ (mem k)
      (e.injective.ne ij.ne) (e.injective.ne jk.ne) (e.injective.ne (ij.trans jk).ne))
  obtain ⟨i,j,k,t,ij,jk,kt,h⟩ := (positive_selector hQ) e nz
  refine ⟨{e i,e j,e k,e t},?_,?_,(convex_four hO hQ) h⟩
  · intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with hp|hp|hp|hp <;> subst p <;> apply mem
  · simp [Finset.card_insert_of_notMem,ij.ne,jk.ne,kt.ne,(ij.trans jk).ne,
      (jk.trans kt).ne,((ij.trans jk).trans kt).ne]

theorem convex_of_four (S : Finset (EuclideanSpace ℝ (Fin 2))) (card : 4 ≤ S.card)
    (allFour : ∀ U ⊆ S, U.card = 4 →
      ∀ p ∈ U, p ∉ convexHull ℝ ((↑(U.erase p)) : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∀ p ∈ S, p ∉ convexHull ℝ ((↑(S.erase p)) : Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  intro p hp inside
  rw [convexHull_eq_union] at inside
  simp only [Set.mem_iUnion,exists_prop] at inside
  obtain ⟨A,hA,ind,mem⟩ := inside
  have sub : A ⊆ S.erase p := hA
  have dim := ind.card_le_finrank_succ
  have ambient := (vectorSpan ℝ (Set.range ((↑) : A → EuclideanSpace ℝ (Fin 2)))).finrank_le
  have small : A.card ≤ 3 := by
    simpa using (dim.trans (Nat.succ_le_succ ambient))
  obtain ⟨B,hAB,hBS,hB⟩ := Finset.exists_subsuperset_card_eq sub small
    (show 3 ≤ (S.erase p).card by rw [Finset.card_erase_of_mem hp]; omega)
  have np : p ∉ B := fun hb ↦ Finset.notMem_erase p S (hBS hb)
  let U := insert p B
  have hU : U ⊆ S := Finset.insert_subset hp (hBS.trans (Finset.erase_subset _ _))
  have eq : U.erase p = B := Finset.erase_insert np
  have outside := allFour U hU (by simp [U,np,hB]) p (by simp [U])
  rw [eq] at outside
  have subAB : (A : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (B : Set (EuclideanSpace ℝ (Fin 2))) := hAB
  exact outside ((convexHull_mono (𝕜 := ℝ) subAB) mem)

/-- Realize a finite planar order type on the integer lattice. Convexity
only needs to transfer back for individual four-point sets. -/
def H1 : Prop := ∀ S : Finset (EuclideanSpace ℝ (Fin 2)), IsGeneralPosition S →
  ∃ Z : Finset (EuclideanSpace ℝ (Fin 2)), Z.card = S.card ∧ IsGeneralPosition Z ∧
    (∀ x ∈ Z, ∀ i, ∃ k : ℤ, x i = k) ∧
    ∃ f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      Set.InjOn f Z ∧ (∀ z ∈ Z, f z ∈ S) ∧
      ∀ U ⊆ Z, U.card = 4 → InConvexPosition U → InConvexPosition (U.image f)

/-- On integer lattice configurations and for n at least six, the
quantitative core asks for n points on which every quadruple is convex. -/
def H2 : Prop := ∀ n : ℕ, 6 ≤ n → ∀ Z : Finset (EuclideanSpace ℝ (Fin 2)),
  IsGeneralPosition Z → (∀ x ∈ Z, ∀ i, ∃ k : ℤ, x i = k) →
  2 ^ (n-2) + 1 ≤ Z.card → ∃ J ⊆ Z, J.card = n ∧
    ∀ U ⊆ J, U.card = 4 → InConvexPosition U

/-- The sharp pentagon threshold: every nine general-position planar points
contain five in convex position. -/
def H3 : Prop := ∀ S : Finset (EuclideanSpace ℝ (Fin 2)), IsGeneralPosition S → 9 ≤ S.card →
  ∃ T ⊆ S, T.card = 5 ∧ InConvexPosition T

theorem triangle (S : Finset (EuclideanSpace ℝ (Fin 2))) (gp : IsGeneralPosition S)
    (card : 3 ≤ S.card) : ∃ T ⊆ S, T.card = 3 ∧ InConvexPosition T := by
  classical
  obtain ⟨T,sub,hT⟩ := Finset.exists_subset_card_eq card
  refine ⟨T,sub,hT,?_⟩
  intro p hp inside
  obtain ⟨a,b,ab,pair⟩ := Finset.card_eq_two.mp (show (T.erase p).card = 2 by
    rw [Finset.card_erase_of_mem hp,hT])
  have ha : a ∈ T.erase p := by rw [pair]; simp
  have hb : b ∈ T.erase p := by rw [pair]; simp
  have gp' := gp p (sub hp) a (sub (Finset.mem_of_mem_erase ha)) b
    (sub (Finset.mem_of_mem_erase hb)) (Finset.ne_of_mem_erase ha).symm ab (Finset.ne_of_mem_erase hb).symm
  rw [pair] at inside
  apply gp'
  apply collinear_insert_of_mem_affineSpan_pair
  apply convexHull_subset_affineSpan
  simpa using inside

theorem main : H1 → H2 → H3 → type_of% @OMA.S_opg_erdos_szekeres_conjecture.main := by
  classical
  intro realize clique pentagon n hn S gp size
  by_cases tri : n=3
  · subst n
    exact triangle S gp (by norm_num at size; exact size)
  by_cases four : n=4
  · subst n
    exact four_of_five S gp (by norm_num at size; exact size)
  by_cases five : n = 5
  · subst n
    exact pentagon S gp (by norm_num at size; exact size)
  have hn6 : 6 ≤ n := by omega
  obtain ⟨Z,hZ,gZ,integral,f,inj,maps,transfer⟩ := realize S gp
  obtain ⟨J,sub,hJ,localFour⟩ := clique n hn6 Z gZ integral (hZ ▸ size)
  have injJ : Set.InjOn f (J : Set _) := inj.mono sub
  have count : (J.image f).card = n := (Finset.card_image_of_injOn injJ).trans hJ
  refine ⟨J.image f,?_,count,convex_of_four _ (by omega) ?_⟩
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    exact maps z (sub hz)
  intro U hU h4
  obtain ⟨K,hK,rfl⟩ := Finset.subset_image_iff.mp hU
  have cardK : K.card = 4 := (Finset.card_image_of_injOn (injJ.mono hK)).symm.trans h4
  exact transfer K (hK.trans sub) cardK (localFour K hK cardK)

end OMA.R_opg_erdos_szekeres_conjecture_R2
