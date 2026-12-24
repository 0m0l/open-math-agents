import OMAStatements.S_mo_375897

/-!
Source: https://mathoverflow.net/questions/375897
Credit: @Cameron-Lyons (Codex)

The graph, fibers, invariant coordinates, local equations, class
identity and Hilbert functions are proved directly. The statement
file explains the geometric construction and the application of
these calculations to divisorial contractions.
-/

namespace OMA.S_mo_375897
noncomputable section
open scoped Classical
open Module

variable {V : Type} [AddCommGroup V] [Module ℂ V] {I : Type}

theorem dual_one {v : V} (hv : v ≠ 0) : ∃ l : Dual ℂ V, l v = 1 := by
  obtain ⟨l,hl,_⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
    (p := (⊥ : Submodule ℂ V)) (show v ∉ (⊥ : Submodule ℂ V) from hv) inferInstance
  exact ⟨(l v)⁻¹ • l,inv_mul_cancel₀ hl⟩

theorem independent {u v : V} {l : Dual ℂ V} (hu : l u = 1) (hv : l v = 0)
    (hne : v ≠ 0) : frame u v := by
  obtain ⟨k,hk⟩ := dual_one hne
  exact ⟨l,k - k u • l,hu,hv,by simp [hu],by simp [hv,hk]⟩

theorem outer_eq {u v : V} : outer u = outer v ↔ u = v ∨ u = -v := by
  constructor
  · intro e
    by_cases h : u = 0
    · by_cases hv : v = 0
      · exact Or.inl (h.trans hv.symm)
      obtain ⟨l,hl⟩ := dual_one hv
      have c := congrFun e l
      simp [outer,h,hl] at c
      exact Or.inl (h.trans c)
    obtain ⟨l,hl⟩ := dual_one h
    have c := congrFun e l
    simp [outer,hl] at c
    have d : (l v)^2 = 1^2 := by
      have h' := congrArg l c
      simpa [pow_two,hl] using h'.symm
    obtain h'|h' := sq_eq_sq_iff_eq_or_eq_neg.mp d
    · exact Or.inl (by simpa [h'] using c)
    · exact Or.inr (by simpa [h'] using c)
  · rintro (rfl|rfl)
    · rfl
    · funext l
      simp [outer]

theorem plucker_contraction {B : Form V} (hB : symmetric B) (u v : V)
    (l k : Dual ℂ V) : k (gram B u v l) = B (wedge u v l) (wedge u v k) := by
  simp only [gram,mat,wedge,map_add,map_sub,map_smul,LinearMap.sub_apply,
    LinearMap.smul_apply,smul_eq_mul,hB u v]
  ring

theorem gram_quadric {B : Form V} (hB : symmetric B) (u v : V) (s t : ℂ) :
    quadric B (s • u + t • v) v = s^2 * quadric B u v := by
  simp only [quadric,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    smul_eq_mul,hB u v]
  ring

theorem schur (u v : V) (a b c : ℂ) (l k : Dual ℂ V) :
    l (mat u v a b c l) • mat u v a b c k =
    outer (mat u v a b c l) k + (a*c - b^2) • outer (wedge u v l) k := by
  simp only [outer,wedge,mat,map_add,map_sub,map_smul,smul_eq_mul]
  module

theorem chart_gram {B : Form V} (hB : symmetric B) {u v : V} {a b c t : ℂ}
    (hu : B u u = t*c) (huv : B u v = -(t*b)) (hv : B v v = t*a)
    (l : Dual ℂ V) :
    let x := mat u v a b c l
    let w := wedge u v l
    B x x = (a*c - b^2) * B w w ∧ B x w = 0 ∧ B w w = t * l x := by
  simp only [mat,wedge,map_add,map_sub,map_smul,LinearMap.add_apply,
    LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,hB u v,hu,huv,hv]
  constructor
  · ring
  constructor <;> ring

theorem chart_skew {A : I → Form V} (hA : skewFamily A) {u v : V}
    (ha : ∀ i, A i u v = 0) (a b c : ℂ) (l : Dual ℂ V) (i : I) :
    A i (mat u v a b c l) (wedge u v l) = 0 := by
  have h : A i v u = 0 := by
    have h := hA i (u+v)
    simpa only [map_add,LinearMap.add_apply,hA i u,hA i v,ha i,zero_add,add_zero] using h
  simp only [mat,wedge,map_add,map_sub,map_smul,LinearMap.add_apply,
    LinearMap.smul_apply,smul_eq_mul,hA i u,hA i v,ha i,h,mul_zero,sub_zero,add_zero]

theorem pivot_plane (u v : V) (a b c : ℂ) (l : Dual ℂ V)
    (h : l (mat u v a b c l) = 1) :
    plane u v = plane (mat u v a b c l) (wedge u v l) := by
  let p := a * l u + b * l v
  let q := b * l u + c * l v
  change l (p • u + q • v) = 1 at h
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at h
  change plane u v = plane (p • u + q • v) (l u • v - l v • u)
  ext x
  constructor
  · rintro ⟨s,t,rfl⟩
    refine ⟨s * l u + t * l v,p*t - q*s,?_⟩
    calc
      _ = (p * l u + q * l v) • (s • u + t • v) := by rw [h,one_smul]
      _ = _ := by module
  · rintro ⟨s,t,rfl⟩
    exact ⟨s*p - t*l v,s*q + t*l u,by module⟩

theorem wedge_ne {u v : V} (hf : frame u v) {a b c : ℂ} {l : Dual ℂ V}
    (h : l (mat u v a b c l) = 1) : wedge u v l ≠ 0 := by
  obtain ⟨s,t,su,sv,tu,tv⟩ := hf
  intro e
  have hu : l u = 0 := by simpa [wedge,tu,tv] using congrArg t e
  have hv : l v = 0 := by simpa [wedge,su,sv] using congrArg s e
  simp [mat,hu,hv] at h

theorem lift_iff {B : Form V} {A : I → Form V} (hB : symmetric B) (hA : skewFamily A)
    (l : Dual ℂ V) (U : Set V) (S : Tensor V) :
    Graph B A U S ∧ l (S l) = 1 ↔ Lift B A l U S := by
  constructor
  · rintro ⟨⟨u,v,a,b,c,t,hf,rfl,ha,_,hu,huv,hv,rfl⟩,he⟩
    obtain ⟨h₁,h₂,_⟩ := chart_gram hB hu huv hv l
    refine ⟨_,_,a*c-b^2,he,?_,wedge_ne hf he,pivot_plane u v a b c l he,
      ?_,h₁,h₂,chart_skew hA ha _ _ _ _⟩
    · simp [wedge,mul_comm]
    · funext k
      simpa only [he,one_smul,Pi.add_apply,Pi.smul_apply] using schur u v a b c l k
  · rintro ⟨x,w,z,hx,hw,hn,rfl,rfl,h₁,h₂,h₃⟩
    refine ⟨⟨x,w,1,0,z,B w w,independent hx hw hn,rfl,h₃,Or.inl one_ne_zero,
      h₁.trans (mul_comm _ _),by simp [h₂],by simp,?_⟩,?_⟩
    · funext k
      simp [outer,mat,mul_smul]
    · simp [outer,hx,hw]

theorem direction_iff (B : Form V) (A : I → Form V) (l : Dual ℂ V) (x w : V) :
    w ∈ LinearMap.ker (direction B A l x) ↔ l w = 0 ∧ B x w = 0 ∧ ∀ i, A i x w = 0 := by
  simp [direction,funext_iff,and_assoc]

theorem direction_dim [FiniteDimensional ℂ V] [Fintype I] (B : Form V) (A : I → Form V)
    (l : Dual ℂ V) (x : V) :
    finrank ℂ V ≤ 2 + Fintype.card I + finrank ℂ (LinearMap.ker (direction B A l x)) := by
  have h := (direction B A l x).finrank_range_add_finrank_ker
  have h' := (LinearMap.range (direction B A l x)).finrank_le
  rw [finrank_prod,finrank_prod,finrank_self,finrank_pi] at h'
  omega

theorem exists_direction [FiniteDimensional ℂ V] [Fintype I]
    (hd : 2 + Fintype.card I < finrank ℂ V)
    (B : Form V) (A : I → Form V) (l : Dual ℂ V) (x : V) :
    ∃ w : V, w ≠ 0 ∧ l w = 0 ∧ B x w = 0 ∧ ∀ i, A i x w = 0 := by
  have h : LinearMap.ker (direction B A l x) ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by
      rwa [finrank_prod,finrank_prod,finrank_self,finrank_pi])
  obtain ⟨w,hw,h₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  exact ⟨w,h₀,(direction_iff _ _ _ _ _).mp hw⟩

theorem chart_iff [FiniteDimensional ℂ V] [Fintype I]
    (hd : 2 + Fintype.card I < finrank ℂ V)
    {B : Form V} {A : I → Form V} (hB : symmetric B) (hA : skewFamily A)
    (l : Dual ℂ V) (S : Tensor V) :
    ((∃ U, Graph B A U S) ∧ l (S l) = 1) ↔
    ∃ x y, Chart B A l x y ∧ S = Cover x y := by
  constructor
  · rintro ⟨⟨U,hu⟩,he⟩
    obtain ⟨x,w,z,hx,hw,_,_,rfl,h₁,h₂,h₃⟩ := (lift_iff hB hA l U S).mp ⟨hu,he⟩
    obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq z (show 0 < 2 by decide)
    refine ⟨x,s • w,⟨hx,by simp [hw],?_,by simp [h₂],fun i => by simp [h₃ i]⟩,?_⟩
    · simp [h₁,← hs,pow_two,mul_assoc]
    · funext k
      simp only [Cover,outer,Pi.add_apply,Pi.smul_apply,map_smul,smul_eq_mul,← hs]
      module
  · rintro ⟨x,y,⟨hx,hy,h₁,h₂,h₃⟩,rfl⟩
    suffices h : ∃ U, Lift B A l U (Cover x y) by
      obtain ⟨U,hU⟩ := h
      obtain ⟨hg,he⟩ := (lift_iff hB hA l U _).mpr hU
      exact ⟨⟨U,hg⟩,he⟩
    by_cases h : y = 0
    · subst y
      obtain ⟨w,hn,hw,hh,ha⟩ := exists_direction hd B A l x
      refine ⟨plane x w,x,w,0,hx,hw,hn,rfl,?_,?_,hh,ha⟩
      · funext k
        simp [Cover,outer]
      · simpa using h₁
    · exact ⟨plane x y,x,y,1,hx,hy,h,rfl,by simp [Cover],by simpa using h₁,h₂,h₃⟩

theorem sign_orbit {B : Form V} {A : I → Form V}
    {l : Dual ℂ V} {x y u v : V} (h : Chart B A l x y) (h' : Chart B A l u v) :
    Cover x y = Cover u v ↔ x = u ∧ (y = v ∨ y = -v) := by
  simp only [Cover,← outer_eq]
  constructor
  · intro e
    have hx : x = u := by
      simpa [outer,h.1,h.2.1,h'.1,h'.2.1] using congrFun e l
    subst u
    exact ⟨rfl,add_left_cancel e⟩
  · rintro ⟨rfl,he⟩
    rw [he]

theorem graph_center {B : Form V} {A : I → Form V} (hB : symmetric B) (hA : skewFamily A)
    {l : Dual ℂ V} {x : V} (h : l x = 1) (U : Set V) :
    Graph B A U (outer x) ↔ B x x = 0 ∧
      ∃ w ∈ LinearMap.ker (direction B A l x), w ≠ 0 ∧ U = plane x w := by
  constructor
  · intro e
    obtain ⟨u,w,z,hu,hw,hn,hU,he,h₁,h₂,h₃⟩ :=
      (lift_iff hB hA l U _).mp ⟨e,by simp [outer,h]⟩
    have eu : x = u := by simpa [outer,h,hu,hw] using congrFun he l
    subst u
    obtain ⟨k,hk⟩ := dual_one hn
    have ez : z = 0 := by
      have g : z • w = 0 := by simpa [outer,hk] using (congrFun he k).symm
      exact (smul_eq_zero.mp g).resolve_right hn
    exact ⟨by simpa [ez] using h₁,w,(direction_iff _ _ _ _ _).mpr ⟨hw,h₂,h₃⟩,hn,hU⟩
  · rintro ⟨h₀,w,hk,hn,rfl⟩
    obtain ⟨hw,h₂,h₃⟩ := (direction_iff _ _ _ _ _).mp hk
    exact ((lift_iff hB hA l _ _).mpr
      ⟨x,w,0,h,hw,hn,rfl,by simp,by simp [h₀],h₂,h₃⟩).1

theorem plane_eq_direction {l : Dual ℂ V} {x w v : V}
    (hx : l x = 1) (hw : l w = 0) (hv : l v = 0) (hn : w ≠ 0) :
    plane x w = plane x v ↔ ∃ c : ℂ, c ≠ 0 ∧ w = c • v := by
  constructor
  · intro e
    have h : w ∈ plane x v := e ▸ (show w ∈ plane x w from ⟨0,1,by simp⟩)
    obtain ⟨s,t,he⟩ := h
    have hs : s = 0 := by simpa [hx,hv,hw] using (congrArg l he).symm
    rw [hs,zero_smul,zero_add] at he
    exact ⟨t,fun h₀ => hn (by rw [he,h₀,zero_smul]),he⟩
  · rintro ⟨c,hc,rfl⟩
    ext u
    constructor
    · rintro ⟨s,t,rfl⟩
      exact ⟨s,t*c,by rw [mul_smul]⟩
    · rintro ⟨s,t,rfl⟩
      exact ⟨s,t*c⁻¹,by rw [mul_smul,inv_smul_smul₀ hc]⟩

theorem range_lift {x w : V} {l : Dual ℂ V} {z : ℂ} (hx : l x = 1) (hw : l w = 0)
    (hn : w ≠ 0) (hz : z ≠ 0) :
    Set.range (outer x + z • outer w) = plane x w := by
  obtain ⟨a,b,hax,haw,hbx,hbw⟩ := independent hx hw hn
  ext u
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨k x,z*k w,by simp [outer,mul_smul]⟩
  · rintro ⟨s,t,rfl⟩
    refine ⟨s • a + (z⁻¹ * t) • b,?_⟩
    simp [outer,hax,haw,hbx,hbw,← mul_smul,hz]

theorem off_center {B : Form V} {A : I → Form V} (hB : symmetric B) (hA : skewFamily A)
    {l : Dual ℂ V} {U : Set V} {S : Tensor V} (hg : Graph B A U S) (hn : l (S l) = 1)
    (h : S ≠ outer (S l)) : U = Set.range S := by
  obtain ⟨x,w,z,hx,hw,hw₀,rfl,rfl,_,_,_⟩ := (lift_iff hB hA l U S).mp ⟨hg,hn⟩
  have hz : z ≠ 0 := by
    intro e
    apply h
    rw [e,zero_smul,add_zero]
    simp [outer,hx]
  exact (range_lift hx hw hw₀ hz).symm

theorem normalized {B : Form V} {A : I → Form V} {U : Set V} {S : Tensor V}
    (h : Graph B A U S) : ∃ l : Dual ℂ V, l (S l) = 1 := by
  obtain ⟨u,v,a,b,c,_,⟨p,q,hp,hp',hq,hq'⟩,_,_,hn,_,_,_,rfl⟩ := h
  have h₀ : ∃ l : Dual ℂ V, l (mat u v a b c l) ≠ 0 := by
    by_cases ha : a ≠ 0
    · exact ⟨p,by simp [mat,hp,hp',ha]⟩
    by_cases hc : c ≠ 0
    · exact ⟨q,by simp [mat,hq,hq',hc]⟩
    have hb : b ≠ 0 := (hn.resolve_left (not_not.mpr (not_not.mp ha))).resolve_right hc
    refine ⟨p+q,?_⟩
    simp [mat,hp,hp',hq,hq',not_not.mp ha,not_not.mp hc,← two_mul,hb]
  obtain ⟨l,hl⟩ := h₀
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (l (mat u v a b c l))⁻¹ (show 0 < 2 by decide)
  refine ⟨r • l,?_⟩
  calc
    _ = r^2 * l (mat u v a b c l) := by
      simp only [mat,LinearMap.smul_apply,smul_eq_mul,map_add,map_smul]
      ring
    _ = 1 := by rw [hr,inv_mul_cancel₀ hl]

theorem strict_transform {B : Form V} {u v : V} {a b c t : ℂ} (hf : frame u v)
    (hu : B u u = t*c) (huv : B u v = -(t*b)) (hv : B v v = t*a)
    {l : Dual ℂ V} (hn : l (mat u v a b c l) = 1) :
    quadric B u v = t^2 * (a*c-b^2) ∧
    gram B u v = t • mat u v a b c ∧
    (a*c-b^2 = 0 ↔ mat u v a b c = outer (mat u v a b c l)) := by
  refine ⟨by rw [quadric,hu,huv,hv]; ring,?_,?_⟩
  · funext k
    simp only [gram,mat,hu,huv,hv,Pi.smul_apply]
    module
  · have eq : mat u v a b c =
        outer (mat u v a b c l) + (a*c - b^2) • outer (wedge u v l) := by
      funext k
      simpa only [hn,one_smul,Pi.add_apply,Pi.smul_apply] using schur u v a b c l k
    constructor
    · intro e
      exact (eq.trans (by rw [e,zero_smul,add_zero]))
    · intro he
      have he' := eq.symm.trans he
      have hw := wedge_ne hf hn
      obtain ⟨k,hk⟩ := dual_one hw
      have hz : (a*c-b^2) • wedge u v l = 0 := by simpa [outer,hk] using congrFun he' k
      exact (smul_eq_zero.mp hz).resolve_right hw

theorem witt_chart (R : Form V) (x y : Witt V) :
    x.2.1 = 1 ∧ y.2.1 = 0 ∧ polar R x x = polar R y y ∧ polar R x y = 0 ↔
    x = evenPt R x.1 y.1 ∧ y = oddPt R x.1 y.1 := by
  rcases x with ⟨z,u,t⟩
  rcases y with ⟨w,v,s⟩
  simp only [polar,evenPt,oddPt,Prod.mk.injEq,true_and]
  constructor
  · rintro ⟨rfl,rfl,he,hs⟩
    refine ⟨⟨rfl,?_⟩,rfl,?_⟩
    · linear_combination he / 2
    · linear_combination hs
  · rintro ⟨⟨rfl,rfl⟩,rfl,rfl⟩
    exact ⟨rfl,rfl,by ring,by ring⟩

theorem row_properties (R : Form V) (L : Form (Witt V)) (z w v u : V) (a : ℂ) :
    L (evenPt R z w) (oddPt R z w) = row R L z w w ∧
    row R L z (-w) v = row R L z w v ∧
    row R L z w (v + a • u) = row R L z w v + a * row R L z w u ∧
    row R L z 0 v = L (basePt R z) (oddPt R z v) := by
  have he : evenPt R z w = basePt R z + (R w w / 2) • ((0,0,1) : Witt V) := by
    simp [evenPt,basePt]
    ring
  have ho : oddPt R z (v + a • u) = oddPt R z v + a • oddPt R z u := by
    simp [oddPt,add_comm]
  refine ⟨?_,?_,?_,?_⟩
  · rw [he,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply]
    rfl
  · simp [row]
  · simp only [row,ho,map_add,map_smul,smul_eq_mul]
    ring
  · simp [row]

/-- Eliminate one odd coordinate at a rank-one value of the row matrix. -/
theorem eliminate (a b u p q : ℂ) (ha : a ≠ 0) :
    a*u+p = 0 ∧ b*u+q = 0 ↔ u = -p/a ∧ a*q - b*p = 0 := by
  constructor
  · rintro ⟨h,k⟩
    exact ⟨(eq_div_iff ha).mpr (by linear_combination h),by linear_combination a*k - b*h⟩
  · rintro ⟨rfl,h⟩
    constructor
    · field_simp
      ring
    · field_simp
      linear_combination h

/-- The change of variables replacing the second row modulo the first
    by its three minors with the pivot column. -/
theorem row_change (a b : ℂ) (ha : a ≠ 0) (p q : Fin 3 → ℂ) :
    (fun i => ((a * q i - b * p i) + b * p i) / a) = q ∧
    (fun i => a * ((q i + b * p i) / a) - b * p i) = q ∧
    (∀ w : Fin 3 → ℂ, a * (∑ i, q i * w i) - b * (∑ i, p i * w i) =
      ∑ i, (a * q i - b * p i) * w i) := by
  refine ⟨?_,?_,?_⟩
  · funext i
    simp [ha]
  · funext i
    field_simp
    ring
  · intro w
    simp [Finset.mul_sum,← Finset.sum_sub_distrib,sub_mul,mul_assoc]

theorem plane_direction_rank [FiniteDimensional ℂ V] [Fintype I]
    (B : Form V) (A : I → Form V) (l : Dual ℂ V) (x : V)
    (n : ℕ) (hn : n = 5 ∨ n = 6) (hV : finrank ℂ V = n)
    (hI : Fintype.card I = 2*n-10) :
    let r := finrank ℂ (LinearMap.range (direction B A l x))
    let k := finrank ℂ (LinearMap.ker (direction B A l x))
    k ≥ 2 ∧ (r = 2 + Fintype.card I → k = 8 - n ∧ (n-2)+(k-1) = 5) ∧
    (n = 6 → r = 3 → k = 3) := by
  have h := (direction B A l x).finrank_range_add_finrank_ker
  have h' := direction_dim B A l x
  dsimp only
  omega

/-- In either example M is the semiample system and T the strict transform.
    The identity computes twice the coefficient of T after removing the
    pullback of the canonical class from the target. -/
theorem discrepancy {P : Type} [AddCommGroup P] (n : ℤ) (H E : P) :
    let M := (2:ℤ) • H - E
    let T := (2:ℤ) • H - (2:ℤ) • E
    let K := (n-10) • H + (2:ℤ) • E
    (2:ℤ) • K = (2*(n-8)) • M + (6-n) • T := by
  dsimp only
  module

theorem difference_accum (f : SeqInt) : difference (accum f) = f := by
  funext n
  cases n with
  | zero => simp [difference,accum]
  | succ n => simp [difference,accum,Finset.sum_range_succ]

theorem accum_difference (f : SeqInt) : accum (difference f) = f := by
  funext n
  induction n with
  | zero => simp [accum,difference]
  | succ n ih =>
    rw [accum,Finset.sum_range_succ]
    change accum (difference f) n + (f (n+1) - f n) = _
    rw [ih]
    ring

theorem differences_accum (n : ℕ) (f : SeqInt) :
    differences n (accum f) = accum (differences n f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [differences,difference_accum,differences,← ih,accum_difference]

theorem twice_three (d : ℕ) : 2 * monomials 3 d = ((d : ℤ)+2)*(d+1) := by
  have e : 2 * Fintype.card (Sym (Fin 3) d) = (d+2)*(d+1) := by
    rw [Sym.card_sym_eq_choose,Fintype.card_fin,show 3+d-1 = d+2 by omega,
      Nat.choose_symm_add,mul_comm,← Nat.add_one_mul_choose_eq (d+1) 1,Nat.choose_one_right]
  unfold monomials
  exact_mod_cast e

theorem even_two (n : ℕ) : evens 2 n = 2 * (n : ℤ) + 1 := by
  unfold evens monomials
  rw [Sym.card_sym_eq_choose,Fintype.card_fin,show 2+2*n-1 = 2*n+1 by omega,
    Nat.choose_succ_self_right]
  exact_mod_cast rfl

theorem even_three (n : ℕ) : evens 3 n = ((n : ℤ)+1)*(2*n+1) := by
  unfold evens
  apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
  rw [twice_three]
  push_cast
  ring

theorem odd_three (n : ℕ) : odds 3 n = ((n : ℤ)+1)*(2*n+3) := by
  unfold odds
  apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
  rw [twice_three]
  push_cast
  ring

theorem cancel_variables (n k : ℕ) (f : SeqInt) :
    differences (n+k) (adjoinVars k f) = differences n f := by
  induction k with
  | zero => rfl
  | succ k ih => rw [adjoinVars,← Nat.add_assoc,differences,difference_accum,ih]

theorem h_terminal : differences 6 (regularStratum 3) = hvec 1 3 0 := by
  rw [regularStratum,cancel_variables 3 3]
  funext n
  match n with
  | 0 | 1 | 2 => simp [differences,difference,hvec,even_three]
  | n+3 =>
    simp only [differences,difference,hvec,even_three]
    push_cast
    ring

theorem h_canonical : differences 6 (regularStratum 2) = hvec 1 1 0 := by
  rw [regularStratum,cancel_variables 2 4]
  funext n
  match n with
  | 0 | 1 | 2 => simp [differences,difference,hvec,even_two]
  | n+3 =>
    simp only [differences,difference,hvec,even_two]
    push_cast
    ring

theorem h_jump : differences 6 jumpStratum = hvec 1 4 1 := by
  rw [jumpStratum,cancel_variables 2 4]
  funext n
  match n with
  | 0 | 1 | 2 | 3 =>
    simp [differences,difference,hvec,Pi.sub_apply,shiftTwo,even_three,odd_three]
  | n+4 =>
    simp only [differences,difference,hvec,Pi.sub_apply,shiftTwo,even_three,odd_three]
    push_cast
    ring

theorem hilbert_samuel (n : ℕ) (h : 2 ≤ n) :
    differences 6 (accum (regularStratum 3)) n = 4 ∧
    differences 6 (accum (regularStratum 2)) n = 2 ∧
    differences 6 (accum jumpStratum) n = 6 := by
  rw [differences_accum,differences_accum,differences_accum,h_terminal,h_canonical,h_jump]
  have hv (a b c : ℤ) : accum (hvec a b c) n = a+b+c := by
    induction n,h using Nat.le_induction with
    | base => simp [accum,Finset.sum_range_succ,hvec]
    | succ d hd ih =>
      rw [accum,Finset.sum_range_succ]
      have he : hvec a b c (d+1) = 0 := by
        obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le hd
        rw [show 2+e+1 = e+3 by omega,hvec]
      rwa [he,add_zero]
  rw [hv,hv,hv]
  decide

theorem plucker_square {n : ℕ} (u v : Fin n → ℂ) :
    ∑ i, ∑ j, (u i * v j - u j * v i)^2 =
      2 * ((∑ i, (u i)^2)*(∑ i, (v i)^2) - (∑ i, u i*v i)^2) := by
  have e : ∀ i j, (u i * v j - u j * v i)^2 =
      (u i)^2 * (v j)^2 + (v i)^2 * (u j)^2 - 2 * ((u i * v i) * (u j * v j)) :=
    fun i j => by ring
  simp only [e,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Finset.sum_mul]
  ring

/-- Smoothness of the incidence equation at every projective direction
    forces the differential of its coefficient row to have full rank. -/
theorem transverse {X : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ V]
    (D : X →ₗ[ℂ] Dual ℂ V) (h : ∀ v : V, v ≠ 0 → ∃ x : X, D x v ≠ 0) :
    Function.Surjective D := by
  apply LinearMap.range_eq_top.mp
  apply Submodule.dualAnnihilator_eq_bot_iff.mp
  apply eq_bot_iff.mpr
  intro p hp
  obtain ⟨v,rfl⟩ := (evalEquiv ℂ V).surjective p
  by_cases hv : v = 0
  · simp [hv]
  obtain ⟨x,hx⟩ := h v hv
  exact (hx ((Submodule.mem_dualAnnihilator _).mp hp (D x) ⟨x,rfl⟩)).elim

theorem odd_relation {R : Type} [CommRing R] [IsDomain R] (σ : R →+* R) (f g : R)
    (hn : f ≠ 0) (hf : σ f = -f) : σ (f*g) = f*g ↔ σ g = -g := by
  rw [map_mul,hf,neg_mul,neg_eq_iff_eq_neg,← mul_neg]
  exact mul_right_inj' hn

open MvPolynomial in
theorem fixed_generators {J K : Type} (p : Poly J K) (hp : reflection J K p = p) :
    p ∈ fixedRing J K := by
  let A := fixedRing J K
  let σ := reflection J K
  have h₁ (j : J) : (X (Sum.inl j) : Poly J K) ∈ A :=
    Algebra.subset_adjoin (Or.inl ⟨j,rfl⟩)
  have h₂ (k l : K) : (X (Sum.inr k) * X (Sum.inr l) : Poly J K) ∈ A :=
    Algebra.subset_adjoin (Or.inr ⟨k,l,rfl⟩)
  have aux (f : Poly J K) : f + σ f ∈ A ∧ ∀ k, (f - σ f) * X (Sum.inr k) ∈ A := by
    induction f using MvPolynomial.induction_on with
    | C x =>
      have he : σ (C x) = C x := σ.commutes x
      rw [he,sub_self]
      exact ⟨A.add_mem (A.algebraMap_mem x) (A.algebraMap_mem x),fun _ => by simp⟩
    | add f g hf hg =>
      rw [map_add,add_add_add_comm]
      refine ⟨A.add_mem hf.1 hg.1,fun k => ?_⟩
      rw [add_sub_add_comm,add_mul]
      exact A.add_mem (hf.2 k) (hg.2 k)
    | mul_X f j hf =>
      rw [map_mul]
      cases j with
      | inl j =>
        have he : σ (X (.inl j)) = X (.inl j) := by simp [σ,reflection]
        rw [he,← add_mul,← sub_mul]
        refine ⟨A.mul_mem hf.1 (h₁ j),fun k => ?_⟩
        rw [mul_right_comm]
        exact A.mul_mem (hf.2 k) (h₁ j)
      | inr j =>
        have he : σ (X (.inr j)) = -X (.inr j) := by simp [σ,reflection]
        rw [he,mul_neg,← sub_eq_add_neg,sub_neg_eq_add,← sub_mul,← add_mul]
        exact ⟨hf.2 j,fun k => by rw [mul_assoc]; exact A.mul_mem hf.1 (h₂ j k)⟩
  have h := (aux p).1
  rw [show σ p = p from hp,← two_smul ℂ p] at h
  change p ∈ A.toSubmodule
  simpa only [inv_smul_smul₀ (show (2 : ℂ) ≠ 0 by norm_num)] using A.toSubmodule.smul_mem (2:ℂ)⁻¹ h

theorem contracts_iff [FiniteDimensional ℂ V] [Fintype I]
    (hd : 3 + Fintype.card I < finrank ℂ V)
    {B : Form V} {A : I → Form V} (hB : symmetric B) (hA : skewFamily A)
    {l : Dual ℂ V} {S : Tensor V} (hn : l (S l) = 1) :
    contracts B A S ↔ S = outer (S l) ∧ B (S l) (S l) = 0 := by
  constructor
  · rintro ⟨U,U',h,h',hne⟩
    have hs : S = outer (S l) := by
      by_contra hh
      exact hne ((off_center hB hA h hn hh).trans (off_center hB hA h' hn hh).symm)
    exact ⟨hs,((graph_center hB hA hn U).mp (hs ▸ h : Graph B A U (outer (S l)))).1⟩
  · rintro ⟨he,h₀⟩
    let x := S l
    let W := LinearMap.ker (direction B A l x)
    have hw : 1 < finrank ℂ W := by
      have h := direction_dim B A l x
      unfold W
      omega
    obtain ⟨v,hvn,hv'⟩ := exists_direction (by omega) B A l x
    have hv : v ∈ W := (direction_iff _ _ _ _ _).mpr hv'
    have build (w : V) (h : w ∈ W) (hnw : w ≠ 0) : Graph B A (plane x w) S := by
      have hs : S = outer x := he
      exact hs.symm ▸ (graph_center hB hA (show l x = 1 from hn) _).mpr ⟨h₀,w,h,hnw,rfl⟩
    by_contra no
    apply (not_le.mpr hw)
    apply finrank_le_one_iff.mpr
    refine ⟨⟨v,hv⟩,fun w => ?_⟩
    by_cases h : w.val = 0
    · exact ⟨0,Subtype.ext (by simpa using h.symm)⟩
    have eq : plane x w.val = plane x v := by
      by_contra hh
      exact no ⟨_,_,build _ w.property h,build _ hv hvn,hh⟩
    obtain ⟨c,_,hc⟩ := (plane_eq_direction (show l x = 1 from hn)
      ((direction_iff _ _ _ _ _).mp w.property).1 ((direction_iff _ _ _ _ _).mp hv).1 h).mp eq
    exact ⟨c,Subtype.ext hc.symm⟩

theorem base_inverse (R : Form V) (z : V) :
    (outer (basePt R z) headForm).1 = z := by
  change ((1 : ℂ) • basePt R z).1 = _
  rw [one_smul]
  rfl

theorem image_coordinates [FiniteDimensional ℂ V] [Fintype I]
    (hd : 1 + Fintype.card I < finrank ℂ V)
    {R : Form V} {A : I → Form (Witt V)} (hR : symmetric R) (hA : skewFamily A)
    (S : Tensor (Witt V)) :
    (contracts (splitForm R) A S ∧ headForm (S headForm) = 1) ↔
    ∃ z, S = outer (basePt R z) := by
  have d : 3 + Fintype.card I < finrank ℂ (Witt V) := by
    change 3 + Fintype.card I < finrank ℂ (V × ℂ × ℂ)
    rw [finrank_prod,finrank_prod,finrank_self]
    omega
  have hB : symmetric (splitForm R) := by
    intro x y
    change polar R y x = polar R x y
    rw [polar,polar,hR x.1 y.1]
    ring
  constructor
  · rintro ⟨hg,hn⟩
    obtain ⟨he,hq⟩ := (contracts_iff d hB hA hn).mp hg
    let x := S headForm
    have e : x = basePt R x.1 := by
      change polar R x x = 0 at hq
      change x.2.1 = 1 at hn
      rw [polar,hn] at hq
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · rfl
      · exact hn
      change x.2.2 = -(R x.1) x.1 / 2
      linear_combination hq / 2
    exact ⟨x.1,he.trans (congrArg outer e)⟩
  · rintro ⟨z,rfl⟩
    have e : outer (basePt R z) headForm = basePt R z := one_smul ℂ _
    have hn : headForm (outer (basePt R z) headForm) = 1 := by rw [e]; rfl
    refine ⟨(contracts_iff d hB hA hn).mpr ?_,hn⟩
    rw [e]
    refine ⟨rfl,?_⟩
    change polar R (basePt R z) (basePt R z) = 0
    simp [polar,basePt]
    ring

theorem model {n : ℕ} (hn : n = 5 ∨ n = 6) :
    Model n (2*n-10) (n-2) (8-n) (6-(n:ℤ)) (if n = 5 then 4 else 2) := by
  refine ⟨by omega,by omega,?_,?_,fun H E => discrepancy _ H E,?_⟩
  · intro W J _ _ _ _ hW hJ B A hB hA
    refine ⟨fun _ _ h => normalized h,lift_iff hB hA,fun _ _ _ h e a => off_center hB hA h e a,
      fun l S he => contracts_iff (by omega) hB hA he,
      fun l x U he => graph_center hB hA he U,?_,chart_iff (by omega) hB hA,
      fun _ _ _ _ _ h h' => sign_orbit h h'⟩
    intro l x
    simpa only [hJ] using plane_direction_rank B A l x n hn hW hJ
  · intro W J _ _ _ _ hW hJ R A hR hA
    exact ⟨image_coordinates (by omega) hR hA,base_inverse R⟩
  · intro d hd
    rcases hn with rfl|rfl
    · exact (hilbert_samuel d hd).1
    · exact (hilbert_samuel d hd).2.1

theorem two_contractions :
    Model 5 0 3 3 1 4 ∧ Model 6 2 4 2 0 2 ∧
    (∀ d, 2 ≤ d → differences 6 (accum jumpStratum) d = 6) ∧
    (∀ (n : ℕ) (u v : Fin n → ℂ),
      ∑ i, ∑ j, (u i * v j - u j * v i)^2 =
        2 * ((∑ i, (u i)^2)*(∑ i, (v i)^2) - (∑ i, u i*v i)^2)) ∧
    (∀ {W : Type} [AddCommGroup W] [Module ℂ W] (B : Form W), symmetric B →
      ∀ u v (l k : Dual ℂ W), k (gram B u v l) = B (wedge u v l) (wedge u v k)) ∧
    (∀ {W : Type} [AddCommGroup W] [Module ℂ W] (B : Form W) (u v : W)
      (a b c t : ℂ) (l : Dual ℂ W), frame u v → B u u = t*c → B u v = -(t*b) →
      B v v = t*a → l (mat u v a b c l) = 1 →
      quadric B u v = t^2*(a*c-b^2) ∧ gram B u v = t • mat u v a b c ∧
      (a*c-b^2 = 0 ↔ mat u v a b c = outer (mat u v a b c l))) ∧
    (∀ {W : Type} [AddCommGroup W] [Module ℂ W] (l : Dual ℂ W) (x u v : W),
      l x = 1 → l u = 0 → l v = 0 → u ≠ 0 →
      (plane x u = plane x v ↔ ∃ c : ℂ, c ≠ 0 ∧ u = c • v)) ∧
    (∀ {W : Type} [AddCommGroup W] [Module ℂ W] (R : Form W) (x y : Witt W),
      x.2.1 = 1 ∧ y.2.1 = 0 ∧ polar R x x = polar R y y ∧ polar R x y = 0 ↔
      x = evenPt R x.1 y.1 ∧ y = oddPt R x.1 y.1) ∧
    (∀ {W : Type} [AddCommGroup W] [Module ℂ W] (R : Form W) (L : Form (Witt W))
      (z w v u : W) (a : ℂ),
      L (evenPt R z w) (oddPt R z w) = row R L z w w ∧
      row R L z (-w) v = row R L z w v ∧
      row R L z w (v + a • u) = row R L z w v + a * row R L z w u ∧
      row R L z 0 v = L (basePt R z) (oddPt R z v)) ∧
    (∀ {W X : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      [AddCommGroup X] [Module ℂ X] (D : X →ₗ[ℂ] Dual ℂ W),
      (∀ v : W, v ≠ 0 → ∃ x : X, D x v ≠ 0) → Function.Surjective D) ∧
    (∀ {J K : Type} (p : Poly J K), reflection J K p = p → p ∈ fixedRing J K) ∧
    (∀ {R : Type} [CommRing R] [IsDomain R] (σ : R →+* R) (f g : R),
      f ≠ 0 → σ f = -f → (σ (f*g) = f*g ↔ σ g = -g)) := by
  refine ⟨model (n := 5) (.inl rfl),model (n := 6) (.inr rfl),
    fun d hd => (hilbert_samuel d hd).2.2,fun _ => plucker_square,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro W _ _ B hB
    exact plucker_contraction hB
  · intro W _ _ B u v a b c t l hu hv he hf hn
    exact strict_transform hu hv he hf hn
  · intro W _ _ l x u v
    exact plane_eq_direction
  · exact witt_chart
  · exact row_properties
  · intro W X _ _ _ _ _ D
    exact transverse D
  · exact fixed_generators
  · exact odd_relation

end
end OMA.S_mo_375897

open OMA.S_mo_375897

theorem OMA.solution : type_of% @OMA.S_mo_375897.main := by
  exact two_contractions
