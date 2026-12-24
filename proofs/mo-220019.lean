import OMAStatements.S_mo_220019

open OMA.S_mo_220019
namespace OMA_Helpers
variable {α : Type} [AddCommGroup α] {n : ℕ} {P : Picard α n} {g : ℤ}

lemma test (l : lattice P g) : finiteTest P g ↔
    ∀ D, pos P D → pos P (P.L-D) → bound g ≤ P.B D (P.L-D) := by
  refine ⟨fun h D u v => h _ ?_ D rfl u v, fun h _ _ D _ => h D⟩
  apply Fintype.mem_piFinset.mpr
  intro i
  have t := l.2.2.2 _ v i
  rw [map_sub, Pi.sub_apply, Pi.zero_apply] at t
  exact Finset.mem_Icc.mpr ⟨l.2.2.2 _ u i, sub_nonneg.mp t⟩

variable {k F : Type} [Field k] [Field F] [Algebra k F] {A : Sections k F α}

lemma curve (hg : 2 ≤ g) (f : curveFacts k F g) :
    wanted k F g ↔ ∀ c ∈ values k F g, bound g - 2 ≤ c := by
  unfold wanted bound at *
  constructor
  · rintro ⟨h, e | ⟨D,hd,he,hm⟩⟩ c hc
    · simp [e.2] at hc
    have := h.2 (show deg D ∈ degrees k F from ⟨D,hd.1,rfl⟩)
    have := hm.2 hc
    unfold value at *
    omega
  intro h
  obtain ⟨m,⟨D,hd,rfl⟩,hm⟩ := f.1
  unfold bound at hm
  have low : (g+3)/2 ∈ lowerBounds (degrees k F) := by
    rintro _ ⟨E,he,rfl⟩
    have := f.2.1 _ (show deg E ∈ degrees k F from ⟨E,he,rfl⟩)
    by_contra! hlt
    have := h _ ⟨E,⟨he,by omega⟩,rfl⟩
    unfold value at *
    omega
  have mem : deg D ∈ degrees k F := ⟨D,hd,rfl⟩
  have eq := le_antisymm hm (low mem)
  refine ⟨⟨eq ▸ mem,low⟩,?_⟩
  by_cases small : g ≤ 3
  · left
    refine ⟨small,Set.eq_empty_iff_forall_notMem.mpr ?_⟩
    rintro _ ⟨E,⟨a,b⟩,rfl⟩
    have := h _ ⟨E,⟨a,b⟩,rfl⟩
    unfold value at *
    omega
  have co : contributes g D := ⟨hd,by omega⟩
  have hv : value D ∈ values k F g := ⟨D,co,rfl⟩
  have := h _ hv
  unfold value at *
  exact Or.inr ⟨D,co,by omega,hv,fun c hc => by have := h c hc; omega⟩

lemma surface (hg : 2 ≤ g) (f : curveFacts k F g) (l : lattice P g)
    (s : sequences P A) (lift : lifting P A g) :
    wanted k F g ↔ finiteTest P g := by
  rw [curve hg f, test l]
  have ll := l.2.1
  constructor
  · intro h D u v
    obtain ⟨j,r,_,d,e,_⟩ := s D
    rw [(s (-D)).2.2.1 (by rw [map_neg]; have := u.1; omega)] at r
    rw [(s (D-P.L)).2.2.1 (by rw [← neg_sub, map_neg]; have := v.1; omega)] at e
    unfold pos at u v
    simp only [map_sub, LinearMap.sub_apply, l.1 D P.L] at v ⊢
    have := h _ ⟨A.r D,⟨by omega,by omega⟩,rfl⟩
    unfold value at *
    omega
  intro h c hc
  by_contra! hlt
  have hm := Int.csInf_mem (show (values k F g).Nonempty from ⟨c,hc⟩)
    (show BddBelow (values k F g) from ⟨0,f.2.2⟩)
  have least : IsLeast (values k F g) (sInf (values k F g)) :=
    ⟨hm,fun _ hu => csInf_le ⟨0,f.2.2⟩ hu⟩
  have small := lt_of_le_of_lt (least.2 hc) hlt
  obtain ⟨D,⟨a,b⟩,eq,j,t⟩ := lift _ least small
  have nn := f.2.2 _ hm
  obtain ⟨_,r,_,d,e,q⟩ := s D
  unfold value at eq
  have u : 0 < P.B P.L D := by omega
  have v : 0 < P.B P.L (P.L-D) := by rw [map_sub]; omega
  rw [(s (-D)).2.2.1 (by rw [map_neg]; omega)] at r
  rw [(s (D-P.L)).2.2.1 (by rw [← neg_sub, map_neg]; omega)] at e
  have w : 0 ≤ P.B (P.L-D) (P.L-D) := by
    simp only [map_sub, LinearMap.sub_apply, l.1 D P.L]
    omega
  have := h D ⟨u,by omega⟩ ⟨v,w⟩
  rw [map_sub,l.1 D P.L] at this
  omega

variable {z : α →+ ℤ}

def halfTest (P : Picard α n) (z : α →+ ℤ) (g : ℤ) : Prop :=
  ∀ D, z D = 1 → 0 ≤ P.B D D → 0 ≤ P.B (P.L-D) (P.L-D) →
    bound g ≤ P.B D (P.L-D)

lemma half (hg : 2 ≤ g) (l : lattice P g) (hf : heightFacts P z) (hz : z P.L = 2) :
    finiteTest P g ↔ halfTest P z g := by
  rw [test l]
  constructor
  · intro h D hd u v
    have q := hf.2 (D+D-P.L) (by rw [map_sub,map_add,hd,hz]; decide)
    have := l.2.1
    simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, l.1 D P.L] at q v
    apply h D ⟨by omega,u⟩
    unfold pos
    simp only [map_sub, LinearMap.sub_apply, l.1 D P.L]
    omega
  intro h D u v
  have := hf.1 _ u
  have t := hf.1 _ v
  rw [map_sub] at t
  exact h D (by omega) u.2 v.2

lemma short (l : lattice P g) (hz : z P.L = 2) :
    halfTest P z g ↔ shortTest P z := by
  have := l.2.1
  unfold halfTest bound shortTest
  constructor
  · rintro h x hx q ⟨D,e⟩
    have hd := congrArg z e
    rw [map_add,map_add] at hd
    have ex : x = D+D-P.L := by rw [← e]; abel
    subst x
    simp only [map_sub,map_add,LinearMap.sub_apply,LinearMap.add_apply,l.1 D P.L] at q ⊢
    by_contra! hle
    have a := le_abs_self (P.B P.L D + P.B P.L D - P.B P.L P.L)
    have b := neg_le_abs (P.B P.L D + P.B P.L D - P.B P.L P.L)
    have t := h D (by omega) (by omega) (by
      simp only [map_sub,LinearMap.sub_apply,l.1 D P.L]
      omega)
    rw [map_sub,l.1 D P.L] at t
    omega
  intro h D hd u v
  simp only [map_sub,LinearMap.sub_apply,l.1 D P.L] at v ⊢
  by_contra! bad
  have t := h (D+D-P.L) (by rw [map_sub,map_add,hd,hz]; decide) (by
    simp only [map_sub,map_add,LinearMap.sub_apply,LinearMap.add_apply,l.1 D P.L]
    omega) ⟨D,by abel⟩
  simp only [map_sub,map_add,LinearMap.sub_apply,LinearMap.add_apply,l.1 D P.L] at t
  rw [abs_eq_max_neg] at t
  omega

lemma expand (b u : Nodes) :
    norm2 (b+u) = norm2 b + norm2 u + 2 * dot b u := by
  unfold norm2 dot
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.add_apply]
  ring

lemma twice (u : Nodes) : norm2 (u+u) = 4 * norm2 u := by
  unfold norm2
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.add_apply]
  ring

variable {a : α →+ Nodes} {d : ℤ} {b : Nodes} {W : Finset Nodes}

lemma form (l : lattice P g) (m : marked P z a d b W)
    (D : α) (hd : z D = 1) (u : Nodes) (hu : a D = b+u) :
    P.B (D+D-P.L) (D+D-P.L) = -2 * norm2 u ∧
    P.B P.L (D+D-P.L) = -2 * dot b u := by
  obtain ⟨hz,ha,q,_⟩ := m
  have t := q (D+D-P.L)
  have r := q D
  have s := q P.L
  rw [map_sub z,map_add z,hd,hz,map_sub a,map_add a,ha,hu,
    show b+u+(b+u)-(b+b) = u+u by abel,twice] at t
  rw [hd,hu,expand] at r
  rw [hz,ha,twice] at s
  simp only [map_sub,map_add,LinearMap.sub_apply,LinearMap.add_apply,l.1 D P.L] at t ⊢
  constructor <;> linarith

lemma words (l : lattice P g) (m : marked P z a d b W) :
    shortTest P z ↔ ∀ u, parity (b+u) ∈ W → norm2 u ≤ 2 →
      g-1 < norm2 u + 2 * |dot b u| := by
  have := l.2.1
  constructor
  · intro h u hw hn
    obtain ⟨D,hd,hu⟩ := (m.2.2.2.1 _).mp hw
    obtain ⟨q,r⟩ := form l m D hd u hu
    have t := h (D+D-P.L) (by rw [map_sub,map_add,hd,m.1]; decide)
      (by omega) ⟨D,by abel⟩
    rw [q,r,abs_mul,abs_neg,abs_of_pos (by decide : (0:ℤ) < 2)] at t
    omega
  rintro h x hx hn ⟨D,e⟩
  have hd := congrArg z e
  rw [map_add,map_add,m.1] at hd
  have ex : x = D+D-P.L := by rw [← e]; abel
  subst x
  have hu : a D = b+(a D-b) := by abel
  obtain ⟨q,r⟩ := form l m D (by omega) _ hu
  have t := h (a D-b) ((m.2.2.2.1 _).mpr ⟨D,by omega,hu⟩) (by omega)
  rw [q,r,abs_mul,abs_neg,abs_of_pos (by decide : (0:ℤ) < 2)]
  omega

lemma weight (S J : Finset (Fin 16)) : norm2 (signs S J) = S.card := by
  calc
    _ = ∑ i ∈ S, (1 : ℤ) := by
      rw [norm2, ← Finset.sum_filter_of_ne (s := Finset.univ) (p := fun i => i ∈ S)
        (f := fun i => signs S J i ^ 2) (by intro i _ h; by_contra hn; simp [signs,hn] at h)]
      simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hj : i ∈ J <;> simp [signs,hi,hj]
    _ = _ := by simp

lemma code (hw : ∀ w ∈ W, parity w = w) :
    (∀ u, parity (b+u) ∈ W → norm2 u ≤ 2 →
      g-1 < norm2 u + 2 * |dot b u|) ↔ wordTest b W g := by
  constructor
  · intro h w mem hc J _
    have eq : parity (b + signs (delta b w) J) = w := by
      funext i
      have t := congrFun (hw w mem) i
      simp only [parity, Pi.add_apply, signs, delta, Finset.mem_filter,
        Finset.mem_univ, true_and] at t ⊢
      split_ifs <;> omega
    simpa only [weight] using h (signs (delta b w) J) (eq.symm ▸ mem)
      (by rw [weight]; omega)
  intro h u mem hn
  let S := delta b (parity (b+u))
  let J := S.filter fun i => u i = 1
  have eq : u = signs S J := by
    funext i
    have q : u i ^ 2 ≤ norm2 u :=
      Finset.single_le_sum (f := fun j => u j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have lo : -1 ≤ u i := by by_contra! e; nlinarith
    have hi : u i ≤ 1 := by by_contra! e; nlinarith
    simp only [signs,J,S,delta,Finset.mem_filter,
      Finset.mem_univ,true_and]
    simp only [parity,Pi.add_apply]
    split_ifs <;> omega
  rw [eq,weight] at hn ⊢
  exact h _ mem (by change S.card ≤ 2; omega) J (Finset.mem_powerset.mpr (Finset.filter_subset _ _))

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_220019.main := by
  constructor
  · intro k F _ _ _ α _ n P A g hg f l s lift
    exact surface hg f l s lift
  intro α _ n P g z hg l hf
  refine ⟨?_,?_,?_⟩
  · intro hz
    rw [test l]
    intro D u v
    have := hf.1 _ u
    have t := hf.1 _ v
    rw [map_sub] at t
    omega
  · intro hz
    exact (half hg l hf hz).trans (short l hz)
  · intro a d b W m
    exact (half hg l hf m.1).trans ((short l m.1).trans
      ((words l m).trans (code m.2.2.2.2)))
