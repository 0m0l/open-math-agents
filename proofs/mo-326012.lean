import OMAStatements.S_mo_326012

open Module Submodule OMA.S_mo_326012
namespace OMA_Helpers
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

lemma maximum (P : Submodule ℝ V → Prop) (h : P ⊥) :
    ∃ S, P S ∧ finrank ℝ S = sSup {d | ∃ T, P T ∧ finrank ℝ T = d} ∧
      ∀ T, P T → finrank ℝ T ≤ finrank ℝ S := by
  let s : Set ℕ := {d | ∃ T, P T ∧ finrank ℝ T = d}
  have hb : BddAbove s := by
    refine ⟨finrank ℝ V, ?_⟩
    rintro _ ⟨T, _, rfl⟩
    exact T.finrank_le
  obtain ⟨S, hs, he⟩ := Nat.sSup_mem (show s.Nonempty from ⟨_, ⊥, h, rfl⟩) hb
  exact ⟨S, hs, he, fun T ht => he.symm ▸ (le_csSup hb (show finrank ℝ T ∈ s from ⟨T, ht, rfl⟩))⟩

variable {b : LinearMap.BilinForm ℝ V} {A B W : Submodule ℝ V}

omit [FiniteDimensional ℝ V] in
lemma skew (alt : ∀ x, b x x = 0) (x y : V) : b x y = -b y x := by
  have h := alt (x+y)
  simp only [map_add, LinearMap.add_apply, alt] at h
  linarith

lemma selforth (nd : b.Nondegenerate) (a : IsLagrangian b A) : b.orthogonal A = A := by
  symm
  apply eq_of_le_of_finrank_le (show A ≤ b.orthogonal A from fun x hx y hy => a.1 y hy x hx)
  rw [b.finrank_orthogonal nd]
  have := a.2
  omega

lemma compl (w : IsLagrangian b W) (a : IsLagrangian b A) (d : Disjoint W A) :
    IsCompl W A := by
  refine ⟨d, codisjoint_iff.mpr (eq_top_of_finrank_eq ?_)⟩
  have e := finrank_sup_add_finrank_inf_eq W A
  rw [d.eq_bot, finrank_bot] at e
  have := w.2
  have := a.2
  omega

lemma avoid (nd : b.Nondegenerate) (ref : b.IsRefl) (a : IsLagrangian b A)
    (d : Disjoint W A) (lt : 2 * finrank ℝ W < finrank ℝ V) :
    ∃ x ∈ b.orthogonal W, x ∉ W ⊔ A := by
  by_contra! h
  have l : b.orthogonal W ≤ W ⊔ A := fun x hx => h x hx
  have z : b.orthogonal (W ⊔ A) = ⊥ := by
    apply eq_bot_iff.mpr
    rw [← d.eq_bot]
    apply le_inf
    · simpa only [b.orthogonal_orthogonal nd ref] using b.orthogonal_le l
    · simpa only [selforth nd a] using b.orthogonal_le (le_sup_right : A ≤ W ⊔ A)
  have f := b.finrank_orthogonal nd (W ⊔ A)
  rw [z, finrank_bot] at f
  have := finrank_sup_add_finrank_inf_eq W A
  have := a.2
  omega

omit [FiniteDimensional ℝ V] in
lemma extend_disj (d : Disjoint W A) {x : V} (hx : x ∉ W ⊔ A) :
    Disjoint (W ⊔ ℝ ∙ x) A := by
  rw [Submodule.disjoint_def]
  intro y hy ha
  obtain ⟨w, hw, u, hu, rfl⟩ := mem_sup.mp hy
  obtain ⟨c, rfl⟩ := mem_span_singleton.mp hu
  by_cases hc : c = 0
  · simp [hc] at ha ⊢
    exact Submodule.disjoint_def.mp d w hw ha
  exfalso
  apply hx
  apply (smul_mem_iff _ hc).mp
  exact mem_sup.mpr ⟨-w, W.neg_mem hw, _, ha, by abel⟩

lemma common (nd : b.Nondegenerate) (alt : ∀ x, b x x = 0)
    (a : IsLagrangian b A) (c : IsLagrangian b B) :
    ∃ W, IsLagrangian b W ∧ IsCompl W A ∧ IsCompl W B := by
  have ref : b.IsRefl := fun x y h => by rw [skew alt, h, neg_zero]
  obtain ⟨W, ⟨i,d,e⟩, _, m⟩ := maximum (fun W : Submodule ℝ V =>
    W ≤ b.orthogonal W ∧ Disjoint W A ∧ Disjoint W B) (by simp)
  suffices w : IsLagrangian b W from ⟨W,w,compl w a d,compl w c e⟩
  refine ⟨fun x hx y hy => i hy x hx, ?_⟩
  have f := finrank_mono i
  rw [b.finrank_orthogonal nd] at f
  by_contra ne
  have lt : 2 * finrank ℝ W < finrank ℝ V := by omega
  obtain ⟨x,hx,xa⟩ := avoid nd ref a d lt
  obtain ⟨y,hy,yb⟩ := avoid nd ref c e lt
  have both : ∃ z ∈ b.orthogonal W, z ∉ W ⊔ A ∧ z ∉ W ⊔ B := by
    by_cases xb : x ∈ W ⊔ B
    · by_cases ya : y ∈ W ⊔ A
      · exact ⟨x+y, add_mem hx hy, fun h => xa (by simpa using sub_mem h ya),
          fun h => yb (by simpa using sub_mem h xb)⟩
      exact ⟨y,hy,ya,yb⟩
    exact ⟨x,hx,xa,xb⟩
  obtain ⟨z,hz,za,zb⟩ := both
  have l : W < W ⊔ ℝ ∙ z := lt_of_le_not_ge le_sup_left fun h =>
    za ((show W ≤ W ⊔ A from le_sup_left) (h (mem_sup_right (mem_span_singleton_self z))))
  apply (finrank_lt_finrank_of_lt l).not_ge
  refine m _ ⟨?_, extend_disj d za, extend_disj e zb⟩
  intro u hu v hv
  obtain ⟨p,hp,r,hr,rfl⟩ := mem_sup.mp hu
  obtain ⟨q,hq,s,hs,rfl⟩ := mem_sup.mp hv
  obtain ⟨j,rfl⟩ := mem_span_singleton.mp hr
  obtain ⟨k,rfl⟩ := mem_span_singleton.mp hs
  simp [i hp q hq, hz q hq, ref _ _ (hz p hp), alt]

variable {f g : unitInterval → Submodule ℝ V}

lemma chartOpen (w : IsLagrangian b W) (p : IsLagrangianPath b f) :
    IsOpen {s | IsCompl W (f s)} := by
  apply isOpen_iff_mem_nhds.mpr
  intro t (ht : IsCompl W (f t))
  let P := (W.projection (f t) ht).toContinuousLinearMap
  let F := fun s => ContinuousLinearMap.id ℝ V - P.comp (f s).starProjection
  have hc : Continuous F := continuous_const.sub (continuous_const.clm_comp p.2)
  have hi : Function.Injective (F t) := by
    have e (x : V) : F t x = x := by
      change x - W.projection (f t) ht ((f t).starProjection x) = x
      rw [projection_apply_of_mem_right ht ((f t).starProjection_apply_mem x), sub_zero]
    exact fun x y h => by simpa only [e] using h
  apply Filter.mem_of_superset ((ContinuousLinearMap.isOpen_injective.preimage hc).mem_nhds hi)
  intro s (hs : Function.Injective (F s))
  apply compl w (p.1 s)
  rw [Submodule.disjoint_def]
  intro x hx hy
  apply hs
  rw [map_zero]
  change x - W.projection (f t) ht ((f s).starProjection x) = 0
  rw [starProjection_eq_self_iff.mpr hy, projection_apply_of_mem_left ht hx, sub_self]

lemma subdivision (nd : b.Nondegenerate) (alt : ∀ x, b x x = 0)
    (p : IsLagrangianPath b f) (q : IsLagrangianPath b g) :
    ∃ D, IsChartSubdivision b f g D := by
  let C := fun W : {W // IsLagrangian b W} =>
    {s | IsCompl W.val (f s)} ∩ {s | IsCompl W.val (g s)}
  have co : ∀ W, IsOpen (C W) := fun W => (chartOpen W.property p).inter (chartOpen W.property q)
  have cov : Set.univ ⊆ ⋃ W, C W := by
    intro s _
    obtain ⟨W,w,h,k⟩ := common nd alt (p.1 s) (q.1 s)
    exact Set.mem_iUnion.mpr ⟨⟨W,w⟩,h,k⟩
  obtain ⟨t,t0,mt,⟨N,hN⟩,hs⟩ := exists_monotone_Icc_subset_open_cover_unitInterval co cov
  choose U hu using hs
  exact ⟨⟨N,t,fun j => (U j).val⟩, t0, hN N le_rfl, fun j _ =>
    ⟨mt (Nat.le_succ j), (U j).property, fun _ l r => hu j ⟨l,r⟩⟩⟩

def Pos (Q : LinearMap.BilinForm ℝ V) (A P : Submodule ℝ V) :=
  P ≤ A ∧ ∀ x ∈ P, x ≠ 0 → 0 < Q x x

variable {Q : LinearMap.BilinForm ℝ V} {P N : Submodule ℝ V}

lemma nonpos (sym : ∀ x ∈ A, ∀ y ∈ A, Q x y = Q y x)
    (p : Pos Q A P) (m : ∀ T, Pos Q A T → finrank ℝ T ≤ finrank ℝ P)
    {x : V} (hx : x ∈ A) (ho : x ∈ Q.orthogonal P) : Q x x ≤ 0 := by
  by_contra! h
  have l : P < P ⊔ ℝ ∙ x := lt_of_le_not_ge le_sup_left fun he =>
    h.ne' (ho x (he (mem_sup_right (mem_span_singleton_self x))))
  apply (finrank_lt_finrank_of_lt l).not_ge
  refine m _ ⟨sup_le p.1 (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx)), ?_⟩
  intro y hy ne
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup.mp hy
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp hv
  have e : Q (u + c • x) (u + c • x) = Q u u + c^2 * Q x x := by
    simp [sym x hx u (p.1 hu), ho u hu]
    ring
  rw [e]
  by_cases z : u = 0
  · have hc : c ≠ 0 := fun hc => ne (by simp [hc,z])
    simp only [z, map_zero, zero_add]
    exact mul_pos (sq_pos_of_ne_zero hc) h
  exact add_pos_of_pos_of_nonneg (p.2 u hu z) (by positivity)

lemma dimSup (d : Disjoint P N) :
    finrank ℝ (P ⊔ N : Submodule ℝ V) = finrank ℝ P + finrank ℝ N := by
  have e := finrank_sup_add_finrank_inf_eq P N
  rw [d.eq_bot, finrank_bot, add_zero] at e
  exact e

lemma inertia (sym : ∀ x ∈ A, ∀ y ∈ A, Q x y = Q y x)
    (rad : ∀ x ∈ A, (∀ y ∈ A, Q y x = 0) ↔ x ∈ B)
    (p : Pos Q A P) (m : ∀ T, Pos Q A T → finrank ℝ T ≤ finrank ℝ P)
    (n : Pos (-Q) A N) (r : ∀ T, Pos (-Q) A T → finrank ℝ T ≤ finrank ℝ N) :
    finrank ℝ P + finrank ℝ N + finrank ℝ (A ⊓ B : Submodule ℝ V) = finrank ℝ A := by
  have neg (x) (hx : x ∈ N) (ne : x ≠ 0) : Q x x < 0 := by simpa using n.2 x hx ne
  have d : Disjoint P N := Submodule.disjoint_def.mpr fun x hx hy =>
    by by_contra ne; exact (neg x hy ne).not_ge (p.2 x hx ne).le
  let D := P ⊔ N
  let K := A ⊓ Q.orthogonal D
  have da : D ≤ A := sup_le p.1 n.1
  have ka : K ≤ A := inf_le_left
  have dk : Disjoint D K := by
    apply Submodule.disjoint_def.mpr
    intro x hx hk
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup.mp hx
    have e := hk.2 u (mem_sup_left hu)
    have f := hk.2 v (mem_sup_right hv)
    rw [map_add, sym u (p.1 hu) v (n.1 hv)] at e
    rw [map_add] at f
    have eq : Q u u = Q v v := by linarith
    have vn : Q v v ≤ 0 := by
      by_cases z : v = 0
      · simp [z]
      exact (neg v hv z).le
    have uz : u = 0 := by
      by_contra ne
      linarith [p.2 u hu ne]
    have vz : v = 0 := by
      by_contra ne
      simp [uz] at eq
      linarith [neg v hv ne]
    simp [uz,vz]
  have dec : D ⊔ K = A := by
    apply eq_of_le_of_finrank_le (sup_le da ka)
    rw [dimSup dk]
    have f := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := Q) D
    have g := finrank_sup_add_finrank_inf_eq A (Q.orthogonal D)
    have l := (A ⊔ Q.orthogonal D : Submodule ℝ V).finrank_le
    unfold K
    omega
  have zero (x) (hx : x ∈ K) : Q x x = 0 := by
    apply le_antisymm (nonpos sym p m (ka hx) (fun y hy => hx.2 y (mem_sup_left hy)))
    have sy : ∀ x ∈ A, ∀ y ∈ A, (-Q) x y = (-Q) y x := by
      intro u hu v hv
      simp [sym u hu v hv]
    have ho : x ∈ (-Q).orthogonal N := by
      intro y hy
      simp [hx.2 y (mem_sup_right hy)]
    simpa using nonpos sy n r (ka hx) ho
  have ke : K = A ⊓ B := by
    ext x
    constructor
    · intro hx
      refine ⟨ka hx, (rad x (ka hx)).mp ?_⟩
      intro y hy
      obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup.mp (dec.symm ▸ hy : y ∈ D ⊔ K)
      have e := zero (x+v) (K.add_mem hx hv)
      simp only [map_add, LinearMap.add_apply, zero x hx, zero v hv,
        sym x (ka hx) v (ka hv)] at e
      rw [map_add, LinearMap.add_apply, hx.2 u hu]
      linarith
    · intro hx
      exact ⟨hx.1, fun y hy => (rad x hx.1).mpr hx.2 y (da hy)⟩
  rw [← ke, ← dimSup d, ← dimSup dk, dec]

lemma indices (nd : b.Nondegenerate) (alt : ∀ x, b x x = 0)
    (w : IsLagrangian b W) (a : IsLagrangian b A) (c : IsLagrangian b B)
    (wa : IsCompl W A) (wb : IsCompl W B) :
    chartPosIndex b W A B + chartNegIndex b W A B +
      finrank ℝ (A ⊓ B : Submodule ℝ V) = finrank ℝ A := by
  let F := B.projection W wb.symm
  let Q : LinearMap.BilinForm ℝ V := LinearMap.comp b F
  have fb (x) : F x ∈ B := (B.projectionOnto W wb.symm x).property
  have fw (x) : F x - x ∈ W := by
    simpa using W.neg_mem (sub_projection_mem wb.symm x)
  have sym : ∀ x ∈ A, ∀ y ∈ A, Q x y = Q y x := by
    intro x hx y hy
    have e := w.1 _ (fw x) _ (fw y)
    simp only [map_sub, LinearMap.sub_apply, c.1 _ (fb x) _ (fb y), a.1 x hx y hy,
      skew alt x (F y)] at e
    change b (F x) y = b (F y) x
    linarith
  have rad : ∀ x ∈ A, (∀ y ∈ A, Q y x = 0) ↔ x ∈ B := by
    intro x hx
    constructor
    · intro h
      have ha : F x ∈ b.orthogonal A := by
        intro y hy
        rw [skew alt]
        change -Q x y = 0
        rw [sym x hx y hy, h y hy, neg_zero]
      rw [selforth nd a] at ha
      have e := Submodule.disjoint_def.mp wa.disjoint _ (fw x) (A.sub_mem ha hx)
      exact sub_eq_zero.mp e ▸ fb x
    · exact fun h y _ => c.1 _ (fb y) x h
  have unique (x y : V) (hy : y ∈ B) (h : y - x ∈ W) : y = F x := by
    have e := projection_apply_of_mem_right wb.symm h
    rw [map_sub, projection_apply_of_mem_left wb.symm hy] at e
    exact sub_eq_zero.mp e
  obtain ⟨P,p,hp,m⟩ := maximum (Pos Q A) (by simp [Pos])
  obtain ⟨N,n,hn,r⟩ := maximum (Pos (-Q) A) (by simp [Pos])
  have ep : finrank ℝ P = chartPosIndex b W A B := by
    rw [hp, chartPosIndex]
    congr 1
    ext d
    constructor
    · rintro ⟨S,⟨hs,h⟩,e⟩
      exact ⟨S,hs,e,fun x hx ne y hy hw => by rw [unique x y hy hw]; exact h x hx ne⟩
    · rintro ⟨S,hs,e,h⟩
      exact ⟨S,⟨hs,fun x hx ne => h x hx ne _ (fb x) (fw x)⟩,e⟩
  have en : finrank ℝ N = chartNegIndex b W A B := by
    rw [hn, chartNegIndex]
    congr 1
    ext d
    constructor
    · rintro ⟨S,⟨hs,h⟩,e⟩
      refine ⟨S,hs,e,fun x hx ne y hy hw => ?_⟩
      rw [unique x y hy hw]
      change Q x x < 0
      simpa using h x hx ne
    · rintro ⟨S,hs,e,h⟩
      refine ⟨S,⟨hs,fun x hx ne => ?_⟩,e⟩
      change 0 < -b (F x) x
      exact neg_pos.mpr (h x hx ne _ (fb x) (fw x))
  rw [← ep, ← en]
  exact inertia sym rad p m n r

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_326012.main := by
  intro n V _ _ _ dim b alt sep f g p q start stop
  have nd : b.Nondegenerate := LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft sep
  refine ⟨subdivision nd alt p q, ?_⟩
  intro D h
  let R (s : unitInterval) : ℝ := finrank ℝ (f s ⊓ g s : Submodule ℝ V)
  let M (j : ℕ) (s : unitInterval) : ℤ := chartNegIndex b (D.W j) (f s) (g s)
  have size (s) : finrank ℝ (f s) = n := by
    have := (p.1 s).2
    omega
  have sig (j) (hj : j < D.N) (s) (l : D.t j ≤ s) (r : s ≤ D.t (j+1)) :
      (chartSignature b (D.W j) (f s) (g s) : ℝ) = n - R s - 2 * (M j s : ℝ) := by
    obtain ⟨_,w,u⟩ := h.2.2 j hj
    have e := indices nd alt w (p.1 s) (q.1 s) (u s l r).1 (u s l r).2
    rw [size] at e
    unfold chartSignature R M
    have z := congrArg (Nat.cast : ℕ → ℝ) e
    push_cast at z ⊢
    linarith
  let k (j) := M j (D.t (j+1)) - M j (D.t j)
  refine ⟨∑ j ∈ Finset.range D.N, k j, ?_⟩
  have e : chartMaslov b f g D =
      ∑ j ∈ Finset.range D.N, ((R (D.t j) - R (D.t (j+1))) / 2 - (k j : ℝ)) := by
    apply Finset.sum_congr rfl
    intro j hj
    have l := Finset.mem_range.mp hj
    have u := (h.2.2 j l).1
    rw [sig j l _ u le_rfl, sig j l _ le_rfl u]
    unfold k
    push_cast
    ring
  have a : R (D.t 0) = n := by
    unfold R
    rw [h.1, ← start, inf_idem, size]
  have z : R (D.t D.N) = 0 := by
    unfold R
    rw [h.2.1, stop.disjoint.eq_bot, finrank_bot, Nat.cast_zero]
  rw [e, Finset.sum_sub_distrib, ← Finset.sum_div,
    Finset.sum_range_sub' (fun j => R (D.t j)), a, z, Int.cast_sum]
  ring
