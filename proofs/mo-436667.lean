import OMAStatements.S_mo_436667

noncomputable section
namespace Twist

open Manifold OMA.S_mo_436667
open scoped ContDiff Topology unitInterval

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}

abbrev LP (x : X) := Path x x

def push (f : X → Y) (hf : Continuous f) (he : f x = y) (p : LP x) : LP y :=
  (p.map hf).cast he.symm he.symm

lemma push_at (f : X → Y) (hf : Continuous f) (he : f x = y) (p : LP x) (t : I) :
    push f hf he p t = f (p t) := rfl

lemma push_trans (f : X → Y) (hf : Continuous f) (he : f x = y) (p q : LP x) :
    push f hf he (p.trans q) = (push f hf he p).trans (push f hf he q) := by
  ext t
  simp only [push_at, Path.trans_apply]
  split <;> rfl

lemma push_hom (f : X → Y) (hf : Continuous f) (he : f x = y) {p q : LP x}
    (h : p.Homotopic q) : (push f hf he p).Homotopic (push f hf he q) :=
  (h.map ⟨f, hf⟩).pathCast he.symm he.symm

lemma lpHom {p q : LP x} (F : I × I → X) (hc : Continuous F)
    (h0 : ∀ t, F (0,t) = p t) (h1 : ∀ t, F (1,t) = q t)
    (ha : ∀ t, F (t,0) = x) (hb : ∀ t, F (t,1) = x) : p.Homotopic q := by
  refine ⟨⟨⟨⟨F, hc⟩, h0, h1⟩, ?_⟩⟩
  rintro t s (rfl|hs)
  · exact (ha t).trans p.source.symm
  · rw [Set.mem_singleton_iff] at hs
    subst s
    exact (hb t).trans p.target.symm

lemma lp_eq {p q : LP x} : p.Homotopic q ↔ Joined p q := by
  constructor
  · rintro ⟨H⟩
    exact ⟨⟨⟨H.eval, Path.continuous_uncurry_iff.mp H.continuous⟩,
      H.eval_zero, H.eval_one⟩⟩
  · rintro ⟨H⟩
    apply lpHom (fun z ↦ H z.1 z.2) (Path.continuous_uncurry_iff.mpr H.continuous)
    all_goals simp

lemma diag_square (m : X → X → X) (hm : Continuous (Function.uncurry m))
    (he : m x x = x) (hl : ∀ p : LP x, (push (m x) (by
      exact hm.comp (continuous_const.prodMk continuous_id)) he p).Homotopic p)
    (hr : ∀ p : LP x, (push (fun t ↦ m t x) (by
      exact hm.comp (continuous_id.prodMk continuous_const)) he p).Homotopic p)
    (p : LP x) :
    (push (fun t ↦ m t t) (hm.comp (continuous_id.prodMk continuous_id)) he p).Homotopic
      (p.trans p) := by
  apply Path.Homotopic.trans _ ((hr p).hcomp (hl p))
  obtain ⟨H⟩ := (Path.Homotopic.trans_refl p).symm
  obtain ⟨G⟩ := (Path.Homotopic.refl_trans p).symm
  apply lpHom (fun z ↦ m (H z) (G z)) (hm.comp (H.continuous.prodMk G.continuous))
  · intro t
    simp; rfl
  · intro t
    rw [show H (1,t) = _ from (show H (1,t) = (p.trans (Path.refl x)) t from H.map_one_left t),
      show G (1,t) = (Path.refl x |>.trans p) t from G.map_one_left t]
    simp only [Path.trans_apply]
    split <;> rfl
  · simp [he]
  · simp [he]

def dbl (p : LP x) : LP x := p.trans p

lemma dbl_cont : Continuous (dbl (x := x)) := continuous_id.path_trans continuous_id

lemma dbl_e : dbl (Path.refl x) = Path.refl x := Path.refl_trans_refl

def line : Path (0 : I) 1 := ⟨.id I, rfl, rfl⟩

lemma rep_hom (p : LP (Path.refl x)) (a : Path (0 : I) 1)
    (q : LP (Path.refl x)) (hq : ∀ t u, q t u = p t (a u))
    (ha : a.Homotopic line) : q.Homotopic p := by
  obtain ⟨H⟩ := ha
  apply lpHom (fun z ↦ (⟨⟨fun u ↦ p z.2 (H (z.1, u)), by fun_prop⟩,
    by simp, by simp⟩ : LP x))
  · apply Path.continuous_uncurry_iff.mp
    change Continuous fun z : (I × I) × I ↦ p z.1.2 (H (z.1.1, z.2))
    fun_prop
  · intro t
    ext u
    simp [hq]
  · intro t
    ext u
    exact congrArg (p t) (show H (1,u) = u from H.map_one_left u)
  all_goals intro t; ext u; simp

lemma dbl_hom (p : LP (Path.refl x)) :
    (push dbl dbl_cont dbl_e p).Homotopic (dbl p) := by
  apply diag_square Path.trans Path.continuous_trans dbl_e
  · intro a
    apply rep_hom a _ _ _ (Path.Homotopic.refl_trans line)
    intro t u
    change ((Path.refl x).trans (a t)) u = _
    simp only [Path.trans_apply]
    split <;> first | rfl | simp
  · intro a
    apply rep_hom a _ _ _ (Path.Homotopic.trans_refl line)
    intro t u
    change ((a t).trans (Path.refl x)) u = _
    simp only [Path.trans_apply]
    split <;> first | rfl | simp

abbrev MSpace (x : X) :=
  {q : LP x × C(I, LP x) // q.2 0 = Path.refl x ∧ q.2 1 = dbl q.1}

def mBase (x : X) : MSpace x :=
  ⟨(Path.refl x, .const I (Path.refl x)), rfl, dbl_e.symm⟩

def rim (a : LP (Path.refl x)) : MSpace x :=
  ⟨(Path.refl x, a.toContinuousMap), a.source, a.target.trans dbl_e.symm⟩

lemma rim_cont : Continuous (rim (x := x)) := by
  unfold rim
  exact (continuous_const.prodMk continuous_induced_dom).subtype_mk _

def cut (t : ℝ) : I := Set.projIcc 0 1 zero_le_one t

lemma cut_c : Continuous cut := continuous_projIcc (h := zero_le_one)

lemma cut_val (t : I) : cut t = t := Set.projIcc_val _ _

lemma cut_lo {r : ℝ} (h : r ≤ 0) : cut r = 0 := Set.projIcc_of_le_left zero_le_one h

lemma cut_hi {r : ℝ} (h : 1 ≤ r) : cut r = 1 := Set.projIcc_of_right_le zero_le_one h

lemma rim_reduction (p : LP (mBase x))
    (h : (push (fun a : MSpace x ↦ a.val.1)
      (continuous_subtype_val.fst) (x := mBase x) (y := Path.refl x) rfl p).Homotopic
        (Path.refl _)) :
    ∃ q : LP (Path.refl (Path.refl x)), p.Homotopic (push rim rim_cont rfl q) := by
  obtain ⟨H⟩ := h
  have h0 (t : I) : H (0,t) = (p t).val.1 := H.map_zero_left t
  have h1 (t : I) : H (1,t) = Path.refl x := H.map_one_left t
  let F (z : I × I) (u : I) :=
    if (u : ℝ) * (1 + z.1) ≤ 1 then (p z.2).val.2 (cut (u * (1 + (z.1 : ℝ))))
    else dbl (H (cut (u * (1 + (z.1 : ℝ)) - 1), z.2))
  have hc : Continuous (Function.uncurry F) := by
    unfold Function.uncurry F
    refine continuous_if_le (by fun_prop) continuous_const ?_ ?_ ?_
    · exact (Continuous.eval (by fun_prop) (cut_c.comp (by fun_prop))).continuousOn
    · exact (dbl_cont.comp (H.continuous.comp
        ((cut_c.comp (by fun_prop)).prodMk (by fun_prop)))).continuousOn
    · intro z hz
      simp only [hz, sub_self, cut_hi le_rfl, cut_lo le_rfl, h0]
      exact (p z.1.2).property.2
  have hF (z : I × I) : F z 0 = Path.refl x ∧ F z 1 = dbl (H z) := by
    constructor
    · simpa [F, cut_lo le_rfl] using (p z.2).property.1
    · simp only [F, show ((1 : I) : ℝ) = 1 from rfl, one_mul, add_sub_cancel_left, cut_val]
      split
      · have hz : z.1 = 0 := Subtype.ext (le_antisymm (by change (z.1 : ℝ) ≤ 0; linarith) z.1.property.1)
        rw [hz, show ((0 : I) : ℝ) = 0 from rfl, add_zero, cut_hi le_rfl, (p z.2).property.2]
        exact congrArg dbl ((h0 z.2).symm.trans
          (congrArg H (Prod.ext hz.symm rfl)))
      · rfl
  let A (z : I × I) : MSpace x :=
    ⟨(H z, ⟨F z, hc.comp (continuous_const.prodMk continuous_id)⟩), hF z⟩
  have ca : Continuous A :=
    (H.continuous.prodMk (ContinuousMap.curry ⟨_, hc⟩).continuous).subtype_mk _
  have ae (s t : I) (ht : t = 0 ∨ t = 1) : A (s,t) = mBase x := by
    have he : ∀ r, H (r,t) = Path.refl x := by rcases ht with rfl|rfl <;> simp
    have hp : p t = mBase x := by rcases ht with rfl|rfl <;> simp
    apply Subtype.ext
    refine Prod.ext (he s) ?_
    ext u : 1
    change F (s,t) u = Path.refl x
    unfold F
    split
    · rw [hp]; rfl
    · exact (congrArg dbl (he _)).trans dbl_e
  let Q (t : I) : LP (Path.refl x) :=
    ⟨(A (1,t)).val.2, (hF _).1, (hF _).2.trans ((congrArg dbl (h1 t)).trans dbl_e)⟩
  have qe (t : I) (ht : t = 0 ∨ t = 1) : Q t = Path.refl _ := by
    apply Path.ext
    funext u
    change (A (1,t)).val.2 u = _
    rw [ae _ _ ht]
    rfl
  let q : LP (Path.refl (Path.refl x)) :=
    ⟨⟨Q, continuous_induced_rng.mpr (ca.subtype_val.snd.comp
      (continuous_const.prodMk continuous_id))⟩, qe 0 (.inl rfl), qe 1 (.inr rfl)⟩
  refine ⟨q, lpHom A ca ?_ ?_ (fun t ↦ ae t 0 (.inl rfl)) (fun t ↦ ae t 1 (.inr rfl))⟩
  · intro t
    apply Subtype.ext
    refine Prod.ext (h0 t) ?_
    ext u : 1
    change F (0,t) u = _
    simp [F, cut_val, u.property.2]
  · intro t
    exact Subtype.ext (Prod.ext (h1 t) rfl)

def lpmul (p q : LP (Path.refl x)) : LP (Path.refl x) :=
  ⟨⟨fun t ↦ (p t).trans (q t), by fun_prop⟩, by simp, by simp⟩

lemma lpmul_cont : Continuous (Function.uncurry (lpmul (x := x))) := by
  apply Path.continuous_uncurry_iff.mp
  change Continuous fun z : (LP (Path.refl x) × LP (Path.refl x)) × I ↦
    (z.1.1 z.2).trans (z.1.2 z.2)
  fun_prop

lemma lpmul_e : lpmul (Path.refl (Path.refl x)) (Path.refl (Path.refl x)) = Path.refl _ := by
  apply Path.ext
  funext _
  exact dbl_e

lemma rep3_hom (p : LP (Path.refl (Path.refl x))) (a : Path (0 : I) 1)
    (q : LP (Path.refl (Path.refl x))) (hq : ∀ t u v, q t u v = p t u (a v))
    (ha : a.Homotopic line) : q.Homotopic p := by
  obtain ⟨H⟩ := ha
  let F (z : I × I) (u : I) : LP x := ⟨⟨fun v ↦ p z.2 u (H (z.1, v)), by fun_prop⟩,
    by simp, by simp⟩
  have hf : Continuous (Function.uncurry F) := by
    apply Path.continuous_uncurry_iff.mp
    change Continuous fun z : ((I × I) × I) × I ↦ p z.1.1.2 z.1.2 (H (z.1.1.1, z.2))
    fun_prop
  apply lpHom (fun z ↦ (⟨⟨F z, hf.comp (continuous_const.prodMk continuous_id)⟩,
    by ext; simp [F], by ext; simp [F]⟩ : LP (Path.refl x))) (Path.continuous_uncurry_iff.mp hf)
  · intro t
    ext u v
    simp [F,hq]
  · intro t
    ext u v
    exact congrArg (p t u) (show H (1,v) = v from H.map_one_left v)
  all_goals intro t; ext; simp [F]

lemma rim_null (q : LP (Path.refl (Path.refl x))) :
    (dbl (push rim rim_cont rfl q)).Homotopic (Path.refl _) := by
  let q' := push (fun t ↦ lpmul t t) (lpmul_cont.comp (continuous_id.prodMk continuous_id))
    lpmul_e q
  have hq : q'.Homotopic (dbl q) := by
    apply diag_square lpmul lpmul_cont lpmul_e
    · intro a
      apply rep3_hom a _ _ _ (Path.Homotopic.refl_trans line)
      intro t u v
      change ((Path.refl x).trans (a t u)) v = _
      simp only [Path.trans_apply]
      split <;> first | rfl | simp
    · intro a
      apply rep3_hom a _ _ _ (Path.Homotopic.trans_refl line)
      intro t u v
      change ((a t u).trans (Path.refl x)) v = _
      simp only [Path.trans_apply]
      split <;> first | rfl | simp
  have hm := push_hom rim rim_cont rfl hq.symm
  apply Path.Homotopic.trans (p₁ := push rim rim_cont rfl q')
  · have hh : dbl (push rim rim_cont rfl q) = push rim rim_cont rfl (dbl q) :=
      (push_trans rim rim_cont rfl q q).symm
    rw [hh]
    exact hm
  let F (z : I × I) : MSpace x :=
    ⟨(q z.2 (unitInterval.symm z.1),
      ⟨fun u ↦ dbl (q z.2 (unitInterval.symm z.1 * u)),
        dbl_cont.comp (by fun_prop)⟩), by simp [dbl_e], by simp⟩
  apply lpHom F
  · apply Continuous.subtype_mk
    apply Continuous.prodMk
    · fun_prop
    · apply ContinuousMap.continuous_of_continuous_uncurry
      change Continuous fun z : (I × I) × I ↦ dbl (q z.1.2 (unitInterval.symm z.1.1 * z.2))
      exact dbl_cont.comp (by fun_prop)
  · intro t
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · change q t (unitInterval.symm 0) = Path.refl x
      simp
    · ext u : 1
      change dbl (q t (unitInterval.symm 0 * u)) = dbl (q t u)
      simp
  · intro t
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · change q t (unitInterval.symm 1) = Path.refl x
      simp
    · ext u : 1
      change dbl (q t (unitInterval.symm 1 * u)) = Path.refl x
      simp [dbl_e]
  all_goals
    intro t
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · simp [F, rim]
    · ext u : 1
      simp [F, rim, dbl_e]

lemma moore_four (p : LP (mBase x)) :
    (dbl (dbl p)).Homotopic (Path.refl _) := by
  let f (a : MSpace x) := a.val.1
  have hc : Continuous f := continuous_subtype_val.fst
  let r := push f hc (show f (mBase x) = Path.refl x from rfl) p
  have e : push f hc (show f (mBase x) = Path.refl x from rfl) (dbl p) = dbl r :=
    push_trans _ _ _ _ _
  have hn : (push dbl dbl_cont dbl_e r).Homotopic (Path.refl _) := by
    apply Path.Homotopic.symm
    apply lpHom (fun z ↦ (p z.2).val.2 z.1) (by fun_prop)
    · exact fun t ↦ (p t).property.1
    · exact fun t ↦ (p t).property.2
    all_goals intro t; first | rw [p.source]; rfl | rw [p.target]; rfl
  obtain ⟨q,hq⟩ := rim_reduction (dbl p)
    (e.symm ▸ (dbl_hom r).symm.trans hn)
  exact (hq.hcomp hq).trans (rim_null q)

end Twist
end


noncomputable section
namespace Twist

open Manifold OMA.S_mo_436667
open scoped ContDiff Topology unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {x : X} {y : Y}

def Ht (f g : X → Y) : Prop :=
  ∃ H : I × X → Y, Continuous H ∧ (∀ a, H (0,a) = f a) ∧ (∀ a, H (1,a) = g a)

lemma Ht.bundle {f g : C(X,Y)} : Ht f g ↔ f.Homotopic g := by
  constructor
  · rintro ⟨H,h,e,d⟩
    exact ⟨⟨⟨H,h⟩,e,d⟩⟩
  · rintro ⟨H⟩
    exact ⟨H,H.continuous,H.map_zero_left,H.map_one_left⟩

variable {f g h : X → Y}

lemma Ht.left (p : Ht f g) : Continuous f := by
  obtain ⟨H,hH,e,-⟩ := p
  exact (hH.comp (continuous_const.prodMk continuous_id)).congr e

lemma Ht.symm (p : Ht f g) : Ht g f := by
  obtain ⟨H,hH,e,d⟩ := p
  exact ⟨fun z ↦ H (unitInterval.symm z.1, z.2), by fun_prop, by simpa, by simpa⟩

lemma Ht.right (p : Ht f g) : Continuous g := p.symm.left

lemma Ht.trans (p : Ht f g) (q : Ht g h) : Ht f h :=
  (Ht.bundle (f := ⟨f,p.left⟩) (g := ⟨h,q.right⟩)).mpr
    (((Ht.bundle (f := ⟨f,p.left⟩) (g := ⟨g,p.right⟩)).mp p).trans (Ht.bundle.mp q))

lemma Ht.refl (cf : Continuous f) : Ht f f :=
  ⟨fun z ↦ f z.2, by fun_prop, fun _ ↦ rfl, fun _ ↦ rfl⟩

lemma Ht.pre (p : Ht f g) {k : Z → X} (hk : Continuous k) :
    Ht (fun z ↦ f (k z)) (fun z ↦ g (k z)) := by
  obtain ⟨H,hH,e,d⟩ := p
  exact ⟨fun z ↦ H (z.1, k z.2), by fun_prop, fun a ↦ e _, fun a ↦ d _⟩

lemma Ht.post (p : Ht f g) {k : Y → Z} (hk : Continuous k) :
    Ht (fun z ↦ k (f z)) (fun z ↦ k (g z)) := by
  obtain ⟨H,hH,e,d⟩ := p
  exact ⟨fun z ↦ k (H z), by fun_prop, fun a ↦ congrArg k (e a), fun a ↦ congrArg k (d a)⟩

lemma descend [CompactSpace X] [T2Space Y] (p : X → Y) (hp : Continuous p)
    (sp : Function.Surjective p) (F : X → Z) (hF : Continuous F)
    (e : ∀ u v, p u = p v → F u = F v) :
    ∃ f : Y → Z, Continuous f ∧ ∀ u, f (p u) = F u := by
  let q : C(X,Y) := ⟨p,hp⟩
  have cq : Topology.IsQuotientMap q := hp.isClosedMap.isQuotientMap hp sp
  let g : C(X,Z) := ⟨F,hF⟩
  have hg : Function.FactorsThrough g q := fun {u v} he ↦ e u v he
  exact ⟨cq.lift g hg, (cq.lift g hg).continuous, fun u ↦
    DFunLike.congr_fun (cq.lift_comp g hg) u⟩

def turn (t : ℝ) := Circle.exp (t * (2 * Real.pi))

lemma turn_c : Continuous turn := by unfold turn; fun_prop

lemma turn_eq {s t : ℝ} : turn s = turn t ↔ ∃ k : ℤ, s = t + k := by
  rw [turn, turn, Circle.exp_eq_exp]
  simp_rw [← add_mul, mul_left_inj' Real.two_pi_pos.ne']

lemma turn_add (a b : ℝ) : turn (a + b) = turn a * turn b := by
  simp [turn, add_mul, Circle.exp_add]

def lap : LP (1 : Circle) :=
  ⟨⟨fun t ↦ turn t, turn_c.comp continuous_subtype_val⟩, by simp [turn], by simp [turn]⟩

lemma lap_surj : Function.Surjective lap := by
  intro z
  have h : z ∈ Circle.exp '' Set.Icc 0 (0 + 2 * Real.pi) := by
    rw [Circle.periodic_exp.image_Icc Real.two_pi_pos, Circle.exp_surjective.range_eq]
    trivial
  obtain ⟨t,⟨ha,hb⟩,rfl⟩ := h
  rw [zero_add] at hb
  exact ⟨⟨t / (2 * Real.pi), div_nonneg ha Real.two_pi_pos.le,
    (div_le_one Real.two_pi_pos).mpr hb⟩,
    congrArg Circle.exp (div_mul_cancel₀ _ Real.two_pi_pos.ne')⟩

lemma lap_rel {s t : I} (h : lap s = lap t) :
    s = t ∨ s = 0 ∧ t = 1 ∨ s = 1 ∧ t = 0 := by
  obtain ⟨k,hk⟩ := turn_eq.mp h
  rcases lt_trichotomy k 0 with a|a|a
  · have h' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    right; left
    constructor <;> apply Subtype.ext <;> simp only [show ((0 : I) : ℝ) = 0 from rfl, show ((1 : I) : ℝ) = 1 from rfl] <;>
      linarith [s.property.1,t.property.2]
  · left; apply Subtype.ext; simpa [a] using hk
  · have h' : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    right; right
    constructor <;> apply Subtype.ext <;> simp only [show ((0 : I) : ℝ) = 0 from rfl, show ((1 : I) : ℝ) = 1 from rfl] <;>
      linarith [s.property.2,t.property.1]

lemma lap_lift (p : LP x) : ∃ f : Circle → X, Continuous f ∧ ∀ t, f (lap t) = p t := by
  apply descend lap lap.continuous lap_surj p p.continuous
  intro u v e
  rcases lap_rel e with rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

lemma lap_hom {f g : Circle → X} (cf : Continuous f) (cg : Continuous g)
    (ef : f 1 = x) (eg : g 1 = x)
    (p : (push f cf ef lap).Homotopic (push g cg eg lap)) :
    ∃ H : I × Circle → X, Continuous H ∧ (∀ z, H (0,z) = f z) ∧
      (∀ z, H (1,z) = g z) ∧ ∀ t, H (t,1) = x := by
  obtain ⟨H⟩ := p
  obtain ⟨J,cJ,e⟩ := descend (fun z : I × I ↦ (z.1, lap z.2)) (by fun_prop)
    (fun ⟨a,b⟩ ↦ by obtain ⟨v,rfl⟩ := lap_surj b; exact ⟨(a,v),rfl⟩)
    H H.continuous (by
      rintro ⟨a,u⟩ ⟨b,v⟩ h
      obtain ⟨rfl,h'⟩ := Prod.mk.inj h
      rcases lap_rel h' with rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp)
  refine ⟨J,cJ,?_,?_,fun t ↦ ?_⟩
  · intro z
    obtain ⟨v,rfl⟩ := lap_surj z
    exact (e (0,v)).trans (H.map_zero_left v)
  · intro z
    obtain ⟨v,rfl⟩ := lap_surj z
    exact (e (1,v)).trans (H.map_one_left v)
  · rw [← lap.source]
    exact (e (t,0)).trans (H.source t)

lemma lap_mul (p q : LP (1 : Circle)) :
    (push (fun z : Circle × Circle ↦ z.1 * z.2) (by fun_prop) (x := (1,1))
      (one_mul 1) (p.prod q)).Homotopic (p.trans q) := by
  obtain ⟨H⟩ := (Path.Homotopic.trans_refl p).symm
  obtain ⟨G⟩ := (Path.Homotopic.refl_trans q).symm
  apply lpHom (fun z ↦ H z * G z) (by fun_prop)
  · intro t
    exact congrArg₂ (· * ·) (H.map_zero_left t) (G.map_zero_left t)
  · intro t
    have a : H (1,t) = (p.trans (Path.refl 1)) t := H.map_one_left t
    have b : G (1,t) = ((Path.refl 1).trans q) t := G.map_one_left t
    rw [a,b]
    simp only [Path.trans_apply]
    split <;> simp
  all_goals simp

def p5 (z : Circle) := z ^ 5

lemma p5_c : Continuous p5 := by unfold p5; fun_prop

lemma p5_e : p5 1 = 1 := one_pow _

lemma lap_pow : (push p5 p5_c p5_e lap).Homotopic (lap.trans (dbl (dbl lap))) := by
  let b (p : LP (1 : Circle)) := push (fun z : Circle × Circle ↦ z.1 * z.2)
    (by fun_prop) (x := (1,1)) (one_mul 1) (p.prod p)
  have h : (b lap).Homotopic (dbl lap) := lap_mul _ _
  have e : push p5 p5_c p5_e lap = push (fun z : Circle × Circle ↦ z.1 * z.2)
      (by fun_prop) (x := (1,1)) (one_mul 1) (lap.prod (b (b lap))) := by
    apply Path.ext
    funext t
    change lap t ^ 5 = lap t * ((lap t * lap t) * (lap t * lap t))
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  rw [e]
  exact (lap_mul _ _).trans ((Path.Homotopic.refl _).hcomp
    ((lap_mul _ _).trans (h.hcomp h)))

def Fourth (x : X) := ∀ p : LP x, (dbl (dbl p)).Homotopic (Path.refl _)

lemma fourth_pow (f : Circle → X) (cf : Continuous f) (ef : f 1 = x) (m : Fourth x) :
    ∃ H : I × Circle → X, Continuous H ∧ (∀ z, H (0,z) = f (p5 z)) ∧
      (∀ z, H (1,z) = f z) ∧ ∀ t, H (t,1) = x := by
  apply lap_hom (cf.comp p5_c) cf ((congrArg f p5_e).trans ef) ef
  apply Path.Homotopic.trans (push_hom f cf ef lap_pow)
  simp only [dbl, push_trans]
  exact ((Path.Homotopic.refl _).hcomp (m _)).trans (Path.Homotopic.trans_refl _)

open Path.Homotopic.Quotient

lemma Fourth.move {a b : X} (m : Fourth a) (h : Joined a b) : Fourth b := by
  obtain ⟨q⟩ := h
  intro p
  have h := eq.mpr (m (q.trans (p.trans q.symm)))
  have r {c : X} (a : Path.Homotopic.Quotient b c) :
      (mk q).symm.trans ((mk q).trans a) = a := by
    rw [← trans_assoc, symm_trans, refl_trans]
  simp only [dbl, mk_trans, mk_symm, mk_refl, trans_assoc, r] at h
  have e := congrArg (fun r ↦ (mk q).symm.trans (r.trans (mk q))) h
  simp only [trans_assoc, symm_trans, refl_trans, trans_refl, r] at e
  apply exact
  simp only [dbl, mk_trans, mk_refl, trans_assoc]
  exact e

def pack (f : X → LP y) (hf : Continuous f) : LP (ContinuousMap.const X y) :=
  ⟨⟨fun t ↦ ⟨fun a ↦ f a t, by fun_prop⟩, by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous fun z : I × X ↦ f z.2 z.1
    fun_prop⟩, by ext; simp, by ext; simp⟩

def unpack (p : LP (ContinuousMap.const X y)) (a : X) : LP y :=
  ⟨⟨fun t ↦ p t a, by fun_prop⟩, by simp, by simp⟩

variable [LocallyCompactSpace X]

lemma unpack_c : Continuous (Function.uncurry (unpack (X := X) (y := y))) := by
  apply Path.continuous_uncurry_iff.mp
  change Continuous fun z : (LP (ContinuousMap.const X y) × X) × I ↦ z.1.1 z.2 z.1.2
  exact (continuous_fst.fst.eval continuous_snd).eval continuous_fst.snd

lemma ht_pack {f g : X → LP y} (cf : Continuous f) (cg : Continuous g) :
    Ht f g ↔ (pack f cf).Homotopic (pack g cg) := by
  constructor
  · rintro ⟨H,hH,e,d⟩
    apply lpHom (fun z ↦ ⟨fun a ↦ H (z.1,a) z.2, by fun_prop⟩)
    · apply ContinuousMap.continuous_of_continuous_uncurry
      change Continuous fun z : (I × I) × X ↦ H (z.1.1,z.2) z.1.2
      fun_prop
    · intro t
      ext a
      exact congrArg (fun p : LP y ↦ p t) (e a)
    · intro t
      ext a
      exact congrArg (fun p : LP y ↦ p t) (d a)
    all_goals intro t; ext a; simp
  · intro h
    obtain ⟨p⟩ := lp_eq.mp h
    refine ⟨fun z ↦ unpack (p z.1) z.2, unpack_c.comp ((p.continuous.comp continuous_fst).prodMk continuous_snd), ?_, ?_⟩
    · intro a
      dsimp only
      rw [p.source]
      rfl
    · intro a
      dsimp only
      rw [p.target]
      rfl

omit [LocallyCompactSpace X] in
lemma pack_trans (f g : X → LP y) (cf : Continuous f) (cg : Continuous g) :
    pack (fun a ↦ (f a).trans (g a)) (cf.path_trans cg) = (pack f cf).trans (pack g cg) := by
  ext t a
  change ((f a).trans (g a)) t = _
  simp only [Path.trans_apply]
  split <;> rfl

lemma ht_mul {f g u v : X → LP y} (h : Ht f g) (h' : Ht u v) :
    Ht (fun a ↦ (f a).trans (u a)) (fun a ↦ (g a).trans (v a)) := by
  rw [ht_pack (h.left.path_trans h'.left) (h.right.path_trans h'.right), pack_trans _ _ h.left h'.left,
    pack_trans _ _ h.right h'.right]
  exact ((ht_pack h.left h.right).mp h).hcomp ((ht_pack h'.left h'.right).mp h')

lemma ht_cancel {f g u : X → LP y} (cf : Continuous f) (cg : Continuous g)
    (cu : Continuous u) (h : Ht (fun a ↦ (u a).symm.trans (f a))
      (fun a ↦ (u a).symm.trans (g a))) : Ht f g := by
  have cs : Continuous (fun a ↦ (u a).symm) := Path.continuous_symm.comp cu
  rw [ht_pack (cs.path_trans cf) (cs.path_trans cg), pack_trans _ _ cs cf,
    pack_trans _ _ cs cg, ← eq] at h
  have e : pack (fun a ↦ (u a).symm) cs = (pack u cu).symm := rfl
  have h' := congrArg (fun r ↦ (mk (pack u cu)).trans r) h
  rw [ht_pack cf cg, ← eq]
  simpa only [e, mk_trans, mk_symm, ← trans_assoc, trans_symm, refl_trans] using h'

omit [LocallyCompactSpace X] in
lemma free_pow (m : Fourth (Path.refl x)) (f : Circle → LP x) (cf : Continuous f) :
    Ht (fun z ↦ f (p5 z)) f := by
  let u := f 1
  let g := fun z ↦ u.symm.trans (f z)
  have hg : Continuous g := by unfold g; fun_prop
  have mg : Fourth (g 1) := m.move (lp_eq.mp (Path.Homotopic.symm_trans u)).symm
  obtain ⟨H,hH,e,d,-⟩ := fourth_pow g hg rfl mg
  exact ht_cancel (cf.comp p5_c) cf (u := fun _ ↦ u) continuous_const ⟨H,hH,e,d⟩

end Twist
end


noncomputable section
namespace Twist

open Manifold OMA.S_mo_436667
open scoped ContDiff Topology unitInterval

variable {A B U V X Y Z : Type} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]

def link (f : U → A) (g : U → B) (x y : A ⊕ B) : Prop :=
  ∃ u, x = Sum.inl (f u) ∧ y = Sum.inr (g u)

def Glue (f : U → A) (g : U → B) := T2Quotient (Quot (link f g))

namespace Glue

omit [TopologicalSpace U]

variable (f : U → A) (g : U → B)

instance : TopologicalSpace (Glue f g) := inferInstanceAs (TopologicalSpace (T2Quotient _))

instance : T2Space (Glue f g) := inferInstanceAs (T2Space (T2Quotient _))

def mk (z : A ⊕ B) : Glue f g := T2Quotient.mk (Quot.mk _ z)

lemma mk_c : Continuous (mk f g) := (T2Quotient.continuous_mk _).comp continuous_quot_mk

lemma onto : Function.Surjective (mk f g) :=
  (T2Quotient.surjective_mk _).comp (fun q ↦ Quot.inductionOn q fun z ↦ ⟨z,rfl⟩)

instance [CompactSpace A] [CompactSpace B] : CompactSpace (Glue f g) :=
  (onto f g).compactSpace (mk_c f g)

def a (x : A) := mk f g (Sum.inl x)

def b (x : B) := mk f g (Sum.inr x)

lemma ac : Continuous (a f g) := (mk_c f g).comp continuous_inl

lemma bc : Continuous (b f g) := (mk_c f g).comp continuous_inr

lemma ab (u : U) : a f g (f u) = b f g (g u) :=
  congrArg T2Quotient.mk (Quot.sound (show link f g _ _ from ⟨u,rfl,rfl⟩))

variable {f g}

lemma cases (z : Glue f g) : (∃ x, z = a f g x) ∨ ∃ y, z = b f g y := by
  obtain ⟨x|y,rfl⟩ := onto f g z
  · exact Or.inl ⟨x,rfl⟩
  · exact Or.inr ⟨y,rfl⟩

variable [T2Space X]

lemma lift {p : A → X} {q : B → X} (cp : Continuous p) (cq : Continuous q)
    (e : ∀ u, p (f u) = q (g u)) :
    ∃ h : Glue f g → X, Continuous h ∧ (∀ x, h (a f g x) = p x) ∧ ∀ y, h (b f g y) = q y := by
  let k := Sum.elim p q
  have ck : Continuous k := continuous_sum_dom.mpr ⟨cp,cq⟩
  have hk (x y) (h : link f g x y) : k x = k y := by
    obtain ⟨u,rfl,rfl⟩ := h
    exact e u
  exact ⟨T2Quotient.lift (continuous_quot_lift hk ck), T2Quotient.continuous_lift _,
    fun _ ↦ rfl, fun _ ↦ rfl⟩

lemma liftP [LocallyCompactSpace Z] {p : Z × A → X} {q : Z × B → X}
    (cp : Continuous p) (cq : Continuous q) (e : ∀ z u, p (z,f u) = q (z,g u)) :
    ∃ h : Z × Glue f g → X, Continuous h ∧
      (∀ z x, h (z,a f g x) = p (z,x)) ∧ ∀ z y, h (z,b f g y) = q (z,y) := by
  let P := (ContinuousMap.mk _ (cp.comp continuous_swap)).curry
  let Q := (ContinuousMap.mk _ (cq.comp continuous_swap)).curry
  obtain ⟨h,ch,ha,hb⟩ := lift (f := f) (g := g) P.continuous Q.continuous
    (fun u ↦ ContinuousMap.ext fun z ↦ e z u)
  exact ⟨fun z ↦ h z.2 z.1, by fun_prop,
    fun z x ↦ DFunLike.congr_fun (ha x) z, fun z y ↦ DFunLike.congr_fun (hb y) z⟩

end Glue

lemma cover_lift [CompactSpace A] [CompactSpace B] [T2Space X]
    {i : A → X} {j : B → X} (ci : Continuous i) (cj : Continuous j)
    (hi : Function.Injective i) (hj : Function.Injective j)
    (s : ∀ x, (∃ a, x = i a) ∨ ∃ b, x = j b)
    {p : A → Y} {q : B → Y} (cp : Continuous p) (cq : Continuous q)
    (e : ∀ a b, i a = j b → p a = q b) :
    ∃ h : X → Y, Continuous h ∧ (∀ a, h (i a) = p a) ∧ ∀ b, h (j b) = q b := by
  obtain ⟨h,ch,d⟩ := descend (Sum.elim i j) (continuous_sum_dom.mpr ⟨ci,cj⟩) (by
    intro x
    rcases s x with ⟨a,rfl⟩|⟨b,rfl⟩
    · exact ⟨.inl a,rfl⟩
    · exact ⟨.inr b,rfl⟩)
    (Sum.elim p q) (continuous_sum_dom.mpr ⟨cp,cq⟩) (by
      rintro (a|b) (a'|b') ha
      · exact congrArg p (hi ha)
      · exact e a b' ha
      · exact (e a' b ha.symm).symm
      · exact congrArg q (hj ha))
  exact ⟨h,ch,fun a ↦ d (.inl a),fun b ↦ d (.inr b)⟩

def Hep (i : U → A) : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [T2Space X] (p : A → X) (q : I × U → X),
    Continuous p → Continuous q → (∀ u, p (i u) = q (0,u)) →
    ∃ H : I × A → X, Continuous H ∧ (∀ a, H (0,a) = p a) ∧ ∀ t u, H (t,i u) = q (t,u)

def pt (x : X) (_ : Unit) := x

def Well (x : X) := Hep (pt x)

lemma Hep.comp {i : U → A} {j : A → B} (hi : Hep i) (hj : Hep j) (cj : Continuous j) : Hep (j ∘ i) := by
  intro X _ _ p q cp cq e
  obtain ⟨F,cF,l,r⟩ := hi (p ∘ j) q (cp.comp cj) cq e
  obtain ⟨H,cH,m,n⟩ := hj p F cp cF (fun a ↦ (l a).symm)
  exact ⟨H,cH,m,fun t u ↦ (n t _).trans (r t u)⟩

lemma Hep.glue {f : U → A} {g : U → B} (hg : Hep g) (cf : Continuous f) :
    Hep (Glue.a f g) := by
  intro X _ _ p q cp cq e
  obtain ⟨F,cF,l,r⟩ := hg (p ∘ Glue.b f g) (fun z ↦ q (z.1, f z.2))
    (cp.comp (Glue.bc f g)) (by fun_prop) (fun u ↦ by
      rw [Function.comp_apply, ← Glue.ab, e])
  obtain ⟨H,cH,m,n⟩ := Glue.liftP (f := f) (g := g) cq cF (fun t u ↦ (r t u).symm)
  refine ⟨H,cH,?_,m⟩
  intro z
  rcases Glue.cases z with ⟨a,rfl⟩|⟨b,rfl⟩
  · exact (m 0 a).trans (e a).symm
  · exact (n 0 b).trans (l b)

lemma Hep.prod [LocallyCompactSpace B] {i : U → A} (hi : Hep i) :
    Hep (Prod.map (id : B → B) i) := by
  intro X _ _ p q cp cq e
  let P := (ContinuousMap.mk _ (cp.comp continuous_swap)).curry
  let Q : C(I × U, C(B, X)) := (ContinuousMap.mk (fun z : (I × U) × B ↦
    q (z.1.1,z.2,z.1.2)) (by fun_prop)).curry
  obtain ⟨H,cH,l,r⟩ := hi P Q P.continuous Q.continuous
    (fun u ↦ ContinuousMap.ext fun b ↦ e (b,u))
  exact ⟨fun z ↦ H (z.1,z.2.2) z.2.1, by fun_prop,
    fun z ↦ DFunLike.congr_fun (l z.2) z.1, fun t z ↦ DFunLike.congr_fun (r t z.2) z.1⟩

lemma Well.extend [T2Space Y] [LocallyCompactSpace Z] {x : X} (w : Well x)
    {p : Z × X → Y} {q : I × Z → Y} (cp : Continuous p) (cq : Continuous q)
    (e : ∀ z, p (z,x) = q (0,z)) :
    ∃ H : I × Z × X → Y, Continuous H ∧ (∀ z a, H (0,z,a) = p (z,a)) ∧
      ∀ t z, H (t,z,x) = q (t,z) := by
  obtain ⟨H,cH,l,r⟩ := Hep.prod w p (fun a : I × Z × Unit ↦ q (a.1,a.2.1))
    cp (by fun_prop) (fun z ↦ e z.1)
  exact ⟨H,cH,fun z a ↦ l (z,a),fun t z ↦ r t (z,())⟩

def Ndr (p : A → Prop) : Prop :=
  ∃ (u : A → ℝ) (H : I × A → A), Continuous u ∧ Continuous H ∧ (∀ a, 0 ≤ u a) ∧
    (∀ a, H (0,a) = a) ∧ (∀ a, p a → u a = 0 ∧ ∀ t, H (t,a) = a) ∧
    ∀ t a, u a < t.val → p (H (t,a))

abbrev Hood (p : A → Prop) := {z : I × A // z.1 = 0 ∨ p z.2}

lemma Hep.ndr [T2Space A] {i : U → A} (hi : Hep i) (ci : Continuous i)
    {p : A → Prop} (e : ∀ a, p a ↔ ∃ u, a = i u) : Ndr p := by
  let a : A → Hood p := fun x ↦ ⟨(0,x), .inl rfl⟩
  let b : I × U → Hood p := fun z ↦ ⟨(z.1,i z.2), .inr ((e _).mpr ⟨_,rfl⟩)⟩
  obtain ⟨H,cH,l,r⟩ := hi a b ((continuous_const.prodMk continuous_id).subtype_mk _)
    ((continuous_fst.prodMk (ci.comp continuous_snd)).subtype_mk _) (fun _ ↦ rfl)
  have cc : Continuous fun z ↦ (H z).val := cH.subtype_val
  let d : C(A,C(I,ℝ)) :=
    (ContinuousMap.mk (fun z : A × I ↦ (z.2 : ℝ) - (H z.swap).val.1)
      (continuous_snd.subtype_val.sub (cc.fst.subtype_val.comp continuous_swap))).curry
  refine ⟨fun x ↦ ‖d x‖,fun z ↦ (H z).val.2,d.continuous.norm,cc.snd,fun _ ↦ norm_nonneg _,
    fun x ↦ congrArg (fun y : Hood p ↦ y.val.2) (l x),?_,?_⟩
  · intro x hx
    obtain ⟨u,rfl⟩ := (e x).mp hx
    constructor
    · apply norm_eq_zero.mpr
      ext t
      change (t : ℝ) - (H (t,i u)).val.1 = 0
      rw [r]
      exact sub_self _
    · intro t
      exact congrArg (fun z : Hood p ↦ z.val.2) (r t u)
  · intro t x hx
    rcases (H (t,x)).property with hh|hh
    · have hd := (d x).norm_coe_le_norm t
      change ‖(t : ℝ) - (H (t,x)).val.1‖ ≤ ‖d x‖ at hd
      rw [hh, show ((0 : I) : ℝ) = 0 from rfl, sub_zero, Real.norm_eq_abs, abs_of_nonneg t.property.1] at hd
      exact (not_lt.mpr hd hx).elim
    · exact hh

lemma Ndr.hep [CompactSpace U] [CompactSpace A] [T2Space A] {i : U → A}
    {p : A → Prop} (h : Ndr p) (ci : Continuous i) (ii : Function.Injective i)
    (e : ∀ a, p a ↔ ∃ u, a = i u) : Hep i := by
  obtain ⟨u,H,cu,cH,hu,l,r,hH⟩ := h
  intro X _ _ f g cf cg eg
  let a : A → Hood p := fun x ↦ ⟨(0,x), .inl rfl⟩
  let b : I × U → Hood p := fun z ↦ ⟨(z.1,i z.2), .inr ((e _).mpr ⟨_,rfl⟩)⟩
  have ca : Continuous a := (continuous_const.prodMk continuous_id).subtype_mk _
  have cb : Continuous b := (continuous_fst.prodMk (ci.comp continuous_snd)).subtype_mk _
  obtain ⟨F,cF,fa,fb⟩ := cover_lift ca cb
    (fun x y h ↦ congrArg (fun z : Hood p ↦ z.val.2) h)
    (fun x y h ↦ Prod.ext (congrArg (fun z : Hood p ↦ z.val.1) h)
      (ii (congrArg (fun z : Hood p ↦ z.val.2) h))) (by
      rintro ⟨⟨t,x⟩,ht|hx⟩
      · exact .inl ⟨x,Subtype.ext (Prod.ext ht rfl)⟩
      · obtain ⟨v,rfl⟩ := (e x).mp hx
        exact .inr ⟨(t,v),rfl⟩)
    cf cg (by
      rintro x ⟨t,v⟩ h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (0,x) = (t,i v) from congrArg Subtype.val h)
      exact eg _)
  let R : I × A → Hood p := fun z ↦
    ⟨(cut (z.1 - u z.2),H z), by
      rcases le_or_gt (z.1 : ℝ) (u z.2) with ht|ht
      · exact .inl (cut_lo (sub_nonpos.mpr ht))
      · exact .inr (hH _ _ ht)⟩
  have cR : Continuous R :=
    ((cut_c.comp (continuous_fst.subtype_val.sub (cu.comp continuous_snd))).prodMk
      cH).subtype_mk _
  refine ⟨F ∘ R,cF.comp cR,fun x ↦ ?_,fun t v ↦ ?_⟩
  · apply Eq.trans _ (fa x)
    exact congrArg F (Subtype.ext (Prod.ext (cut_lo (sub_nonpos.mpr (hu x))) (l x)))
  · obtain ⟨he,hd⟩ := r (i v) ((e _).mpr ⟨v,rfl⟩)
    apply Eq.trans _ (fb (t,v))
    exact congrArg F (Subtype.ext (Prod.ext (show cut (t - u (i v)) = t by
      rw [he,sub_zero,cut_val]) (hd t)))

lemma Ndr.union {p : A → Prop} {q : B → Prop} (h : Ndr p) (k : Ndr q) (cq : IsClosed {y | q y}) :
    Ndr (fun z : A × B ↦ p z.1 ∨ q z.2) := by
  obtain ⟨u,H,cu,cH,hu,l,r,hH⟩ := h
  obtain ⟨v,G,cv,cG,hv,m,s,hG⟩ := k
  let F (z : I × A × B) :=
    (H (min z.1 (cut (2 * v z.2.2)),z.2.1),G (min z.1 (cut (2 * u z.2.1)),z.2.2))
  have ck {a : ℝ} {t : I} (ha : a < t) (b : ℝ) (hb : a < b) :
      a < (min t (cut b)).val := by
    change a < min (t : ℝ) (max 0 (min 1 b))
    exact lt_min ha (lt_max_of_lt_right (lt_min (ha.trans_le t.property.2) hb))
  refine ⟨fun z ↦ min (u z.1) (v z.2), F, by fun_prop, ?_, fun z ↦ le_min (hu _) (hv _),
    ?_,?_,?_⟩
  · unfold F
    apply Continuous.prodMk
    · exact cH.comp ((continuous_fst.min (cut_c.comp (by fun_prop))).prodMk (by fun_prop))
    · exact cG.comp ((continuous_fst.min (cut_c.comp (by fun_prop))).prodMk (by fun_prop))
  · intro z
    simp [F,l,m]
  · rintro ⟨x,y⟩ (hx|hy)
    · obtain ⟨e,d⟩ := r x hx
      simp [F,e,d,cut_lo le_rfl,m,hv]
    · obtain ⟨e,d⟩ := s y hy
      simp [F,e,d,cut_lo le_rfl,l,hu]
  · rintro t ⟨x,y⟩ ht
    change min (u x) (v y) < t.val at ht
    rcases le_or_gt (u x) (v y) with e|e
    · rw [min_eq_left e] at ht
      by_cases h : v y = 0
      · right
        have he : q y := by
          have hc : IsClosed {a : I | q (G (a,y))} :=
            cq.preimage (cG.comp (continuous_id.prodMk continuous_const))
          have hd : Set.Ioi (0 : I) ⊆ {a : I | q (G (a,y))} :=
            fun a ha ↦ hG a y (h ▸ (show (0 : ℝ) < a from ha))
          have hf := closure_minimal hd hc
          rw [closure_Ioi' ⟨1,zero_lt_one⟩] at hf
          have hg : q (G (0,y)) := hf (Set.mem_Ici.mpr le_rfl)
          rwa [m] at hg
        simpa only [F,(s y he).2] using he
      · left
        exact hH _ _ (ck ht _ (by linarith [lt_of_le_of_ne (hv y) (Ne.symm h)]))
    · rw [min_eq_right e.le] at ht
      right
      exact hG _ _ (ck ht _ (by linarith [hu x]))

end Twist
end


noncomputable section
namespace Twist

open Manifold OMA.S_mo_436667
open scoped ContDiff Topology unitInterval

variable {A B X Y Z : Type} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

def ends (t : I) := t = 0 ∨ t = 1

lemma ends_c : IsClosed {t | ends t} :=
  isClosed_singleton.union isClosed_singleton

instance : CompactSpace (Subtype ends) := isCompact_iff_compactSpace.mp ends_c.isCompact

lemma ends_ndr : Ndr ends := by
  refine ⟨fun t ↦ 4 * min (t : ℝ) (1-t.val),
    fun z ↦ cut (z.2 + (2 * (z.2 : ℝ) - 1) * z.1), by fun_prop,
    cut_c.comp (by fun_prop), fun t ↦ mul_nonneg (by norm_num)
      (le_min t.property.1 (sub_nonneg.mpr t.property.2)), ?_, ?_, ?_⟩
  · intro a
    simp [cut_val]
  · rintro a (rfl|rfl)
    · simp
      intro t ht _
      apply cut_lo
      linarith
    · simp
      intro t ht _
      apply cut_hi
      linarith
  · intro t a h
    dsimp only at h ⊢
    rcases le_total (a : ℝ) (1-a.val) with ha|ha
    · rw [min_eq_left ha] at h
      left
      apply cut_lo
      nlinarith [t.property.1,t.property.2,a.property.1]
    · rw [min_eq_right ha] at h
      right
      apply cut_hi
      nlinarith [t.property.1,t.property.2,a.property.2]

lemma Ndr.incl [CompactSpace A] [T2Space A] {p : A → Prop} [CompactSpace (Subtype p)]
    (hp : Ndr p) : Hep (Subtype.val : Subtype p → A) :=
  hp.hep continuous_subtype_val Subtype.val_injective fun a ↦
    ⟨fun h ↦ ⟨⟨a,h⟩,rfl⟩,by rintro ⟨u,rfl⟩; exact u.property⟩

lemma Well.ndr [T2Space A] {x : A} (w : Well x) : Ndr (· = x) :=
  Hep.ndr w continuous_const fun _ ↦ ⟨fun h ↦ ⟨(),h⟩,fun ⟨_,h⟩ ↦ h⟩

lemma Ndr.well [CompactSpace A] [T2Space A] {x : A} (w : Ndr (· = x)) : Well x :=
  w.hep continuous_const (Function.injective_of_subsingleton _) fun _ ↦
    ⟨fun h ↦ ⟨(),h⟩,fun ⟨_,h⟩ ↦ h⟩

lemma lap_ends {t : I} (h : ends t) : lap t = 1 := by
  rcases h with rfl|rfl <;> simp

lemma well_one : Well (1 : Circle) := by
  intro X _ _ p q cp cq e
  obtain ⟨F,cF,l,r⟩ := ends_ndr.incl (p ∘ lap)
    (fun z ↦ q (z.1,())) (cp.comp lap.continuous) (by fun_prop)
    (fun u ↦ (congrArg p (lap_ends u.property)).trans (e ()))
  obtain ⟨H,cH,d⟩ := descend (fun z : I × I ↦ (z.1,lap z.2)) (by fun_prop)
    (fun ⟨a,b⟩ ↦ by obtain ⟨u,rfl⟩ := lap_surj b; exact ⟨(a,u),rfl⟩)
    F cF (by
      rintro ⟨t,u⟩ ⟨s,v⟩ he
      obtain ⟨rfl,h⟩ := Prod.mk.inj he
      have a := r t ⟨0,Or.inl rfl⟩
      have b := r t ⟨1,Or.inr rfl⟩
      rcases lap_rel h with rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rfl
      · exact a.trans b.symm
      · exact b.trans a.symm)
  refine ⟨H,cH,?_,?_⟩
  · intro a
    obtain ⟨u,rfl⟩ := lap_surj a
    exact (d (0,u)).trans (l u)
  · intro t u
    change H (t,1) = _
    rw [← lap.source]
    exact (d (t,0)).trans (r t ⟨0,Or.inl rfl⟩)

def edge (z : I × I) := ends z.1 ∨ ends z.2

abbrev Frame := Subtype edge

lemma edge_c : IsClosed {z | edge z} :=
  (ends_c.preimage continuous_fst).union (ends_c.preimage continuous_snd)

instance : CompactSpace Frame := isCompact_iff_compactSpace.mp edge_c.isCompact

lemma frame_hep : Hep (Subtype.val : Frame → I × I) :=
  Ndr.incl (p := edge) (ends_ndr.union ends_ndr ends_c)

def attach (u : Frame) : Circle := if u.val.1 = 1 then dbl lap u.val.2 else 1

lemma attach_top (t : I) : attach ⟨(1,t),Or.inl (Or.inr rfl)⟩ = dbl lap t :=
  if_pos rfl

lemma attach_other (u : Frame) (hu : u.val.1 ≠ 1 ∨ ends u.val.2) : attach u = 1 := by
  unfold attach
  split
  · rename_i h
    rcases hu.resolve_left (not_not.mpr h) with h|h <;> rw [h] <;> simp
  · rfl

lemma attach_c : Continuous attach := by
  have h : (fun u : Frame ↦ if (u.val.1 : ℝ) ≤ 1 / 2 then (1 : Circle) else
      dbl lap u.val.2) = attach := by
    funext u
    split
    · rename_i h
      exact (attach_other u (Or.inl (by intro he; rw [he] at h; norm_num at h))).symm
    · rename_i h
      by_cases he : u.val.1 = 1
      · simp [attach,he]
      have hu : ends u.val.2 := u.property.resolve_left (by
        rintro (ha|ha)
        · rw [ha] at h; norm_num at h
        · exact he ha)
      rw [attach_other u (.inr hu)]
      rcases hu with ha|ha <;> rw [ha] <;> simp
  rw [← h]
  refine continuous_if_le (by fun_prop) continuous_const continuousOn_const
    (by fun_prop) ?_
  intro u hu
  rcases u.property with (ha|ha)|(ha|ha)
  all_goals first | rw [ha]; simp | rw [ha] at hu; norm_num at hu

abbrev Q := Glue attach (Subtype.val : Frame → I × I)
def qa : Circle → Q := Glue.a _ _
def qb : I × I → Q := Glue.b _ _
def q0 := qa 1

lemma qa_c : Continuous qa := Glue.ac _ _
lemma qb_c : Continuous qb := Glue.bc _ _
lemma q0_w : Well q0 :=
  Hep.comp well_one (frame_hep.glue attach_c) qa_c

lemma qb_top (t : I) : qb (1,t) = qa (dbl lap t) :=
  (Glue.ab _ _ (⟨(1,t),Or.inl (Or.inr rfl)⟩ : Frame)).symm.trans
    (congrArg qa (attach_top t))

lemma qb_bot (t : I) : qb (0,t) = q0 :=
  (Glue.ab _ _ (⟨(0,t),Or.inl (Or.inl rfl)⟩ : Frame)).symm.trans
    (congrArg qa (attach_other _ (.inl zero_ne_one)))

lemma qb_side (t u : I) (h : ends u) : qb (t,u) = q0 :=
  (Glue.ab _ _ (⟨(t,u),Or.inr h⟩ : Frame)).symm.trans
    (congrArg qa (attach_other _ (.inr h)))

abbrev Rel (p : A → Prop) (x : X) := {f : C(A,X) // ∀ a, p a → f a = x}

def rc (p : A → Prop) (x : X) : Rel p x := ⟨.const A x,fun _ _ ↦ rfl⟩

abbrev BM (a : A) (x : X) := Rel (· = a) x
abbrev bc (a : A) (x : X) := rc (· = a) x

lemma Rel.base {a : A} {x : X} (f : BM a x) : f.val a = x := f.property a rfl

lemma rel_ext {p : A → Prop} {x : X} {f g : Rel p x} (h : ∀ a, f.val a = g.val a) : f = g :=
  Subtype.ext (ContinuousMap.ext h)

lemma rel_cont {p : A → Prop} {x : X} {f : Z → Rel p x}
    (h : Continuous (fun z : Z × A ↦ (f z.1).val z.2)) : Continuous f :=
  Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ h) _

lemma rel_eval [LocallyCompactSpace A] {p : A → Prop} {x : X} {f : Z → Rel p x}
    {g : Z → A} (cf : Continuous f) (cg : Continuous g) :
    Continuous (fun z ↦ (f z).val (g z)) := cf.subtype_val.eval cg

lemma Fourth.pull {x : X} {y : Y} (m : Fourth y) {f : X → Y}
    (cf : Continuous f) (ef : f x = y) (i : Function.Injective f)
    (l : ∀ G : I × I → Y, Continuous G →
      ∃ H : I × I → X, Continuous H ∧ ∀ z, f (H z) = G z) : Fourth x := by
  intro p
  obtain ⟨G⟩ := m (push f cf ef p)
  obtain ⟨H,cH,d⟩ := l G G.continuous
  apply lpHom H cH
  · intro t
    apply i
    rw [d]
    have h : G (0,t) = dbl (dbl (push f cf ef p)) t := G.map_zero_left t
    rw [h, ← push_at f cf ef (dbl (dbl p)) t]
    simp only [dbl,push_trans]
  · intro t
    exact i ((d _).trans ((G.map_one_left t).trans ef.symm))
  · intro t
    exact i ((d _).trans ((G.source t).trans ef.symm))
  · intro t
    exact i ((d _).trans ((G.target t).trans ef.symm))

variable {x : X}

def qEnc (f : BM q0 x) : MSpace x :=
  ⟨(push (f.val ∘ qa) (f.val.continuous.comp qa_c) (Rel.base f) lap,
    ⟨fun s ↦ ⟨⟨fun t ↦ f.val (qb (s,t)), f.val.continuous.comp
        (qb_c.comp (continuous_const.prodMk continuous_id))⟩,
        by dsimp; rw [qb_side _ _ (.inl rfl),Rel.base], by dsimp; rw [qb_side _ _ (.inr rfl),Rel.base]⟩,
      Path.continuous_uncurry_iff.mp (f.val.continuous.comp qb_c)⟩), by
      ext t
      exact (congrArg f.val (qb_bot t)).trans (Rel.base f), by
      refine Eq.trans ?_ (push_trans (f.val ∘ qa) (f.val.continuous.comp qa_c)
        (Rel.base f) lap lap)
      ext t
      exact congrArg f.val (qb_top t)⟩

lemma qEnc_c : Continuous (qEnc (x := x)) := by
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · apply Path.continuous_uncurry_iff.mp
    exact rel_eval continuous_fst (qa_c.comp (lap.continuous.comp continuous_snd))
  · apply ContinuousMap.continuous_of_continuous_uncurry
    apply Path.continuous_uncurry_iff.mp
    exact rel_eval continuous_fst.fst (qb_c.comp (continuous_fst.snd.prodMk continuous_snd))

lemma qEnc_e : qEnc (bc q0 x) = mBase x := rfl

lemma q_ext {f g : BM q0 x} (ha : ∀ t, f.val (qa (lap t)) = g.val (qa (lap t)))
    (hb : ∀ s t, f.val (qb (s,t)) = g.val (qb (s,t))) : f = g := by
  apply rel_ext
  intro a
  rcases Glue.cases a with ⟨z,rfl⟩|⟨⟨s,t⟩,rfl⟩
  · obtain ⟨t,rfl⟩ := lap_surj z
    exact ha t
  · exact hb s t

lemma qEnc_i : Function.Injective (qEnc (x := x)) := by
  intro f g h
  exact q_ext (fun t ↦ congrArg (fun z : MSpace x ↦ z.val.1 t) h)
    (fun s t ↦ congrArg (fun z : MSpace x ↦ z.val.2 s t) h)

lemma q_fourth [T2Space X] : Fourth (bc q0 x) := by
  apply Fourth.pull (fun p ↦ moore_four p) qEnc_c qEnc_e qEnc_i
  intro G cG
  obtain ⟨a,ca,ae⟩ := descend (fun z : (I × I) × I ↦ (z.1,lap z.2)) (by fun_prop)
    (fun ⟨b,v⟩ ↦ by obtain ⟨u,rfl⟩ := lap_surj v; exact ⟨(b,u),rfl⟩)
    (fun z ↦ (G z.1).val.1 z.2) (by fun_prop) (by
      rintro ⟨s,u⟩ ⟨t,v⟩ h
      obtain ⟨rfl,h'⟩ := Prod.mk.inj h
      rcases lap_rel h' with rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp)
  have a1 (z) : a (z,1) = x := by rw [← lap.source]; exact (ae (z,0)).trans (Path.source _)
  have a2 (z) (t : I) : a (z,dbl lap t) = dbl (G z).val.1 t := by
    simp only [dbl,Path.trans_apply]
    split <;> exact ae (z,_)
  let b (z : (I × I) × I × I) := (G z.1).val.2 z.2.1 z.2.2
  obtain ⟨F,cF,fa,fb⟩ := Glue.liftP (f := attach) (g := (Subtype.val : Frame → I × I))
    ca (show Continuous b by unfold b; fun_prop) (by
      rintro z ⟨⟨s,t⟩,h⟩
      change ends s ∨ ends t at h
      rcases h with (rfl|rfl)|ht
      · rw [attach_other _ (.inl zero_ne_one),a1]
        change x = (G z).val.2 0 t
        rw [(G z).property.1]
        rfl
      · rw [attach_top,a2]
        exact congrArg (fun p : LP x ↦ p t) (G z).property.2.symm
      · rw [attach_other _ (.inr ht),a1]
        rcases ht with rfl|rfl <;> simp [b])
  let H (z : I × I) : BM q0 x :=
    ⟨⟨fun q ↦ F (z,q), by fun_prop⟩,by rintro _ rfl; exact (fa z 1).trans (a1 z)⟩
  refine ⟨H,rel_cont cF,?_⟩
  intro z
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · ext t
    exact (fa z (lap t)).trans (ae (z,t))
  · ext s t
    exact fb z (s,t)

end Twist
end


noncomputable section
namespace Twist

open Manifold OMA.S_mo_436667
open scoped ContDiff Topology unitInterval

variable {A B X Y Z : Type} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

abbrev Crush (p : A → Prop) := Glue (fun _ : Subtype p ↦ ()) Subtype.val

def tip (p : A → Prop) : Crush p := Glue.a _ _ ()

def proj (p : A → Prop) : A → Crush p := Glue.b _ _

lemma proj_c {p : A → Prop} : Continuous (proj p) := Glue.bc _ _

lemma proj_e {p : A → Prop} {a : A} (h : p a) : proj p a = tip p :=
  (Glue.ab _ _ (⟨a,h⟩ : Subtype p)).symm

lemma proj_cases {p : A → Prop} (x : Crush p) : x = tip p ∨ ∃ a, x = proj p a := by
  rcases Glue.cases x with ⟨⟨⟩,rfl⟩|h
  · exact .inl rfl
  · exact .inr h

lemma tip_w [CompactSpace A] [T2Space A] {p : A → Prop} [CompactSpace (Subtype p)]
    (hp : Ndr p) : Well (tip p) :=
  Hep.glue hp.incl (f := fun _ ↦ ()) continuous_const

lemma crush_lift [T2Space X] [LocallyCompactSpace Z] {p : A → Prop}
    {f : Z × A → X} {g : Z → X} (cf : Continuous f) (cg : Continuous g)
    (e : ∀ z a, p a → f (z,a) = g z) :
    ∃ h : Z × Crush p → X, Continuous h ∧ (∀ z, h (z,tip p) = g z) ∧
      ∀ z a, h (z,proj p a) = f (z,a) := by
  obtain ⟨h,ch,ha,hb⟩ := Glue.liftP (f := fun _ : Subtype p ↦ ()) (g := Subtype.val)
    (cg.comp continuous_fst) cf (fun z u ↦ (e z _ u.property).symm)
  exact ⟨h,ch,fun z ↦ ha z (),hb⟩

abbrev Disk := Metric.closedBall (0 : ℂ) 1

lemma disk_le (w : Disk) : ‖w.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using w.property

def outer (w : Disk) := ‖w.val‖ = 1

lemma outer_c : IsClosed {w | outer w} :=
  isClosed_eq continuous_subtype_val.norm continuous_const

def cap (w : ℂ) : Disk :=
  ⟨(max 1 ‖w‖)⁻¹ • w, by
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (by positivity),inv_mul_le_iff₀ (by positivity),mul_one]
    exact le_max_right _ _⟩

lemma cap_c : Continuous cap := by
  apply Continuous.subtype_mk
  exact ((continuous_const.max continuous_id.norm).inv₀
    (fun _ ↦ ne_of_gt (by dsimp; positivity))).smul continuous_id

lemma cap_in {w : ℂ} (h : ‖w‖ ≤ 1) : (cap w).val = w := by
  simp [cap,max_eq_left h]

lemma cap_id (w : Disk) : cap w.val = w := Subtype.ext (cap_in (disk_le w))

lemma cap_out {w : ℂ} (h : 1 ≤ ‖w‖) : outer (cap w) := by
  change ‖(max 1 ‖w‖)⁻¹ • w‖ = 1
  rw [max_eq_right h,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (by linarith)]

lemma cap_outer {w : Disk} (h : outer w) {t : ℝ} (ht : 1 ≤ t) :
    cap (t • w.val) = w := by
  apply Subtype.ext
  change (max 1 ‖t • w.val‖)⁻¹ • t • w.val = w.val
  change ‖w.val‖ = 1 at h
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith),h,mul_one,max_eq_right ht,
    inv_smul_smul₀ (by linarith)]

lemma outer_ndr : Ndr outer := by
  refine ⟨fun w ↦ 2 * (1 - ‖w.val‖),fun z ↦ cap ((1 + z.1.val) • z.2.val), by fun_prop,
    cap_c.comp (by fun_prop),fun w ↦ by linarith [disk_le w], ?_, ?_, ?_⟩
  · simp [cap_id]
  · intro w h
    exact ⟨by change ‖w.val‖ = 1 at h; simp [h],fun t ↦ cap_outer h (by linarith [t.property.1])⟩
  · intro t w h
    apply cap_out
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith [t.property.1])]
    dsimp at h
    nlinarith [t.property.1,t.property.2]

def bound (z : Disk × Q) := outer z.1 ∨ z.2 = q0

lemma bound_c : IsClosed {z | bound z} :=
  (outer_c.preimage continuous_fst).union (isClosed_singleton.preimage continuous_snd)

instance : CompactSpace (Subtype bound) := isCompact_iff_compactSpace.mp bound_c.isCompact

abbrev P := Crush bound
def p0 : P := tip bound
def node : Disk × Q → P := proj bound

lemma p0_w : Well p0 :=
  tip_w (p := bound) (outer_ndr.union q0_w.ndr isClosed_singleton)

lemma node_c : Continuous node := proj_c

lemma node_q (w : Disk) : node (w,q0) = p0 := proj_e (p := bound) (.inr rfl)

lemma node_r {w : Disk} (h : outer w) (q : Q) : node (w,q) = p0 :=
  proj_e (p := bound) (.inl h)

lemma node_onto : Function.Surjective node := by
  intro a
  rcases proj_cases a with rfl|⟨b,rfl⟩
  · exact ⟨(cap 0,q0),node_q _⟩
  · exact ⟨b,rfl⟩

variable {x : X}

def pEnc (f : BM p0 x) : BM q0 (rc outer x) :=
  ⟨⟨fun q ↦ ⟨⟨fun w ↦ f.val (node (w,q)), f.val.continuous.comp
    (node_c.comp (continuous_id.prodMk continuous_const))⟩, fun w hw ↦
      (congrArg f.val (node_r hw q)).trans (Rel.base f)⟩,
    rel_cont (f.val.continuous.comp (node_c.comp continuous_swap))⟩,by
      rintro _ rfl
      exact rel_ext fun w ↦ (congrArg f.val (node_q w)).trans (Rel.base f)⟩

lemma p_fourth [T2Space X] : Fourth (bc p0 x) := by
  apply Fourth.pull q_fourth (f := pEnc) _ rfl
  · intro f g h
    refine rel_ext fun a ↦ ?_
    obtain ⟨⟨w,q⟩,rfl⟩ := node_onto a
    exact congrArg (fun a : BM q0 (rc outer x) ↦ (a.val q).val w) h
  · intro G cG
    let f (z : (I × I) × Disk × Q) := ((G z.1).val z.2.2).val z.2.1
    have cf : Continuous f :=
      rel_eval (rel_eval (cG.comp continuous_fst) continuous_snd.snd) continuous_snd.fst
    obtain ⟨H,cH,l,r⟩ := crush_lift (p := bound) cf (continuous_const (y := x)) (by
      rintro z ⟨w,q⟩ (h|h)
      · exact ((G z).val q).property w h
      · change ((G z).val q).val w = _
        change q = q0 at h
        rw [h,Rel.base]
        rfl)
    let k (z : I × I) : BM p0 x :=
      ⟨⟨fun a ↦ H (z,a),by fun_prop⟩,by rintro _ rfl; exact l z⟩
    exact ⟨k,rel_cont cH,fun z ↦ rel_ext fun q ↦ rel_ext fun w ↦ r z (w,q)⟩
  · apply rel_cont
    apply rel_cont
    change Continuous fun z : (BM p0 x × Q) × Disk ↦ z.1.1.val (node (z.2,z.1.2))
    exact rel_eval continuous_fst.fst (node_c.comp (continuous_snd.prodMk continuous_fst.snd))

variable [LocallyCompactSpace A] {a : A}

def swapBM (p : LP (bc a x)) : BM a (Path.refl x) :=
  ⟨⟨fun b ↦ ⟨⟨fun t ↦ (p t).val b, by fun_prop⟩,
      by dsimp; rw [p.source]; rfl, by dsimp; rw [p.target]; rfl⟩, by
    apply Path.continuous_uncurry_iff.mp
    exact rel_eval (p.continuous.comp continuous_snd) continuous_fst⟩,by
    rintro _ rfl
    ext t
    exact Rel.base (p t)⟩

lemma swapBM_c : Continuous (swapBM (a := a) (x := x)) := by
  apply rel_cont
  apply Path.continuous_uncurry_iff.mp
  exact rel_eval (continuous_fst.fst.eval continuous_snd) continuous_fst.snd

def unswapBM (f : BM a (Path.refl x)) : LP (bc a x) :=
  ⟨⟨fun t ↦ ⟨⟨fun b ↦ f.val b t, by fun_prop⟩,by
      rintro _ rfl
      dsimp; rw [Rel.base]; rfl⟩,by
    apply rel_cont
    exact (f.val.continuous.comp continuous_snd).eval continuous_fst⟩,
    rel_ext fun b ↦ (f.val b).source, rel_ext fun b ↦ (f.val b).target⟩

lemma unswapBM_c : Continuous (unswapBM (a := a) (x := x)) := by
  apply Path.continuous_uncurry_iff.mp
  apply rel_cont
  exact (rel_eval continuous_fst.fst continuous_snd).eval continuous_fst.snd

instance path_t2 [T2Space X] (a b : X) : T2Space (Path a b) :=
  Topology.IsEmbedding.t2Space (f := fun p : Path a b ↦ p.toContinuousMap)
    ⟨⟨rfl⟩,fun _ _ h ↦ Path.ext (funext fun t ↦ DFunLike.congr_fun h t)⟩

lemma p_free [T2Space X] (f : Circle × P → LP x) (cf : Continuous f)
    (e : ∀ z, f (z,p0) = Path.refl x) :
    ∃ H : I × Circle × P → LP x, Continuous H ∧ (∀ z a, H (0,z,a) = f (p5 z,a)) ∧
      (∀ z a, H (1,z,a) = f (z,a)) ∧ ∀ t z, H (t,z,p0) = Path.refl x := by
  have m : Fourth (Path.refl (bc p0 x)) :=
    Fourth.pull p_fourth swapBM_c rfl
      (fun p q h ↦ congrArg unswapBM h) fun G cG ↦ ⟨_,unswapBM_c.comp cG,fun _ ↦ rfl⟩
  let F (z : Circle) : BM p0 (Path.refl x) :=
    ⟨⟨fun a ↦ f (z,a), by fun_prop⟩,by rintro _ rfl; exact e _⟩
  obtain ⟨H,cH,l,r⟩ := free_pow m (unswapBM ∘ F) (unswapBM_c.comp (rel_cont cf))
  refine ⟨fun z ↦ (swapBM (H (z.1,z.2.1))).val z.2.2,
    rel_eval (swapBM_c.comp (cH.comp (by fun_prop))) continuous_snd.snd,?_,?_,
    fun _ _ ↦ Rel.base _⟩
  · intro z a
    dsimp only; rw [l]; rfl
  · intro z a
    dsimp only; rw [r]; rfl

def point (w : ℂ) (q : Q) := node (cap w,q)

lemma point_c : Continuous (Function.uncurry point) :=
  node_c.comp ((cap_c.comp continuous_fst).prodMk continuous_snd)

lemma point_q (w : ℂ) : point w q0 = p0 := node_q _

lemma point_r {w : ℂ} (h : 1 ≤ ‖w‖) (q : Q) : point w q = p0 :=
  node_r (cap_out h) _

lemma point_id (w : Disk) (q : Q) : point w.val q = node (w,q) := by
  rw [point,cap_id]

end Twist
end


noncomputable section
namespace Twist

open Manifold OMA.S_mo_436667
open scoped ContDiff Topology unitInterval

variable {U A B X Y : Type} [TopologicalSpace U] [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y]

lemma Hep.adjust [T2Space A] [CompactSpace A] [CompactSpace U] [T2Space X]
    {i : U → A} (hi : Hep i) (ci : Continuous i) (ii : Function.Injective i)
    {F : I × A → X} {G : I × I × U → X} (cF : Continuous F) (cG : Continuous G)
    (e : ∀ t u, G (0,t,u) = F (t,i u))
    (d : ∀ s t u, ends t → G (s,t,u) = F (t,i u)) :
    ∃ H : I × A → X, Continuous H ∧ (∀ t a, ends t → H (t,a) = F (t,a)) ∧
      ∀ t u, H (t,i u) = G (1,t,u) := by
  let p (z : I × A) := ends z.1 ∨ z.2 ∈ Set.range i
  have c : IsClosed {z | p z} :=
    (ends_c.preimage continuous_fst).union ((isCompact_range ci).isClosed.preimage continuous_snd)
  have : CompactSpace (Subtype p) := isCompact_iff_compactSpace.mp c.isCompact
  have : CompactSpace (Subtype ends) := isCompact_iff_compactSpace.mp ends_c.isCompact
  have hp : Ndr p := ends_ndr.union
    (hi.ndr ci (p := fun a ↦ a ∈ Set.range i) (fun _ ↦ by simp [Set.mem_range,eq_comm]))
    (isCompact_range ci).isClosed
  let a : Subtype ends × A → Subtype p := fun z ↦ ⟨(z.1,z.2),.inl z.1.property⟩
  let b : I × U → Subtype p := fun z ↦ ⟨(z.1,i z.2),.inr ⟨_,rfl⟩⟩
  let f : I × Subtype ends × A → X := fun z ↦ F (z.2.1,z.2.2)
  have cf : Continuous f := by unfold f; fun_prop
  have ca : Continuous a := by unfold a; fun_prop
  have cb : Continuous b := by unfold b; fun_prop
  obtain ⟨R,cR,ra,rb⟩ := cover_lift (i := Prod.map (id : I → I) a)
    (j := Prod.map (id : I → I) b) (by fun_prop) (by fun_prop)
    (by
      rintro ⟨s,t,x⟩ ⟨s',t',x'⟩ h
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
      obtain ⟨h₃,h₄⟩ := Prod.mk.inj (congrArg Subtype.val h₂)
      exact Prod.ext h₁ (Prod.ext (Subtype.ext h₃) h₄))
    (by
      rintro ⟨s,t,x⟩ ⟨s',t',x'⟩ h
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
      obtain ⟨h₃,h₄⟩ := Prod.mk.inj (congrArg Subtype.val h₂)
      exact Prod.ext h₁ (Prod.ext h₃ (ii h₄)))
    (by
      rintro ⟨s,⟨⟨t,x⟩,h|⟨u,hu⟩⟩⟩
      · exact .inl ⟨(s,⟨t,h⟩,x),rfl⟩
      · change i u = x at hu
        exact .inr ⟨(s,t,u),by subst x; rfl⟩)
    cf cG (by
      rintro ⟨s,⟨t,ht⟩,x⟩ ⟨s',t',u⟩ h
      obtain ⟨_,h₂⟩ := Prod.mk.inj h
      obtain ⟨h₃,h₄⟩ := Prod.mk.inj (congrArg Subtype.val h₂)
      change t = t' at h₃
      change x = i u at h₄
      subst t' x
      exact (d _ _ _ ht).symm)
  obtain ⟨H,cH,-,r⟩ := hp.incl F R cF cR (by
    rintro ⟨⟨t,x⟩,h|⟨u,hu⟩⟩
    · exact (ra (0,⟨t,h⟩,x)).symm
    · change i u = x at hu
      subst x
      exact ((rb (0,t,u)).trans (e t u)).symm)
  exact ⟨fun z ↦ H (1,z),by fun_prop,fun t x h ↦
    (r 1 (a (⟨t,h⟩,x))).trans (ra (1,⟨t,h⟩,x)),
    fun t u ↦ (r 1 (b (t,u))).trans (rb (1,t,u))⟩

lemma Hep.same [T2Space A] [CompactSpace A] [CompactSpace U] [T2Space X]
    {i : U → A} (hi : Hep i) (ci : Continuous i) (ii : Function.Injective i)
    {F G : I × A → X} (cF : Continuous F) (cG : Continuous G)
    (e : ∀ a, F (0,a) = G (0,a)) (d : ∀ t u, F (t,i u) = G (t,i u)) :
    ∃ H : I × A → X, Continuous H ∧ (∀ a, H (0,a) = F (1,a)) ∧
      (∀ a, H (1,a) = G (1,a)) ∧ ∀ t u, H (t,i u) = F (1,i u) := by
  let v (t : I) := cut |2 * (t : ℝ) - 1|
  have cv : Continuous v := cut_c.comp (by fun_prop)
  have ve (t) (h : ends t) : v t = 1 := by
    rcases h with rfl|rfl <;> apply cut_hi <;> norm_num
  let J (z : I × A) := if (z.1 : ℝ) ≤ 1/2 then F (v z.1,z.2) else G (v z.1,z.2)
  have cJ : Continuous J := by
    apply Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) continuous_const
    intro z hz
    have h : v z.1 = 0 := cut_lo (by rw [hz]; norm_num)
    rw [h,e]
  have je (t u) : J (t,i u) = F (v t,i u) := by unfold J; split; rfl; exact (d _ _).symm
  let L (z : I × I × U) := F (max z.1 (v z.2.1),i z.2.2)
  have cL : Continuous L := by unfold L; fun_prop
  obtain ⟨H,cH,l,r⟩ := hi.adjust ci ii cJ cL (by simp [L,je])
    (fun s t u ht ↦ by simp [L,je,ve t ht,max_eq_right (show s ≤ 1 from s.property.2)])
  refine ⟨H,cH,fun a ↦ ?_,fun a ↦ ?_,fun t u ↦ by simp [r,L,max_eq_left (show v t ≤ 1 from (v t).property.2)]⟩
  · rw [l _ _ (.inl rfl)]
    norm_num [J,ve 0 (.inl rfl)]
  · rw [l _ _ (.inr rfl)]
    norm_num [J,ve 1 (.inr rfl)]

omit [TopologicalSpace U] in
lemma Glue.ht [T2Space X] {f : U → A} {g : U → B} {p q : Glue f g → X}
    {F : I × A → X} {G : I × B → X} (cF : Continuous F) (cG : Continuous G)
    (e : ∀ t u, F (t,f u) = G (t,g u))
    (a : ∀ x, F (0,x) = p (Glue.a f g x)) (b : ∀ x, G (0,x) = p (Glue.b f g x))
    (c : ∀ x, F (1,x) = q (Glue.a f g x)) (d : ∀ x, G (1,x) = q (Glue.b f g x)) :
    Ht p q := by
  obtain ⟨H,cH,l,r⟩ := Glue.liftP cF cG e
  refine ⟨H,cH,?_,?_⟩
  · intro x
    rcases Glue.cases x with ⟨u,rfl⟩|⟨u,rfl⟩
    · exact (l _ _).trans (a u)
    · exact (r _ _).trans (b u)
  · intro x
    rcases Glue.cases x with ⟨u,rfl⟩|⟨u,rfl⟩
    · exact (l _ _).trans (c u)
    · exact (r _ _).trans (d u)

def kf : Circle ⊕ Circle → Circle := Sum.elim id p5
def kg : Circle ⊕ Circle → I × Circle := Sum.elim (0,·) (1,·)

lemma kf_c : Continuous kf := continuous_sum_dom.mpr ⟨continuous_id,p5_c⟩
lemma kg_c : Continuous kg := continuous_sum_dom.mpr ⟨continuous_const.prodMk continuous_id,continuous_const.prodMk continuous_id⟩

lemma kg_i : Function.Injective kg := by
  rintro (a|a) (b|b) h <;> simp [kg] at h ⊢ <;> assumption

lemma kg_h : Hep kg := by
  apply Ndr.hep (p := fun z : I × Circle ↦ ends z.1) _ kg_c kg_i
  · rintro ⟨t,z⟩
    constructor
    · rintro (h|h)
      · exact ⟨.inl z,Prod.ext h rfl⟩
      · exact ⟨.inr z,Prod.ext h rfl⟩
    · rintro ⟨a|a,h⟩
      · exact .inl (congrArg Prod.fst h)
      · exact .inr (congrArg Prod.fst h)
  · obtain ⟨u,H,cu,cH,hu,l,r,d⟩ := ends_ndr
    exact ⟨_,fun z : I × I × Circle ↦ (H (z.1,z.2.1),z.2.2),cu.comp continuous_fst,
      by fun_prop,fun _ ↦ hu _,fun z ↦ Prod.ext (l _) rfl,
      fun z h ↦ ⟨(r _ h).1,fun t ↦ Prod.ext ((r _ h).2 t) rfl⟩,fun _ _ ↦ d _ _⟩

abbrev K := Glue kf kg
def ka : Circle → K := Glue.a _ _
def kb : I × Circle → K := Glue.b _ _

lemma ka_c : Continuous ka := Glue.ac _ _
lemma kb_c : Continuous kb := Glue.bc _ _
lemma kb_l (z : Circle) : kb (0,z) = ka z := (Glue.ab kf kg (.inl z)).symm
lemma kb_r (z : Circle) : kb (1,z) = ka (p5 z) := (Glue.ab kf kg (.inr z)).symm

def j (z : Circle) := (z,p0)
lemma j_c : Continuous j := continuous_id.prodMk continuous_const
lemma j_i : Function.Injective j := fun _ _ h ↦ congrArg Prod.fst h
lemma j_h : Hep j := by
  intro X _ _ p q cp cq e
  obtain ⟨H,cH,l,r⟩ := p0_w.extend cp cq e
  exact ⟨H,cH,fun z ↦ l _ _,r⟩

def ka5 := ka ∘ p5
lemma ka5_c : Continuous ka5 := ka_c.comp p5_c
abbrev Total (u : Circle → K) := Glue u j
abbrev Old := Total ka
abbrev New := Total ka5

def inc (u : Circle → K) : K → Total u := Glue.a _ _
def sheet (u : Circle → K) : Circle × P → Total u := Glue.b _ _
lemma inc_c (u) : Continuous (inc u) := Glue.ac _ _
lemma sheet_c (u) : Continuous (sheet u) := Glue.bc _ _
lemma sheet_e (u z) : sheet u (z,p0) = inc u (u z) := (Glue.ab u j z).symm

def up5 (z : Circle × P) := (p5 z.1,z.2)
lemma up5_c : Continuous up5 := (p5_c.comp continuous_fst).prodMk continuous_snd

structure Projection (f : New → Old) : Prop where
  cont : Continuous f
  base : ∀ k, f (inc ka5 k) = inc ka k
  layer : ∀ z, f (sheet ka5 z) = sheet ka (up5 z)

lemma projection_ex : ∃ f, Projection f := by
  obtain ⟨f,cf,l,r⟩ := Glue.lift (f := ka5) (g := j) (inc_c ka)
    ((sheet_c ka).comp up5_c) (fun z ↦ (sheet_e _ _).symm)
  exact ⟨f,cf,l,r⟩

def Move (u v : Circle → K) (R : I × Circle → K) (h : Total u → Total v) : Prop :=
  Continuous h ∧ (∀ k, h (inc u k) = inc v k) ∧
    ∃ H : I × Circle × P → Total v, Continuous H ∧ (∀ z, H (0,z) = sheet v z) ∧
      (∀ z, H (1,z) = h (sheet u z)) ∧ ∀ t z, H (t,j z) = inc v (R (t,z))

lemma move_ex {u v : Circle → K} {R : I × Circle → K} (cR : Continuous R)
    (l : ∀ z, R (0,z) = v z) (r : ∀ z, R (1,z) = u z) : ∃ h, Move u v R h := by
  obtain ⟨H,cH,a,b⟩ := p0_w.extend (sheet_c v) ((inc_c v).comp cR)
    (fun z ↦ by rw [sheet_e,Function.comp_apply,l])
  obtain ⟨h,ch,m,n⟩ := Glue.lift (f := u) (g := j) (inc_c v)
    (cH.comp ((continuous_const (y := 1)).prodMk continuous_id))
    (fun z ↦ ((b 1 z).trans (congrArg (inc v) (r z))).symm)
  exact ⟨h,ch,m,H,cH,fun _ ↦ a _ _,fun z ↦ (n z).symm,b⟩

def rev {A : Type} (R : I × Circle → A) (z : I × Circle) :=
  R (unitInterval.symm z.1,z.2)

lemma Move.cancel {u v R h k} (a : Move u v R h) (b : Move v u (rev R) k) :
    Ht (h ∘ k) id := by
  obtain ⟨ch,ah,F,cF,l,r,d⟩ := a
  obtain ⟨_,ak,G,cG,m,n,s⟩ := b
  let J (z : I × Circle × P) := h (G z)
  have cJ : Continuous J := by unfold J; fun_prop
  obtain ⟨H,cH,e,w,t⟩ := j_h.same j_c j_i
    (F := fun z ↦ F (unitInterval.symm z.1,z.2)) (by fun_prop) cJ
    (by simp [J,r,m]) (by intro t z; simp [J,d,s,rev,ah])
  apply Ht.symm
  apply Glue.ht ((inc_c v).comp continuous_snd) cH
  · intro a z
    rw [t,Function.comp_apply,unitInterval.symm_one,l]
    exact (sheet_e _ _).symm
  · exact fun _ ↦ rfl
  · intro z
    rw [e,unitInterval.symm_one,l]; rfl
  · intro x
    change inc v x = h (k (inc v x))
    rw [ak,ah]
  · intro z
    rw [w]
    exact congrArg h (n z)

lemma sub_loop [LocallyCompactSpace A] {x : X} {u : A → LP x} (cu : Continuous u) :
    Ht (fun a ↦ (u a).symm.trans (u a)) (fun _ ↦ Path.refl x) := by
  have cs : Continuous fun a ↦ (u a).symm := Path.continuous_symm.comp cu
  rw [ht_pack (cs.path_trans cu) continuous_const,pack_trans _ _ cs cu]
  exact Path.Homotopic.symm_trans (pack u cu)

lemma split_loop [T2Space A] [CompactSpace A] [T2Space U] [CompactSpace U] [T2Space X]
    {x : X} {i : U → A} (hi : Hep i) (ci : Continuous i)
    {f u : A → LP x} (cf : Continuous f) (cu : Continuous u) (e : ∀ z, f (i z) = u (i z)) :
    ∃ g : A → LP x, Continuous g ∧ (∀ z, g (i z) = Path.refl x) ∧
      Ht (fun a ↦ (u a).symm.trans (f a)) g := by
  obtain ⟨H,cH,l,r⟩ := sub_loop (cu.comp ci)
  obtain ⟨G,cG,m,n⟩ := hi _ H ((Path.continuous_symm.comp cu).path_trans cf) cH
    (by intro z; rw [e]; exact (l z).symm)
  exact ⟨_, cG.comp ((continuous_const (y := 1)).prodMk continuous_id),
    fun z ↦ (n 1 z).trans (r z), G,cG,m,fun _ ↦ rfl⟩

lemma merge_loop [LocallyCompactSpace A] {x : X} {u f φ : A → LP x} {v : A → LP x}
    (cf : Continuous f) (cφ : Continuous φ) (h : Ht v u)
    (d : Ht (fun a ↦ (v a).symm.trans (φ a)) (fun a ↦ (u a).symm.trans (f a))) :
    Ht φ f :=
  ht_cancel cφ cf h.right ((ht_mul (h.symm.post Path.continuous_symm) (Ht.refl cφ)).trans d)

def Stable (φ : A → A) : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [T2Space X] {x : X} (u : A → LP x),
    Continuous u → Ht (u ∘ φ) u

lemma Stable.right {φ s : A → A} (h : Stable φ) (cs : Continuous s) (e : Ht (φ ∘ s) id) :
    Stable s := by
  intro X _ _ x u cu
  exact ((h u cu).pre cs).symm.trans (e.post cu)

lemma Move.stable {h R f} (a : Move ka ka5 R h) (b : Projection f) : Stable (h ∘ f) := by
  obtain ⟨ch,ah,F,cF,l,r,d⟩ := a
  obtain ⟨ρ,cρ,eρ,dρ⟩ := Glue.lift (f := ka5) (g := j) continuous_id
    (ka5_c.comp continuous_fst) (fun _ ↦ rfl)
  have hr : Ht (ρ ∘ h ∘ f) ρ := by
    let J (z : I × Circle × P) := ρ (F (z.1,j z.2.1))
    have cJ : Continuous J := cρ.comp (cF.comp
      (continuous_fst.prodMk (j_c.comp continuous_snd.fst)))
    obtain ⟨G,cG,m,n,s⟩ := j_h.same j_c j_i (cρ.comp cF) cJ
      (by rintro ⟨z,p⟩; simp only [J,Function.comp_apply,l]; exact
        (dρ (z,p)).trans (dρ (j z)).symm) (fun _ _ ↦ rfl)
    have t (z) : J (1,z) = ka z.1 := by
      rw [show J (1,z) = ρ (F (1,j z.1)) from rfl,r]
      unfold j
      rw [sheet_e,ah]
      exact eρ _
    apply Glue.ht continuous_snd (cG.comp (continuous_fst.prodMk (up5_c.comp continuous_snd)))
    · intro a z
      exact (t (j (p5 z))).symm.trans ((n _).symm.trans ((s 1 _).trans (s a _).symm))
    · intro k
      change k = ρ (h (f (inc ka5 k)))
      rw [b.base,ah]; exact (eρ k).symm
    · intro z
      change G (0,up5 z) = ρ (h (f (sheet ka5 z)))
      rw [m,Function.comp_apply,r,b.layer]
    · exact fun k ↦ (eρ k).symm
    · intro z
      exact (n _).trans ((t _).trans (dρ z).symm)
  intro X _ _ x u cu
  let v := u ∘ inc ka5 ∘ ρ
  have cv := cu.comp ((inc_c ka5).comp cρ)
  obtain ⟨g,cg,eg,k⟩ := split_loop (Hep.glue j_h ka5_c) (inc_c ka5)
    cu cv (fun a ↦ congrArg (u ∘ inc ka5) (eρ a).symm)
  have eg' (a) : g (inc ka5 a) = Path.refl x := eg _
  have c := ch.comp b.cont
  apply merge_loop cu (cu.comp c) (hr.post (cu.comp (inc_c ka5)))
  apply (k.pre c).trans
  apply Ht.trans _ k.symm
  obtain ⟨L,cL,u₀,u₁,u₂⟩ := p_free (g ∘ sheet ka5) (cg.comp (sheet_c ka5))
    (fun z ↦ by rw [Function.comp_apply,sheet_e,eg'])
  obtain ⟨w,cw,wa,wb⟩ := Glue.lift (f := ka5) (g := j)
    (continuous_const (y := Path.refl x)) ((cg.comp (sheet_c ka5)).comp up5_c)
    (fun z ↦ (u₀ z p0).symm.trans (u₂ 0 z) |>.symm)
  apply Ht.trans (g := w)
  · apply Ht.symm
    apply Glue.ht continuous_const
      (cg.comp (cF.comp (continuous_fst.prodMk (up5_c.comp continuous_snd))))
    · intro t z
      change Path.refl x = g (F (t,j (p5 z)))
      rw [d,eg']
    · exact fun a ↦ (wa a).symm
    · intro z
      exact (congrArg g (l _)).trans (wb z).symm
    · intro a
      change Path.refl x = g (h (f (inc ka5 a)))
      rw [b.base,ah,eg']
    · intro z
      change g (F (1,up5 z)) = g (h (f (sheet ka5 z)))
      rw [r,b.layer]
  · apply Glue.ht continuous_const cL
    · exact fun t z ↦ (u₂ t z).symm
    · exact fun a ↦ (wa _).symm
    · exact fun z ↦ (u₀ _ _).trans (wb z).symm
    · exact fun a ↦ (eg a).symm
    · exact fun z ↦ u₁ _ _

end Twist
end


noncomputable section
namespace Twist

open Manifold OMA.S_mo_436667
open scoped ContDiff Topology unitInterval

variable {A X Y Z : Type} [TopologicalSpace A] [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z]

def Rht (p : A → Prop) (x : X) (f g : A → X) : Prop :=
  ∃ H : I × A → X, Continuous H ∧ (∀ a, H (0,a) = f a) ∧ (∀ a, H (1,a) = g a) ∧
    ∀ t a, p a → H (t,a) = x

variable {p : A → Prop} {x : X} {f g h : A → X}

lemma Rht.symm (a : Rht p x f g) : Rht p x g f := by
  obtain ⟨H,c,l,r,e⟩ := a
  exact ⟨fun z ↦ H (unitInterval.symm z.1,z.2),by fun_prop,by simpa,by simpa,fun t ↦ e (unitInterval.symm t)⟩

lemma Rht.trans (a : Rht p x f g) (b : Rht p x g h) : Rht p x f h := by
  obtain ⟨F,c,l,r,e⟩ := a
  obtain ⟨G,d,m,n,w⟩ := b
  let H (z : I × A) := if z.1.val ≤ 1/2 then F (cut (2*z.1.val),z.2)
    else G (cut (2*z.1.val-1),z.2)
  have cc := cut_c
  refine ⟨H,?_,?_,?_,?_⟩
  · apply Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) continuous_const
    intro z hz
    rw [cut_hi (show 1 ≤ 2*z.1.val by linarith),cut_lo (show 2*z.1.val-1 ≤ 0 by linarith),r,m]
  · intro u
    norm_num [H,cut_lo (le_refl 0),l]
  · intro u
    norm_num [H,cut_hi (le_refl 1),n]
  · intro t u hu
    unfold H
    split
    · exact e _ _ hu
    · exact w _ _ hu

def dirC (w : ℂ) (h : w ≠ 0) : Circle :=
  ⟨‖w‖⁻¹ • w, by
    change ‖w‖⁻¹ • w ∈ Metric.sphere (0 : ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩

lemma dirC_c {f : A → ℂ} (cf : Continuous f) (hf : ∀ a, f a ≠ 0) :
    Continuous fun a ↦ dirC (f a) (hf a) :=
  Continuous.subtype_mk ((cf.norm.inv₀ (fun a ↦ norm_ne_zero_iff.mpr (hf a))).smul cf) _

lemma dirC_scale (w : ℂ) (h : w ≠ 0) : ‖w‖ • (dirC w h : ℂ) = w :=
  smul_inv_smul₀ (norm_ne_zero_iff.mpr h) w

lemma dirC_eq {w : ℂ} (h : w ≠ 0) {t : ℝ} (ht : 0 < t) {z : Circle}
    (e : w = t • (z : ℂ)) : dirC w h = z := by
  subst w
  apply Circle.ext
  change ‖t • (z : ℂ)‖⁻¹ • t • (z : ℂ) = _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht,Circle.norm_coe,mul_one,inv_smul_smul₀ ht.ne']

def polar (z : I × Circle) : Disk :=
  ⟨z.1.val • (z.2 : ℂ),by
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg z.1.property.1,Circle.norm_coe,mul_one]
    exact z.1.property.2⟩

lemma polar_c : Continuous polar := by unfold polar; fun_prop

lemma polar_norm (t : I) (z : Circle) : ‖(polar (t,z)).val‖ = t.val := by
  change ‖t.val • (z : ℂ)‖ = _
  rw [norm_smul,Circle.norm_coe,mul_one,Real.norm_eq_abs,abs_of_nonneg t.property.1]

lemma polar_onto : Function.Surjective polar := by
  intro w
  by_cases h : w.val = 0
  · exact ⟨(0,1),Subtype.ext (by simp [polar,h])⟩
  exact ⟨(⟨‖w.val‖,norm_nonneg _,disk_le w⟩,dirC w.val h),Subtype.ext (dirC_scale _ h)⟩

lemma polar_eq {t s : I} {z u : Circle} (h : polar (t,z) = polar (s,u)) :
    t = s ∧ (t = 0 ∨ z = u) := by
  have e : t = s := Subtype.ext (by rw [← polar_norm t z,h,polar_norm])
  subst s
  refine ⟨rfl,or_iff_not_imp_left.mpr fun ht ↦ Circle.ext ?_⟩
  exact smul_right_injective ℂ (show t.val ≠ 0 from fun a ↦ ht (Subtype.ext a))
    (congrArg Subtype.val h)

def zoom (t : I) (w : ℂ) := (1+t.val) • w + (t.val : ℂ)

lemma zoom_c : Continuous (Function.uncurry zoom) := by
  unfold Function.uncurry zoom
  fun_prop

lemma zoom_out (t : I) {w : ℂ} (h : 1 ≤ ‖w‖) : 1 ≤ ‖zoom t w‖ := by
  have a := norm_sub_norm_le ((1+t.val) • w) (-(t.val : ℂ))
  rw [norm_neg,sub_neg_eq_add,norm_smul,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg t.property.1,abs_of_nonneg (by linarith [t.property.1])] at a
  unfold zoom
  nlinarith [t.property.1]

lemma zoom_ray (t : I) : 1 ≤ ‖zoom 1 (polar (t,1)).val‖ := by
  simp [zoom,polar,Complex.real_smul,← Complex.ofReal_one,← Complex.ofReal_add,
    ← Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs]
  exact le_trans (by linarith [t.property.1]) (le_abs_self _)

def angle (z : Circle) : BM q0 (rc ends p0) :=
  ⟨⟨fun q ↦ ⟨⟨fun t ↦ point (zoom 1 (polar (t,z)).val) q,
    point_c.comp ((zoom_c.comp (continuous_const.prodMk
      (polar_c.comp (continuous_id.prodMk continuous_const)).subtype_val)).prodMk continuous_const)⟩,
    by
      rintro t (rfl|rfl)
      · apply point_r
        simp [zoom,polar]
      · apply point_r
        apply zoom_out
        rw [polar_norm]; exact le_rfl⟩,by
      apply rel_cont
      exact point_c.comp ((zoom_c.comp (continuous_const.prodMk
        (polar_c.comp (continuous_snd.prodMk continuous_const)).subtype_val)).prodMk continuous_fst)⟩,
    by rintro _ rfl; exact rel_ext fun _ ↦ point_q _⟩

lemma angle_c : Continuous angle := by
  apply rel_cont
  apply rel_cont
  exact point_c.comp ((zoom_c.comp (continuous_const.prodMk
    (polar_c.comp (continuous_snd.prodMk continuous_fst.fst)).subtype_val)).prodMk continuous_fst.snd)

lemma angle_one : angle 1 = bc q0 (rc ends p0) :=
  rel_ext fun _ ↦ rel_ext fun t ↦ point_r (zoom_ray t) _

def polarBound (z : (I × Circle) × Q) := ends z.1.1 ∨ z.2 = q0

def angled (z : (I × Circle) × Q) := ((angle z.1.2).val z.2).val z.1.1

lemma polar_ht :
    Rht polarBound p0
      (fun z ↦ point (zoom 1 ((polar z.1).val ^ 5)) z.2)
      (fun z ↦ point (zoom 1 (polar z.1).val) z.2) := by
  let r (t s : I) := cut ((1-t.val) * s.val ^ 5 + t.val * s.val)
  have cr : Continuous (Function.uncurry r) := cut_c.comp (by fun_prop)
  have r0 (s : I) : (r 0 s).val = s.val ^ 5 := by
    have h : s.val ^ 5 ≤ 1 := pow_le_one₀ s.property.1 s.property.2
    have he := cut_val (⟨s.val ^ 5,pow_nonneg s.property.1 _,h⟩ : I)
    simp [r,he]
  have r1 (s : I) : r 1 s = s := by simp [r,cut_val]
  have re (t s : I) (h : ends s) : ends (r t s) := by
    rcases h with rfl|rfl
    · left; simp [r,cut_lo]
    · right; apply cut_hi; simp
  apply Rht.trans (g := fun z ↦ angled ((z.1.1,p5 z.1.2),z.2))
  · let H (z : I × (I × Circle) × Q) :=
      ((angle (p5 z.2.1.2)).val z.2.2).val (r z.1 z.2.1.1)
    refine ⟨H,rel_eval (rel_eval (angle_c.comp (p5_c.comp continuous_snd.fst.snd))
      continuous_snd.snd) (cr.comp (continuous_fst.prodMk continuous_snd.fst.fst)),?_,?_,?_⟩
    · rintro ⟨⟨s,z⟩,q⟩
      change point (zoom 1 ((r 0 s).val • (p5 z : ℂ))) q =
        point (zoom 1 ((s.val • (z : ℂ)) ^ 5)) q
      rw [r0,p5,Circle.coe_pow,Complex.real_smul,Complex.real_smul,mul_pow,Complex.ofReal_pow]
    · intro z
      simp [H,angled,r1]
    · rintro t ⟨⟨s,z⟩,q⟩ (e|e)
      · exact ((angle _).val _).property _ (re t s e)
      · change q = q0 at e
        subst q; exact point_q _
  obtain ⟨H,cH,l,u,-⟩ := fourth_pow angle angle_c angle_one q_fourth
  refine ⟨fun z ↦ ((H (z.1,z.2.1.2)).val z.2.2).val z.2.1.1,
    rel_eval (rel_eval (cH.comp (by fun_prop)) continuous_snd.snd) continuous_snd.fst.fst,
    ?_,?_,?_⟩
  · intro z
    dsimp only; rw [l]; rfl
  · intro z
    dsimp only; rw [u]; rfl
  · rintro t ⟨⟨s,z⟩,q⟩ (e|e)
    · exact ((H _).val _).property _ e
    · change q = q0 at e
      subst q
      dsimp only; rw [Rel.base]; rfl

def powDisk (z : Disk × Q) := point (z.1.val ^ 5) z.2

lemma zoom_ht {u : Disk → ℂ} (cu : Continuous u) (e : ∀ w, outer w → 1 ≤ ‖u w‖) :
    Rht bound p0 (fun z ↦ point (u z.1) z.2) (fun z ↦ point (zoom 1 (u z.1)) z.2) := by
  refine ⟨fun z ↦ point (zoom z.1 (u z.2.1)) z.2.2,point_c.comp
    ((zoom_c.comp (continuous_fst.prodMk (cu.comp continuous_snd.fst))).prodMk continuous_snd.snd),
    by simp [zoom],fun _ ↦ rfl,?_⟩
  rintro t ⟨w,q⟩ (h|h)
  · exact point_r (zoom_out t (e w h)) _
  · change q = q0 at h
    subst q; exact point_q _

lemma pow_ht : Rht bound p0 powDisk node := by
  apply Rht.trans (zoom_ht (u := fun w ↦ w.val ^ 5) (by fun_prop) (by
    intro w hw; change ‖w.val‖ = 1 at hw; simp [hw]))
  have b := zoom_ht (u := Subtype.val) continuous_subtype_val (fun _ hw ↦ le_of_eq hw.symm)
  have d : (fun z : Disk × Q ↦ point z.1.val z.2) = node := by funext z; rw [point_id]
  rw [d] at b
  apply Rht.trans _ b.symm
  obtain ⟨H,cH,l,r,e⟩ := polar_ht
  let π (z : I × (I × Circle) × Q) := (z.1,polar z.2.1,z.2.2)
  have cπ : Continuous π :=
    continuous_fst.prodMk ((polar_c.comp continuous_snd.fst).prodMk continuous_snd.snd)
  obtain ⟨G,cG,a⟩ := descend π cπ (by
    rintro ⟨t,w,q⟩; obtain ⟨y,rfl⟩ := polar_onto w; exact ⟨(t,y,q),rfl⟩) H cH (by
    rintro ⟨t,⟨s,z⟩,q⟩ ⟨t',⟨s',z'⟩,q'⟩ eq
    obtain ⟨rfl,ee⟩ := Prod.mk.inj eq
    obtain ⟨ep,rfl⟩ := Prod.mk.inj ee
    obtain ⟨rfl,h⟩ := polar_eq ep
    rcases h with rfl|rfl
    · exact (e _ _ (.inl (.inl rfl))).trans (e _ _ (.inl (.inl rfl))).symm
    · rfl)
  refine ⟨G,cG,?_,?_,?_⟩
  · rintro ⟨w,q⟩
    obtain ⟨y,rfl⟩ := polar_onto w
    exact (a (0,y,q)).trans (l _)
  · rintro ⟨w,q⟩
    obtain ⟨y,rfl⟩ := polar_onto w
    exact (a (1,y,q)).trans (r _)
  · rintro t ⟨w,q⟩ h
    obtain ⟨⟨s,z⟩,rfl⟩ := polar_onto w
    refine (a (t,(s,z),q)).trans (e _ _ ?_)
    rcases h with h|h
    · left; right; exact Subtype.ext ((polar_norm s z).symm.trans h)
    · exact .inr h

end Twist
end


noncomputable section
namespace Twist

open Manifold OMA.S_mo_436667
open scoped ContDiff Topology unitInterval

variable {A B X Y : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace X] [TopologicalSpace Y]

lemma glueClosed [CompactSpace A] [T2Space A] [T2Space X] {p q : A → Prop}
    (cp : IsClosed {a | p a}) (cq : IsClosed {a | q a}) (s : ∀ a, p a ∨ q a)
    {f : Subtype p → X} {g : Subtype q → X} (cf : Continuous f) (cg : Continuous g)
    (e : ∀ a h k, f ⟨a,h⟩ = g ⟨a,k⟩) :
    ∃ F : A → X, Continuous F ∧ (∀ a h, F a = f ⟨a,h⟩) ∧ ∀ a k, F a = g ⟨a,k⟩ := by
  have : CompactSpace (Subtype p) := isCompact_iff_compactSpace.mp cp.isCompact
  have : CompactSpace (Subtype q) := isCompact_iff_compactSpace.mp cq.isCompact
  obtain ⟨F,cF,l,r⟩ := cover_lift continuous_subtype_val continuous_subtype_val
    Subtype.val_injective Subtype.val_injective (by
      intro a
      rcases s a with h|k
      · exact .inl ⟨⟨a,h⟩,rfl⟩
      · exact .inr ⟨⟨a,k⟩,rfl⟩) cf cg (by
        rintro ⟨a,h⟩ ⟨b,k⟩ (rfl : a = b)
        exact e _ _ _)
  exact ⟨F,cF,fun a h ↦ l ⟨a,h⟩,fun a k ↦ r ⟨a,k⟩⟩

abbrev Dom := Circle × Disk × Q

def shift (t : I) (a : Dom) : ℂ :=
  (1+3*t.val) • (a.2.1.val ^ 5) - (2*t.val) • (a.1 : ℂ)

lemma shift_c : Continuous (Function.uncurry shift) := by unfold Function.uncurry shift; fun_prop

lemma shift_out (t : I) (a : Dom) (h : outer a.2.1) : 1+t.val ≤ ‖shift t a‖ := by
  unfold shift
  apply le_trans _ (norm_sub_norm_le _ _)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (by linarith [t.property.1]),abs_of_nonneg (by linarith [t.property.1]),
    Circle.norm_coe,norm_pow,show ‖a.2.1.val‖ = 1 from h]
  linarith

def delta (a : Dom) := shift 1 a

lemma delta_c : Continuous delta := shift_c.comp (continuous_const.prodMk continuous_id)

def ray (t : I) (a : Dom) := (2:ℝ) • (a.1 : ℂ) +
  ((1-t.val) * (cut (3-2*‖delta a‖)).val) • delta a

lemma ray_c : Continuous (Function.uncurry ray) := by
  have := delta_c
  have := cut_c
  unfold Function.uncurry ray
  fun_prop

lemma ray_ne (t : I) (a : Dom) : ray t a ≠ 0 := by
  intro h
  have e := congrArg norm (eq_neg_of_add_eq_zero_left h)
  rw [norm_neg,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    Circle.norm_coe,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) (cut (3-2*‖delta a‖)).property.1)] at e
  by_cases v : 3-2*‖delta a‖ ≤ 0
  · rw [cut_lo v] at e
    norm_num at e
  have h₁ := (cut (3-2*‖delta a‖)).property
  have h₂ : (1-t.val) * (cut (3-2*‖delta a‖)).val ≤ 1 := by nlinarith [t.property.1,h₁.1,h₁.2]
  nlinarith [norm_nonneg (delta a)]

def theta (t : I) (a : Dom) := dirC (ray t a) (ray_ne t a)

lemma theta_c : Continuous (Function.uncurry theta) := dirC_c ray_c (fun _ ↦ ray_ne _ _)

lemma theta_one (a) : theta 1 a = a.1 :=
  dirC_eq _ (t := 2) (by norm_num) (by simp [ray])

lemma theta_out (t a) (h : outer a.2.1) : theta t a = a.1 := by
  have he : 1+(1:I).val ≤ ‖delta a‖ := shift_out 1 a h
  norm_num at he
  apply dirC_eq _ (t := 2) (by norm_num)
  simp [ray,cut_lo (show 3-2*‖delta a‖ ≤ 0 by linarith)]

def inside (a : Dom) := ‖delta a‖ ≤ 1

lemma ray_in (a : Dom) (h : inside a) : ray 0 a = (4:ℝ) • (a.2.1.val ^ 5) := by
  change ‖delta a‖ ≤ 1 at h
  rw [ray,cut_hi (by linarith)]
  norm_num [delta,shift,Complex.real_smul]

lemma in_ne (a : Dom) (h : inside a) : a.2.1.val ≠ 0 := by
  intro e
  apply ray_ne 0 a
  simp [ray_in a h,e]

def branch (a : Subtype inside) := dirC a.val.2.1.val (in_ne _ a.property)

lemma branch_c : Continuous branch := dirC_c (by fun_prop) (fun a ↦ in_ne _ a.property)

lemma branch_eq (a : Subtype inside) : p5 (branch a) = theta 0 a.val := by
  symm
  apply dirC_eq _ (t := 4 * ‖a.val.2.1.val‖ ^ 5)
  · have := norm_pos_iff.mpr (in_ne _ a.property)
    positivity
  rw [ray_in _ a.property,mul_smul,p5,Circle.coe_pow,Complex.real_smul,Complex.real_smul,Complex.real_smul,
    Complex.ofReal_pow,← mul_pow,← Complex.real_smul,← Complex.real_smul,← Complex.real_smul]
  rw [show ‖a.val.2.1.val‖ • (branch a : ℂ) = a.val.2.1.val from dirC_scale _ _]

def place (t : I) (a : Dom) := point (shift t a) a.2.2

lemma place_c : Continuous (Function.uncurry place) :=
  point_c.comp (shift_c.prodMk continuous_snd.snd.snd)

lemma place_b (t a) (h : bound a.2) : place t a = p0 := by
  rcases h with h|h
  · exact point_r (by linarith [shift_out t a h,t.property.1]) _
  · unfold place
    rw [show a.2.2 = q0 from h,point_q]

def guide (u : Circle → K) (z : I × Dom) := inc u (ka (theta z.1 z.2))

lemma guide_c (u) : Continuous (guide u) := (inc_c u).comp (ka_c.comp theta_c)

def down (z : I × Dom) := sheet ka (theta z.1 z.2, place 1 z.2)

lemma fixed_c : Continuous (place 1) := by
  unfold place
  exact point_c.comp (delta_c.prodMk continuous_snd.snd)

lemma down_c : Continuous down := by
  unfold down
  apply (sheet_c ka).comp
  apply Continuous.prodMk
  · exact theta_c
  · exact fixed_c.comp continuous_snd

lemma down_e (t a) (h : bound a.2) : down (t,a) = guide ka (t,a) := by
  simp [down,place_b _ a h,sheet_e,guide]

lemma raw_ex {f : New → Old} (hf : Projection f) :
    ∃ F : Dom → New, Continuous F ∧ (∀ a, f (F a) = down (0,a)) ∧
      ∀ a, bound a.2 → F a = guide ka5 (0,a) := by
  let L (a : Subtype inside) := sheet ka5 (branch a,place 1 a.val)
  have cL : Continuous L := by
    unfold L
    apply (sheet_c ka5).comp
    exact branch_c.prodMk (fixed_c.comp continuous_subtype_val)
  let R (a : Dom) := guide ka5 (0,a)
  have cR : Continuous R := (guide_c ka5).comp ((continuous_const (y := (0:I))).prodMk continuous_id)
  have e (a) (h : inside a) (p : place 1 a = p0) : L ⟨a,h⟩ = R a := by
    simp only [L,R,p,sheet_e,ka5,Function.comp_apply,branch_eq,guide]
  obtain ⟨F,cF,l,r⟩ := glueClosed (p := inside) (q := fun a ↦ 1 ≤ ‖delta a‖)
    (isClosed_le delta_c.norm continuous_const) (isClosed_le continuous_const delta_c.norm)
    (fun _ ↦ le_total _ _) cL (cR.comp continuous_subtype_val)
    (fun a h k ↦ e a h (point_r k _))
  refine ⟨F,cF,?_,?_⟩
  · intro a
    rcases le_total ‖delta a‖ 1 with h|h
    · rw [l _ h]
      simp [L,hf.layer,up5,down]
      rw [branch_eq ⟨a,h⟩]
    · rw [r _ h]
      have d : place 1 a = p0 := point_r h _
      simp [R,guide,hf.base,down,d,sheet_e]
  · intro a h
    rcases le_total ‖delta a‖ 1 with k|k
    · exact (l a k).trans (e a k (place_b 1 a h))
    · exact r a k

def bdIn : Circle × Subtype bound → Dom := Prod.map id Subtype.val

lemma bdIn_h : Hep bdIn := Hep.prod (Ndr.incl (p := bound) (outer_ndr.union q0_w.ndr isClosed_singleton))
lemma bdIn_c : Continuous bdIn := by unfold bdIn; fun_prop
lemma bdIn_i : Function.Injective bdIn :=
  Function.Injective.prodMap Function.injective_id Subtype.val_injective

lemma transfer_raw {f} (hf : Projection f) :
    ∃ s : Old → New, Continuous s ∧ (∀ k, s (inc ka k) = inc ka5 k) ∧
      ∃ G : I × Dom → Old, Continuous G ∧
      (∀ a, G (0,a) = f (s (sheet ka (a.1,node a.2)))) ∧
      (∀ a, G (1,a) = sheet ka (a.1,place 1 a)) ∧
      ∀ t a, bound a.2 → G (t,a) = inc ka (ka a.1) := by
  obtain ⟨F,cF,l,r⟩ := raw_ex hf
  obtain ⟨H,cH,u,v⟩ := bdIn_h F _ cF
    ((guide_c ka5).comp (continuous_fst.prodMk (bdIn_c.comp continuous_snd)))
    (fun z ↦ r _ z.2.property)
  have e (t a) (ha : bound a.2) : H (t,a) = guide ka5 (t,a) := v t (a.1,⟨a.2,ha⟩)
  obtain ⟨T,cT,m,n⟩ := crush_lift (p := bound)
    (cH.comp ((continuous_const (y := (1:I))).prodMk continuous_id)) ((inc_c ka5).comp ka_c)
    (by intro z a h; simp [e 1 (z,a) h,guide,theta_one])
  obtain ⟨s,cs,b,d⟩ := Glue.lift (f := ka) (g := j) (inc_c ka5) cT (fun z ↦ (m z).symm)
  obtain ⟨G,cG,x,y,w⟩ := bdIn_h.same bdIn_c bdIn_i (hf.cont.comp cH) down_c
    (by simp [u,l]) (by
      intro t z
      have ha : bound (bdIn z).2 := z.2.property
      simp [e t _ ha,down_e t _ ha,guide,hf.base])
  have a (z) : s (sheet ka (z.1,node z.2)) = H (1,z) :=
    (d (z.1,node z.2)).trans (n _ _)
  refine ⟨s,cs,b,G,cG,fun z ↦ by simp [x,a],fun z ↦ by simp [y,down,theta_one],?_⟩
  intro t z hz
  exact (show G (t,z) = f (H (1,z)) from w t (z.1,⟨z.2,hz⟩)).trans
    (by simp [e 1 z hz,guide,hf.base,theta_one])

lemma total_ht {u : Circle → K} [T2Space X] {f g : Total u → X} {i : K → X}
    (ci : Continuous i) (a : ∀ k, f (inc u k) = i k) (b : ∀ k, g (inc u k) = i k)
    {H : I × Dom → X} (cH : Continuous H)
    (l : ∀ z, H (0,z) = f (sheet u (z.1,node z.2)))
    (r : ∀ z, H (1,z) = g (sheet u (z.1,node z.2)))
    (e : ∀ t z, bound z.2 → H (t,z) = i (u z.1)) (cu : Continuous u) : Ht f g := by
  obtain ⟨G,cG,m,n⟩ := crush_lift (p := bound)
    (cH.comp (show Continuous (fun z : (I × Circle) × Disk × Q ↦ (z.1.1,z.1.2,z.2)) by fun_prop))
    (ci.comp (cu.comp continuous_snd)) (fun _ _ h ↦ e _ _ h)
  refine Glue.ht (f := u) (g := j) (ci.comp continuous_snd)
    (cG.comp (show Continuous (fun z : I × Circle × P ↦ ((z.1,z.2.1),z.2.2)) by fun_prop))
    (fun t z ↦ (m (t,z)).symm) (fun k ↦ (a k).symm) ?_ (fun k ↦ (b k).symm) ?_
  · rintro ⟨z,p⟩
    obtain ⟨w,rfl⟩ := node_onto p
    exact (n (0,z) w).trans (l (z,w))
  · rintro ⟨z,p⟩
    obtain ⟨w,rfl⟩ := node_onto p
    exact (n (1,z) w).trans (r (z,w))

lemma transfer {f} (hf : Projection f) :
    ∃ s : Old → New, Continuous s ∧ Ht (f ∘ s) id := by
  obtain ⟨s,cs,b,G,cG,x,y,w⟩ := transfer_raw hf
  obtain ⟨H,cH,l,r,e⟩ := pow_ht
  let J (z : I × Dom) := if z.1.val ≤ 1/2 then place (cut (1-2*z.1.val)) z.2
    else H (cut (2*z.1.val-1),z.2.2)
  have cc := cut_c
  have cJ : Continuous J := by
    apply Continuous.if_le _ (by fun_prop) (by fun_prop) continuous_const
    · intro z h
      rw [cut_lo (by linarith),cut_lo (by linarith),l]
      simp [place,shift,powDisk]
    · have h : Continuous (fun z : I × Dom ↦ shift (cut (1-2*z.1.val)) z.2) := by
        unfold shift
        fun_prop
      exact point_c.comp (h.prodMk continuous_snd.snd.snd)
  have j0 (z) : J (0,z) = place 1 z := by norm_num [J,cut_hi]
  have j1 (z) : J (1,z) = node z.2 := by norm_num [J,cut_hi,r]
  have jb (t z) (h : bound z.2) : J (t,z) = p0 := by
    unfold J
    split
    · exact place_b _ _ h
    · exact e _ _ h
  obtain ⟨T,cT,m,n⟩ := crush_lift (p := bound)
    (cG.comp ((continuous_const (y := (1:I))).prodMk continuous_id)) ((inc_c ka).comp ka_c)
    (fun z a h ↦ w 1 (z,a) h)
  obtain ⟨v,cv,d,k⟩ := Glue.lift (f := ka) (g := j) (inc_c ka) cT (fun z ↦ (m z).symm)
  have a (z : Dom) : G (1,z) = v (sheet ka (z.1,node z.2)) :=
    ((k (z.1,node z.2)).trans (n _ _)).symm
  refine ⟨s,cs,(total_ht (inc_c ka) (fun z ↦ by simp [b,hf.base]) d cG x a w ka_c).trans ?_⟩
  apply total_ht (inc_c ka) d (fun _ ↦ rfl)
    ((sheet_c ka).comp (continuous_snd.fst.prodMk cJ)) _ _ _ ka_c
  · intro z
    simp [j0,← a,y]
  · simp [j1]
  · intro t z h
    simp [jb _ _ h,sheet_e]

end Twist
end


noncomputable section
namespace Twist

open Manifold OMA.S_mo_436667
open scoped ContDiff Topology unitInterval

variable {X : Type} [TopologicalSpace X]

lemma turn_cov : IsCoveringMap turn :=
  Circle.isCoveringMap_exp.comp_homeomorph (Homeomorph.mulRight₀ _ Real.two_pi_pos.ne')

lemma turn_lift {H : I × X → Circle} (c : Continuous H) (l : ∀ x, H (0,x) = 1) :
    ∃ R : I × X → ℝ, Continuous R ∧ (∀ x, R (0,x) = 0) ∧ ∀ z, turn (R z) = H z := by
  let h : C(I × X,Circle) := ⟨H,c⟩
  let f := ContinuousMap.const X (0 : ℝ)
  have e (x) : h (0,x) = turn (f x) := (l x).trans (by simp [f,turn])
  exact ⟨_,(turn_cov.liftHomotopy h f e).continuous,turn_cov.liftHomotopy_zero h f e,
    congrFun (turn_cov.liftHomotopy_lifts h f e)⟩

lemma turn_uniq [PreconnectedSpace X] {f g : X → ℝ} (a : Continuous f) (b : Continuous g)
    (d : ∀ x, turn (f x) = turn (g x)) (x) (e : f x = g x) : f = g :=
  turn_cov.eq_of_comp_eq a b (funext d) x e

lemma turn_int {r : ℝ} (h : 0 ≤ r) (e : turn r = 1) : ∃ n : ℕ, r = n := by
  obtain ⟨k,hk⟩ := turn_eq.mp (e.trans (show 1 = turn 0 by simp [turn]))
  rw [zero_add] at hk
  have hk' : 0 ≤ k := by exact_mod_cast (hk ▸ h : (0 : ℝ) ≤ k)
  exact ⟨k.toNat,by rw [hk]; exact_mod_cast (Int.toNat_of_nonneg hk').symm⟩

lemma turn_mul (n : ℕ) (r : ℝ) : turn (n * r) = turn r ^ n := by
  induction n with
  | zero => simp [turn]
  | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,turn_add,ih,pow_succ]

def chord (z : ℝ × Circle) : ℂ :=
  (1-z.1) • z.2.val + z.1 • (p5 z.2).val

lemma chord_c : Continuous chord := by unfold chord; have := p5_c; fun_prop

lemma phases (n : ℕ) :
    ∃ F : ℝ × Circle → ℂ, Continuous F ∧
      (∀ r z, 0 ≤ r → r ≤ 1 → F (r,z) = chord (r,z)) ∧
      ∀ (r : ℝ) z, 0 ≤ r → r ≤ n → F (r+1,z) = F (r,p5 z) := by
  induction n with
  | zero =>
    refine ⟨_,chord_c,fun _ _ _ _ ↦ rfl,fun r z h k ↦ ?_⟩
    have : r = 0 := le_antisymm (by simpa using k) h
    simp [this,chord]
  | succ n ih =>
    obtain ⟨F,cF,l,r⟩ := ih
    let G (z : ℝ × Circle) := if z.1 ≤ 1 then chord z else F (z.1-1,p5 z.2)
    have cG : Continuous G := by
      have := p5_c
      apply Continuous.if_le chord_c (by fun_prop) continuous_fst continuous_const
      rintro ⟨s,z⟩ (h : s = 1)
      change chord (s,z) = F (s-1,p5 z)
      simp [h,l 0 _ le_rfl zero_le_one,chord]
    have d (s : ℝ) z (h : 0 ≤ s) : G (s+1,z) = F (s,p5 z) := by
      rcases h.eq_or_lt with e|e
      · rw [← e]; simp [G,l 0 _ le_rfl zero_le_one,chord]
      · simp [G,show ¬s+1 ≤ 1 by linarith]
    refine ⟨G,cG,fun s z _ h ↦ if_pos h,fun s z h k ↦ ?_⟩
    rw [d s z h]
    by_cases w : s ≤ 1
    · exact (l s _ h w).trans (if_pos w).symm
    · have a := r (s-1) (p5 z) (by linarith) (by push_cast at k; linarith)
      rw [sub_add_cancel] at a
      exact a.trans (if_neg w).symm

structure Clock (τ : New → Circle) : Prop where
  cont : Continuous τ
  base : ∀ z, τ (inc ka5 (ka z)) = 1
  side : ∀ t z, τ (inc ka5 (kb (t,z))) = turn (-t.val)
  layer : ∀ z, τ (sheet ka5 z) = 1

lemma clock_ex : ∃ τ, Clock τ := by
  obtain ⟨u,cu,l,r⟩ := Glue.lift (f := kf) (g := kg) (continuous_const (y := (1 : Circle)))
    (turn_c.comp (show Continuous (fun z : I × Circle ↦ -z.1.val) by fun_prop))
    (by
      rintro (z|z)
      · simp [kg,turn]
      · have a : turn (-1) = turn 0 := turn_eq.mpr ⟨-1,by simp⟩
        simpa [kg] using (a.trans (show turn 0 = 1 by simp [turn])).symm)
  obtain ⟨τ,cτ,a,b⟩ := Glue.lift (f := ka5) (g := j) cu
    (continuous_const (y := (1 : Circle))) (fun z ↦ l _)
  exact ⟨τ,cτ,fun z ↦ (a _).trans (l _),fun t z ↦ (a _).trans (r _),b⟩

abbrev Height (n : ℕ) := Set.Icc (0 : ℝ) (n : ℝ)

lemma phase_ex {τ} (h : Clock τ) (n : ℕ) :
    ∃ F : Height n × New → ℂ, Continuous F ∧
      (∀ r y, turn r.val = τ y → ‖F (r,y)‖ = 1) ∧
      ∀ r z p (m : ℕ), r.val = (m : ℝ) → F (r,sheet ka5 (z,p)) = ((z ^ (5^(m+1)) : Circle) : ℂ) := by
  obtain ⟨A,cA,l,r⟩ := phases n
  have d (m : ℕ) (e : (m : ℝ) ≤ n+1) (z : Circle) :
      A (m,z) = ((z ^ (5^m) : Circle) : ℂ) := by
    induction m generalizing z with
    | zero => simpa [chord] using l 0 z le_rfl zero_le_one
    | succ m ih =>
      push_cast at e ⊢
      rw [r _ _ (by positivity) (by linarith),ih (by linarith)]
      simp [p5,pow_succ',pow_mul]
  obtain ⟨B,cB,ba,bb⟩ := Glue.liftP (f := kf) (g := kg)
    (p := fun z : Height n × Circle ↦ A (z.1.val,z.2))
    (q := fun z : Height n × I × Circle ↦ A (z.1.val+z.2.1.val,z.2.2))
    (by fun_prop) (by fun_prop) (by
      rintro s (z|z)
      · simp [kg,kf]
      · exact (r _ _ s.property.1 s.property.2).symm)
  obtain ⟨F,cF,fa,fb⟩ := Glue.liftP (f := ka5) (g := j) cB
    (q := fun z : Height n × Circle × P ↦ A (z.1.val,p5 z.2.1))
    (by have := p5_c; fun_prop) (fun _ _ ↦ ba _ _)
  have norm (s) z (e : turn s = 1) (a : 0 ≤ s) (b : s ≤ (n : ℝ)+1) : ‖A (s,z)‖ = 1 := by
    obtain ⟨m,rfl⟩ := turn_int a e
    rw [d m b,Circle.norm_coe]
  refine ⟨F,cF,?_,?_⟩
  · intro s y e
    rcases Glue.cases y with ⟨k,rfl⟩|⟨z,rfl⟩
    · rw [fa]
      rcases Glue.cases k with ⟨z,rfl⟩|⟨⟨t,z⟩,rfl⟩
      · rw [ba]
        exact norm _ _ (e.trans (h.base _)) s.property.1 (by linarith [s.property.2])
      · rw [bb]
        apply norm
        · rw [turn_add,e.trans (h.side _ _),← turn_add,neg_add_cancel]; simp [turn]
        · exact add_nonneg s.property.1 t.property.1
        · exact add_le_add s.property.2 t.property.2
    · rw [fb]
      exact norm _ _ (e.trans (h.layer _)) s.property.1 (by linarith [s.property.2])
  · intro s z p m e
    unfold sheet
    rw [fb,e,d m (by linarith [s.property.2])]
    simp [p5,pow_succ',pow_mul]

lemma Glue.conn {U A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [ConnectedSpace A] [ConnectedSpace B] (f : U → A) (g : U → B) (u : U) :
    ConnectedSpace (Glue f g) := by
  have e : Set.range (a f g) ∪ Set.range (b f g) = Set.univ := by
    ext z
    simpa [Set.mem_range,eq_comm] using (cases z)
  have c := IsConnected.union (s := Set.range (a f g)) (t := Set.range (b f g)) ⟨_,⟨f u,rfl⟩,g u,(ab f g u).symm⟩
    (isConnected_range (ac f g)) (isConnected_range (bc f g))
  rw [e] at c
  exact connectedSpace_iff_univ.mpr c

instance q_conn : ConnectedSpace Q := Glue.conn _ _ (⟨(0,0),.inl (.inl rfl)⟩ : Frame)

instance p_conn : ConnectedSpace P := by
  have : ConnectedSpace Disk := (show Function.Surjective cap from
    fun w ↦ ⟨w.val,cap_id w⟩).connectedSpace cap_c
  exact node_onto.connectedSpace node_c

instance k_conn : ConnectedSpace K := Glue.conn _ _ (.inl 1)
instance tot_conn (u) : ConnectedSpace (Total u) := Glue.conn _ _ 1

def Branch (z : Circle) (p : P) := sheet ka5 (z,p)

lemma Branch_c (z : Circle) : Continuous (Branch z) :=
  (sheet_c ka5).comp (continuous_const.prodMk continuous_id)

theorem clash {f} (b : Projection f) {g : Old → New} (e : Ht (g ∘ f) id)
    {z : Circle} (d : p5 z = 1) :
    ∃ H : I × P → New, Continuous H ∧ (∀ p, H (0,p) = Branch 1 p) ∧
      (∀ p, H (1,p) = Branch z p) ∧ ∀ t, H (t,p0) = Branch 1 p0 := by
  obtain ⟨F,cF,l,r⟩ := e
  have w : p5 1 = 1 := by simp [p5]
  obtain ⟨H,cH,a,k,m⟩ := Hep.same p0_w (continuous_const (y := p0))
    (fun _ _ _ ↦ Subsingleton.elim _ _)
    (cF.comp (continuous_fst.prodMk ((Branch_c 1).comp continuous_snd)))
    (cF.comp (continuous_fst.prodMk ((Branch_c z).comp continuous_snd)))
    (by intro p; simp only [Function.comp_apply,l,Branch,b.layer,up5,d,w])
    (by intro t u; change F (t,sheet ka5 (1,p0)) = F (t,sheet ka5 (z,p0)); simp only [sheet_e,ka5,Function.comp_apply,d,w])
  exact ⟨H,cH,fun p ↦ (a p).trans (r _),fun p ↦ (k p).trans (r _),
    fun t ↦ (m t ()).trans (r _)⟩

lemma turn_edges {R : I × P → ℝ} (c : Continuous R) (l : ∀ p, R (0,p) = 0)
    (r : ∀ p, turn (R (1,p)) = 1) (d : ∀ t, turn (R (t,p0)) = 1) :
    ∀ p, R (1,p) = 0 := by
  have w := turn_uniq (c.comp (continuous_id.prodMk (continuous_const (y := p0))))
    (continuous_const (y := 0)) (fun t ↦ (d t).trans (by simp [turn])) 0 (l p0)
  exact congrFun (turn_uniq (c.comp ((continuous_const (y := 1)).prodMk continuous_id))
    (continuous_const (y := 0)) (fun p ↦ (r p).trans (by simp [turn])) p0 (congrFun w 1))

lemma height_ex {τ} (h : Clock τ) {z : Circle} {H : I × P → New}
    (c : Continuous H) (a : ∀ p, H (0,p) = Branch 1 p)
    (b : ∀ p, H (1,p) = Branch z p) (d : ∀ t, H (t,p0) = Branch 1 p0) :
    ∃ (n m : ℕ) (R : I × P → Height n), Continuous R ∧
      (∀ x, turn (R x).val = τ (H x)) ∧
      (∀ p, (R (0,p)).val = (m : ℝ)) ∧ (∀ p, (R (1,p)).val = (m : ℝ)) ∧
      ∀ t, (R (t,p0)).val = (m : ℝ) := by
  obtain ⟨S,cS,l,r⟩ := turn_lift (h.cont.comp c)
    (fun p ↦ by simp only [Function.comp_apply,a,Branch,h.layer])
  have e (t) : turn (S (t,p0)) = 1 := by rw [r,Function.comp_apply,d]; exact h.layer _
  have w := turn_edges cS l (fun p ↦ by rw [r,Function.comp_apply,b]; exact h.layer _) e
  have v := turn_uniq (cS.comp (continuous_id.prodMk (continuous_const (y := p0))))
    (continuous_const (y := 0)) (fun t ↦ (e t).trans (by simp [turn])) 0 (l p0)
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn cS.continuousOn
  obtain ⟨m,hm⟩ := exists_nat_gt C
  have i (x) : S x + (m : ℝ) ∈ Height (m+m) := by
    have u := hC x (Set.mem_univ _)
    rw [Real.norm_eq_abs,abs_le] at u
    constructor <;> push_cast <;> linarith
  exact ⟨m+m,m,fun x ↦ ⟨_,i x⟩,by fun_prop,fun x ↦
    (turn_eq.mpr ⟨m,by simp⟩).trans (r x),
    fun p ↦ by simp [l],fun p ↦ by simp [w],
    fun t ↦ by simp [show S (t,p0) = 0 from congrFun v t]⟩

end Twist
end


noncomputable section
namespace Twist

open Manifold OMA.S_mo_436667
open scoped ContDiff Topology unitInterval

variable {X Y U A B : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace U] [TopologicalSpace A] [TopologicalSpace B]

lemma Glue.sep [CompactSpace U] [CompactSpace B] [T2Space B]
    {f : U → A} {g : U → B} (cg : Continuous g)
    {y : B} (hy : y ∉ Set.range g) :
    (∀ x, a f g x ≠ b f g y) ∧ ∀ z, b f g z = b f g y → z = y := by
  have c := (isCompact_range cg).isClosed
  have w (s : Set B) (cs : IsClosed s) (d : y ∉ s) :
      ∃ k : Glue f g → ℝ, (∀ x, k (a f g x) = 0) ∧
        (∀ z ∈ s, k (b f g z) = 0) ∧ k (b f g y) = 1 := by
    obtain ⟨h,l,r,-⟩ := exists_continuous_zero_one_of_isClosed (c.union cs)
      (isClosed_singleton (x := y)) (Set.disjoint_singleton_right.mpr (by simp [hy,d]))
    obtain ⟨k,-,i,j⟩ := lift (f := f) (g := g) (continuous_const (y := (0 : ℝ)))
      h.continuous (fun u ↦ (l (.inl ⟨u,rfl⟩)).symm)
    exact ⟨k,i,fun z hz ↦ (j z).trans (l (.inr hz)),(j y).trans (r rfl)⟩
  constructor
  · intro x e
    obtain ⟨k,l,-,r⟩ := w _ c hy
    exact zero_ne_one ((l x).symm.trans ((congrArg k e).trans r))
  · intro z e
    by_contra h
    obtain ⟨k,-,l,r⟩ := w {z} isClosed_singleton (show y ≠ z from Ne.symm h)
    exact zero_ne_one ((l z rfl).symm.trans ((congrArg k e).trans r))

abbrev Fib (F : X → Y) (i : A → Y) := {z : X × A // F z.1 = i z.2}

lemma fib_comp [CompactSpace X] [CompactSpace A] [T2Space Y]
    {F : X → Y} {i : A → Y} (c : Continuous F) (d : Continuous i) :
    CompactSpace (Fib F i) :=
  isCompact_iff_compactSpace.mp (isClosed_eq (c.comp continuous_fst)
    (d.comp continuous_snd)).isCompact

lemma Glue.pull [CompactSpace X] [T2Space X] [CompactSpace A] [CompactSpace B]
    [T2Space B] [CompactSpace U] {f : U → A} {g : U → B} (cg : Continuous g)
    {F : X → Glue f g} (c : Continuous F) {k : Fib F (b f g) → Y} (ck : Continuous k)
    {y : Y} (e : ∀ z, z.val.2 ∈ Set.range g → k z = y) :
    ∃ h : X → Y, Continuous h ∧ ∀ x z (a : F x = b f g z), h x = k ⟨(x,z),a⟩ := by
  have := fib_comp c (ac f g)
  have := fib_comp c (bc f g)
  let p := Sum.elim (fun z : Fib F (a f g) ↦ z.val.1) (fun z : Fib F (b f g) ↦ z.val.1)
  let q := Sum.elim (fun _ : Fib F (a f g) ↦ y) k
  have cp : Continuous p := continuous_sum_dom.mpr
    ⟨continuous_subtype_val.fst,continuous_subtype_val.fst⟩
  have cq : Continuous q := continuous_sum_dom.mpr ⟨continuous_const,ck⟩
  have sp : Function.Surjective p := by
    intro x
    rcases cases (F x) with ⟨z,h⟩|⟨z,h⟩
    · exact ⟨.inl ⟨(x,z),h⟩,rfl⟩
    · exact ⟨.inr ⟨(x,z),h⟩,rfl⟩
  have w (x) (z : A) (u : B) (a : F x = Glue.a f g z) (d : F x = b f g u) :
      k ⟨(x,u),d⟩ = y := by
    apply e
    by_contra h
    exact (sep cg h).1 z (a.symm.trans d)
  obtain ⟨h,ch,l⟩ := descend p cp sp q cq (by
    rintro (⟨⟨x,z⟩,a⟩|⟨⟨x,z⟩,a⟩) (⟨⟨x',u⟩,d⟩|⟨⟨x',u⟩,d⟩) (r : x = x') <;> subst x'
    · rfl
    · exact (w x z u a d).symm
    · exact w x u z d a
    · by_cases b : z = u
      · subst u; rfl
      have m : z ∈ Set.range g := by
        by_contra h
        exact b ((sep cg h).2 u (d.symm.trans a)).symm
      have n : u ∈ Set.range g := by
        by_contra h
        exact b ((sep cg h).2 z (a.symm.trans d))
      exact (e _ m).trans (e _ n).symm)
  exact ⟨h,ch,fun x z a ↦ l (.inr ⟨(x,z),a⟩)⟩

lemma choose_sheet {r : X → ℝ} {z : X → Circle} (cr : Continuous r) (cz : Continuous z)
    (n m d : ℕ) (hd : 0 < d) (a : ∀ x, ∃ j : ℕ, j ≤ n ∧ r x = j)
    (b : ∀ x, r x = m → z x ^ d = 1) :
    IsClopen {x | r x = m ∧ z x = 1} := by
  have s := ((Set.finite_Iic n).image (Nat.cast : ℕ → ℝ)).sdiff (t := {(m : ℝ)})
  have t := (Polynomial.finite_setOfPred_isRoot
    (Polynomial.X_pow_sub_C_ne_zero hd (1 : ℂ))).sdiff (t := {1})
  refine ⟨(isClosed_eq cr (continuous_const (y := (m : ℝ)))).inter
    (isClosed_eq cz (continuous_const (y := 1))),?_⟩
  convert (s.isClosed.preimage cr).isOpen_compl.inter
    (t.isClosed.preimage (continuous_subtype_val.comp cz)).isOpen_compl using 1
  ext x
  obtain ⟨j,hj,ej⟩ := a x
  have v : r x ∈ Nat.cast '' Set.Iic n := ⟨j,hj,ej.symm⟩
  by_cases e : r x = m
  · have w : (z x).val ^ d = 1 := by rw [← Circle.coe_pow,b x e]; rfl
    simp [e,Polynomial.IsRoot,← Circle.coe_inj]
    change _ ↔ (z x).val ^ d - 1 = 0 → (z x).val = 1
    simp [w]
  · simp [v,e]

lemma collapse {z : Circle} (hz : p5 z = 1) (ne : z ≠ 1) {H : I × P → New}
    (c : Continuous H) (a : ∀ p, H (0,p) = Branch 1 p)
    (b : ∀ p, H (1,p) = Branch z p) (d : ∀ t, H (t,p0) = Branch 1 p0) :
    Ht id (fun _ : P ↦ p0) := by
  classical
  obtain ⟨τ,h⟩ := clock_ex
  obtain ⟨n,m,R,cR,tR,lR,rR,dR⟩ := height_ex h c a b d
  obtain ⟨F,cF,nF,eF⟩ := phase_ex h n
  let J (x : I × P) : Circle := ⟨F (R x,H x),show dist _ (0 : ℂ) = 1 by rw [dist_zero_right]; exact nF _ _ (tR x)⟩
  have cJ : Continuous J := (cF.comp (cR.prodMk c)).subtype_mk _
  let D := 5^(m+1)
  have hD : 0 < D := by unfold D; positivity
  have j (x u p) (e : H x = sheet ka5 (u,p)) (v : (R x).val = (m : ℝ)) :
      J x = u ^ D := Circle.ext (by
    change F (R x,H x) = _
    rw [e]; exact eF _ _ _ m v)
  obtain ⟨S,cS,lS,tS⟩ := turn_lift cJ (fun p ↦ by rw [j _ _ _ (a p) (lR p),one_pow])
  have rS := turn_edges cS lS (fun p ↦ by
    rw [tS,j _ _ _ (b p) (rR p)]
    simp [D,pow_succ',pow_mul,show z^5 = 1 from hz])
    (fun t ↦ by rw [tS,j _ _ _ (d t) (dR t),one_pow])
  let r (x : Fib H (sheet ka5)) := (R x.val.1).val
  let u (x : Fib H (sheet ka5)) := x.val.2.1 / turn (S x.val.1 / D)
  have cr : Continuous r := by unfold r; fun_prop
  have cu : Continuous u := by unfold u; have := turn_c; fun_prop
  have cl := choose_sheet cr cu n m D hD (fun x ↦ by
    have v := tR x.val.1
    rw [x.property,h.layer] at v
    obtain ⟨i,hi⟩ := turn_int (R x.val.1).property.1 v
    refine ⟨i,?_,hi⟩
    exact_mod_cast (hi ▸ (R x.val.1).property.2 : (i : ℝ) ≤ n))
    (fun x e ↦ by
      unfold u
      rw [div_pow,← turn_mul,mul_div_cancel₀ _ (by positivity : (D : ℝ) ≠ 0),
        tS,j _ _ _ x.property e,div_self'])
  let k (x : Fib H (sheet ka5)) := if r x = m ∧ u x = 1 then x.val.2.2 else p0
  have ck : Continuous k := Continuous.if (by rw [cl.frontier_eq]; simp)
    continuous_subtype_val.snd.snd continuous_const
  obtain ⟨L,cL,w⟩ := Glue.pull j_c c ck (y := p0) (by
    rintro ⟨⟨x,y⟩,h⟩ ⟨t,ht⟩
    change Twist.j t = y at ht
    subst y
    simp [k,Twist.j])
  refine ⟨L,cL,fun p ↦ (w _ _ (a p)).trans ?_,fun p ↦ (w _ _ (b p)).trans ?_⟩
  · simp [k,r,u,lS,lR,turn]
  · simp [k,u,rS,turn,ne]

def Bad (X : Type) [TopologicalSpace X] : Prop :=
  ∃ f s : X → X, Continuous f ∧ Continuous s ∧ Stable f ∧ Ht (f ∘ s) id ∧
    ∀ g : X → X, Continuous g → ¬ Ht (g ∘ f) id

lemma bad_new (p : ¬Ht id (fun _ : P ↦ p0)) : Bad New := by
  obtain ⟨f,b⟩ := projection_ex
  obtain ⟨s,cs,hs⟩ := transfer b
  have cr : Continuous (rev kb) := by unfold rev; have := kb_c; fun_prop
  obtain ⟨h,m⟩ := move_ex (u := ka) (v := ka5) cr
    (by simp [rev,kb_r,ka5]) (by simp [rev,kb_l])
  obtain ⟨k,v⟩ := move_ex (u := ka5) (v := ka) (R := rev (rev kb))
    (by unfold rev; have := kb_c; fun_prop) (by simp [rev,kb_l]) (by simp [rev,kb_r,ka5])
  refine ⟨h ∘ f,s ∘ k,m.1.comp b.cont,cs.comp v.1,m.stable b,
    ((hs.pre v.1).post m.1).trans (m.cancel v),?_⟩
  intro g _ e
  let z := turn (1/5)
  have hz : p5 z = 1 := by
    change turn _ ^ 5 = 1
    rw [← turn_mul]
    norm_num [turn]
  have ne : z ≠ 1 := by
    intro w
    obtain ⟨n,hn⟩ := turn_int (by norm_num : (0 : ℝ) ≤ 1/5) w
    have : n < 1 := by exact_mod_cast (show (n : ℝ) < 1 by linarith)
    have : n = 0 := by omega
    norm_num [this] at hn
  obtain ⟨H,c,l,r,d⟩ := clash b (g := g ∘ h) e hz
  exact p (collapse hz ne c l r d)

end Twist
end


noncomputable section
namespace Twist

open Manifold OMA.S_mo_436667
open scoped ContDiff Topology unitInterval

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
open Filter

abbrev Bit := ZMod 2

def Lc (p : Set X → Prop) := ∀ x : X, ∃ u ∈ 𝓝 x, p u

lemma lc_step [CompactSpace X] {R : I → I → Prop} {p : Set (I × X) → Prop}
    (hp : Lc p) (rt : ∀ s t u, R s t → R t u → R s u)
    (rs : ∀ s t, R s t → R t s)
    (l : ∀ s t, (∀ x : X, ∃ U ∈ 𝓝 x, ∃ V, p V ∧
       ∀ y ∈ U, (s,y) ∈ V ∧ (t,y) ∈ V) → R s t) : R 0 1 := by
  refine isPreconnected_univ.induction₂ R ?_ (fun s t u _ _ _ ↦ rt s t u)
    (fun s t _ _ ↦ rs s t) (Set.mem_univ _) (Set.mem_univ _)
  intro s _
  simp only [nhdsWithin_univ]
  have aux (x : X) : ∃ u ∈ 𝓝 s, ∃ v : Set X, IsOpen v ∧ x ∈ v ∧
      ∃ w, p w ∧ u ×ˢ v ⊆ w := by
    obtain ⟨w,hw,pw⟩ := hp (s,x)
    obtain ⟨u,hu,v,hv,e⟩ := mem_nhds_prod_iff.mp hw
    exact ⟨u,hu,interior v,isOpen_interior,mem_interior_iff_mem_nhds.mpr hv,w,pw,
      (Set.prod_mono (Set.Subset.refl _) interior_subset).trans e⟩
  choose u hu v cv hv w pw e using aux
  obtain ⟨T,hT⟩ := isCompact_univ.elim_finite_subcover v cv
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x,hv x⟩)
  filter_upwards [(biInter_mem T.finite_toSet).mpr (fun i _ ↦ hu i)] with t ht
  apply l
  intro x
  obtain ⟨i,hi,h⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ x))
  exact ⟨v i,(cv i).mem_nhds h,w i,pw i,fun y hy ↦
    ⟨e i ⟨mem_of_mem_nhds (hu i),hy⟩,e i ⟨Set.mem_iInter₂.mp ht i hi,hy⟩⟩⟩

abbrev C1 (X : Type) := X → X → Bit
abbrev C2 (X : Type) := X → X → X → Bit
abbrev C3 (X : Type) := X → X → X → X → Bit

def d0 (f : X → Bit) : C1 X := fun a b ↦ f b - f a
def d1 (f : C1 X) : C2 X := fun a b c ↦ f b c - f a c + f a b
def d2 (f : C2 X) : C3 X := fun a b c d ↦ f b c d - f a c d + f a b d - f a b c
def d3 (f : C3 X) (a b c d e : X) := f b c d e - f a c d e + f a b d e - f a b c e + f a b c d

def cob1 (f : C1 X) := ∃ g, Lc fun u : Set X ↦ ∀ a ∈ u, ∀ b ∈ u, d0 g a b = f a b
def cob2 (f : C2 X) := ∃ g, Lc fun u : Set X ↦ ∀ a ∈ u, ∀ b ∈ u, ∀ c ∈ u, d1 g a b c = f a b c
def cob3 (f : C3 X) := ∃ g, Lc fun u : Set X ↦ ∀ a ∈ u, ∀ b ∈ u, ∀ c ∈ u, ∀ d ∈ u,
    d2 g a b c d = f a b c d

lemma contract_cob [CompactSpace X] (H : I × X → Y) (ch : Continuous H) (f : C3 Y)
    (cf : Lc fun u : Set Y ↦ ∀ a ∈ u, ∀ b ∈ u, ∀ c ∈ u, ∀ d ∈ u, ∀ e ∈ u, d3 f a b c d e = 0) :
    cob3 (fun a b c d ↦ f (H (1,a)) (H (1,b)) (H (1,c)) (H (1,d)) -
      f (H (0,a)) (H (0,b)) (H (0,c)) (H (0,d))) := by
  let F (s : I) (a : X) := H (s,a)
  let R (s t : I) := cob3 (fun a b c d ↦ f (F t a) (F t b) (F t c) (F t d) -
    f (F s a) (F s b) (F s c) (F s d))
  let p (u : Set (I × X)) := ∀ a ∈ u, ∀ b ∈ u, ∀ c ∈ u, ∀ d ∈ u, ∀ e ∈ u,
    d3 f (H a) (H b) (H c) (H d) (H e) = 0
  have hp : Lc p := by
    intro x
    obtain ⟨u,hu,e⟩ := cf (H x)
    exact ⟨_,ch.continuousAt.preimage_mem_nhds hu,
      fun _ a _ b _ c _ d _ j ↦ e _ a _ b _ c _ d _ j⟩
  apply lc_step (R := R) hp
  · rintro s t u ⟨g,hg⟩ ⟨k,hk⟩
    refine ⟨fun a b c ↦ g a b c + k a b c,fun x ↦ ?_⟩
    obtain ⟨v,hv,e⟩ := hg x
    obtain ⟨w,hw,j⟩ := hk x
    refine ⟨_,inter_mem hv hw,fun a ha b hb c hc d hd ↦ ?_⟩
    have L := e a ha.1 b hb.1 c hc.1 d hd.1
    have M := j a ha.2 b hb.2 c hc.2 d hd.2
    unfold d2 at L M ⊢
    linear_combination L + M
  · rintro s t ⟨g,hg⟩
    refine ⟨fun a b c ↦ -g a b c,fun x ↦ ?_⟩
    obtain ⟨v,hv,e⟩ := hg x
    refine ⟨v,hv,fun a ha b hb c hc d hd ↦ ?_⟩
    have L := e a ha b hb c hc d hd
    unfold d2 at L ⊢
    linear_combination -L
  intro s t l
  refine ⟨fun a b c ↦ f (F s a) (F t a) (F t b) (F t c) -
    f (F s a) (F s b) (F t b) (F t c) + f (F s a) (F s b) (F s c) (F t c),fun x ↦ ?_⟩
  obtain ⟨u,hu,v,e,k⟩ := l x
  refine ⟨u,hu,fun a ha b hb c hc d hd ↦ ?_⟩
  obtain ⟨a₀,a₁⟩ := k a ha
  obtain ⟨b₀,b₁⟩ := k b hb
  obtain ⟨c₀,c₁⟩ := k c hc
  obtain ⟨d₀,d₁⟩ := k d hd
  have L := e _ a₀ _ a₁ _ b₁ _ c₁ _ d₁
  have M := e _ a₀ _ b₀ _ b₁ _ c₁ _ d₁
  have N := e _ a₀ _ b₀ _ c₀ _ c₁ _ d₁
  have O := e _ a₀ _ b₀ _ c₀ _ d₀ _ d₁
  unfold d3 at L M N O
  unfold d2 F
  linear_combination -L + M - N + O

def jump (t : I) : Bit := if t.val < 1/2 then 0 else 1

lemma drop2 [CompactSpace X] (f : C1 X) (g : C1 (I × X))
    (e : ∀ a b, g (0,a) (0,b) = g (1,a) (1,b))
    (h : Lc fun v : Set (I × X) ↦ ∀ a ∈ v, ∀ b ∈ v, ∀ c ∈ v,
      d1 g a b c = d0 jump a.1 b.1 * f b.2 c.2) : cob1 f := by
  let R (s t : I) := cob1 (fun a b ↦ g (t,a) (t,b) - g (s,a) (s,b) - d0 jump s t * f a b)
  suffices R 0 1 by
    obtain ⟨k,hk⟩ := this
    refine ⟨fun a ↦ -k a,fun x ↦ ?_⟩
    obtain ⟨v,hv,j⟩ := hk x
    refine ⟨v,hv,fun a ha b hb ↦ ?_⟩
    have L := j a ha b hb
    norm_num [e,d0,jump] at L ⊢
    exact L
  apply lc_step (R := R) h
  · rintro s t u ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨fun z ↦ a z + b z,fun x ↦ ?_⟩
    obtain ⟨v,hv,j⟩ := ha x
    obtain ⟨w,hw,k⟩ := hb x
    refine ⟨_,inter_mem hv hw,fun c hc d hd ↦ ?_⟩
    have L := j c hc.1 d hd.1
    have M := k c hc.2 d hd.2
    unfold d0 at L M ⊢
    linear_combination L + M
  · rintro s t ⟨a,ha⟩
    refine ⟨fun z ↦ -a z,fun x ↦ ?_⟩
    obtain ⟨v,hv,j⟩ := ha x
    refine ⟨v,hv,fun c hc d hd ↦ ?_⟩
    have L := j c hc d hd
    unfold d0 at L ⊢
    linear_combination -L
  intro s t l
  refine ⟨fun a ↦ g (s,a) (t,a),fun x ↦ ?_⟩
  obtain ⟨u,hu,v,j,k⟩ := l x
  refine ⟨u,hu,fun a ha b hb ↦ ?_⟩
  obtain ⟨a₀,a₁⟩ := k a ha
  obtain ⟨b₀,b₁⟩ := k b hb
  have L := j _ a₀ _ a₁ _ b₁
  have M := j _ a₀ _ b₀ _ b₁
  dsimp [d1,d0] at L M ⊢
  linear_combination -L + M

lemma drop3 [CompactSpace X] (f : C2 X) (g : C2 (I × X)) (D : X → Prop)
    (e : ∀ a b c, g (0,a) (0,b) (0,c) = g (1,a) (1,b) (1,c))
    (d : ∀ s t a b, D a → D b → g (s,a) (t,a) (t,b) = g (s,a) (s,b) (t,b))
    (h : Lc fun v : Set (I × X) ↦ ∀ a ∈ v, ∀ b ∈ v, ∀ c ∈ v, ∀ z ∈ v,
      d2 g a b c z = d0 jump a.1 b.1 * f b.2 c.2 z.2) :
    ∃ k : C1 X, (∀ a b, D a → D b → k a b = 0) ∧
      Lc fun v ↦ ∀ a ∈ v, ∀ b ∈ v, ∀ c ∈ v, d1 k a b c = f a b c := by
  let R (s t : I) := ∃ k : C1 X, (∀ a b, D a → D b → k a b = 0) ∧
    Lc fun v ↦ ∀ a ∈ v, ∀ b ∈ v, ∀ c ∈ v,
      d1 k a b c = g (t,a) (t,b) (t,c) - g (s,a) (s,b) (s,c) - d0 jump s t * f a b c
  suffices R 0 1 by
    obtain ⟨k,dk,hk⟩ := this
    refine ⟨fun a b ↦ -k a b,fun a b ha hb ↦ by simp [dk a b ha hb],fun x ↦ ?_⟩
    obtain ⟨v,hv,j⟩ := hk x
    refine ⟨v,hv,fun a ha b hb c hc ↦ ?_⟩
    have L := j a ha b hb c hc
    norm_num [e,d1,d0,jump] at L ⊢
    exact L
  apply lc_step (R := R) h
  · rintro s t u ⟨a,da,ha⟩ ⟨b,db,hb⟩
    refine ⟨fun x y ↦ a x y + b x y,fun x y hx hy ↦ by
      simp [da x y hx hy,db x y hx hy],fun x ↦ ?_⟩
    obtain ⟨v,hv,j⟩ := ha x
    obtain ⟨w,hw,k⟩ := hb x
    refine ⟨_,inter_mem hv hw,fun c hc y hy z hz ↦ ?_⟩
    have L := j c hc.1 y hy.1 z hz.1
    have M := k c hc.2 y hy.2 z hz.2
    unfold d1 d0 at L M ⊢
    linear_combination L + M
  · rintro s t ⟨a,da,ha⟩
    refine ⟨fun x y ↦ -a x y,fun x y hx hy ↦ by simp [da x y hx hy],fun x ↦ ?_⟩
    obtain ⟨v,hv,j⟩ := ha x
    refine ⟨v,hv,fun c hc y hy z hz ↦ ?_⟩
    have L := j c hc y hy z hz
    unfold d1 d0 at L ⊢
    linear_combination -L
  intro s t l
  refine ⟨fun a b ↦ g (s,a) (t,a) (t,b) - g (s,a) (s,b) (t,b),
    fun a b ha hb ↦ sub_eq_zero.mpr (d s t a b ha hb),fun x ↦ ?_⟩
  obtain ⟨u,hu,v,j,k⟩ := l x
  refine ⟨u,hu,fun a ha b hb c hc ↦ ?_⟩
  obtain ⟨a₀,a₁⟩ := k a ha
  obtain ⟨b₀,b₁⟩ := k b hb
  obtain ⟨c₀,c₁⟩ := k c hc
  have L := j _ a₀ _ a₁ _ b₁ _ c₁
  have M := j _ a₀ _ b₀ _ b₁ _ c₁
  have N := j _ a₀ _ b₀ _ c₀ _ c₁
  dsimp [d1,d2,d0] at L M N ⊢
  linear_combination -L + M - N

end Twist
end


noncomputable section
namespace Twist

open Manifold OMA.S_mo_436667
open scoped ContDiff Topology unitInterval

open Filter

abbrev Vect := ℂ × ℝ

def signBit (a b : Vect) : Bit := if ‖a - b‖ < ‖a + b‖ then 0 else 1

lemma sign_eq {x a b : Vect} (ha : ‖x-a‖ < ‖x‖ / 4) (hb : ‖x-b‖ < ‖x‖ / 4) :
    ‖a-b‖ < ‖a+b‖ := by
  have h : ‖x+x‖ = 2 * ‖x‖ := by
    rw [← two_smul ℝ x, norm_smul]; norm_num
  have l := norm_add_le (-(x-a)) (x-b)
  rw [neg_add_eq_sub, show x-b-(x-a) = a-b by abel] at l
  have r := norm_add_le ((x-a)+(x-b)) (a+b)
  rw [show x-a+(x-b)+(a+b) = x+x by abel] at r
  rw [norm_neg] at l
  linarith [norm_nonneg x,norm_add_le (x-a) (x-b)]

def nearV (x a : Vect) := ‖x-a‖ < ‖x‖ / 4 ∨ ‖x- -a‖ < ‖x‖ / 4

lemma sign_diff {x a b : Vect} (ha : ‖x-a‖ < ‖x‖ / 4) (hb : nearV x b) :
    signBit a b = signBit x b := by
  have hh : ‖x-x‖ < ‖x‖ / 4 := by rw [sub_self,norm_zero]; exact (norm_nonneg _).trans_lt ha
  rcases hb with h|h
  · simp [signBit,sign_eq ha h,sign_eq hh h]
  have e := sign_eq ha h
  have d := sign_eq hh h
  simp only [sub_neg_eq_add,← sub_eq_add_neg] at e d
  simp [signBit,e.not_gt,d.not_gt]

lemma sign_flip {x a : Vect} (ha : nearV x a) : signBit x (-a) = 1 - signBit x a := by
  rcases ha with h|h
  · have hh : ‖x-x‖ < ‖x‖ / 4 := by rw [sub_self,norm_zero]; exact (norm_nonneg _).trans_lt h
    have e := sign_eq hh h
    simp [signBit,← sub_eq_add_neg,e,e.not_gt]
  · have hh : ‖x-x‖ < ‖x‖ / 4 := by rw [sub_self,norm_zero]; exact (norm_nonneg _).trans_lt h
    have e := sign_eq hh h
    simp only [sub_neg_eq_add,← sub_eq_add_neg] at e
    simp [signBit,← sub_eq_add_neg,e,e.not_gt]

lemma bit_twice (a : Bit) : a + a = 0 := by
  rw [← two_mul, show (2 : Bit) = 0 by decide, zero_mul]

lemma sign_local {x a b : Vect} (ha : nearV x a) (hb : nearV x b) :
    signBit a b = signBit x b - signBit x a := by
  rcases ha with h|h
  · rw [sign_diff h hb]
    have hh : ‖x-x‖ < ‖x‖ / 4 := by rw [sub_self,norm_zero]; exact (norm_nonneg _).trans_lt h
    simp [signBit,sign_eq hh h]
  have e := sign_diff h (show nearV x (-b) by simpa [nearV,or_comm] using hb)
  have n : signBit (-a) (-b) = signBit a b := by
    unfold signBit
    rw [show -a - -b = -(a-b) by abel,
                                                      show -a + -b = -(a+b) by abel,norm_neg,norm_neg]
  rw [n,sign_flip hb] at e
  have hh : ‖x-x‖ < ‖x‖ / 4 := by rw [sub_self,norm_zero]; exact (norm_nonneg _).trans_lt h
  have d := sign_eq hh h
  simp only [sub_neg_eq_add,← sub_eq_add_neg] at d
  rw [e,show signBit x a = 1 from if_neg d.not_gt]
  linear_combination bit_twice 1 - bit_twice (signBit x b)

def halfV (t : I) : Vect := ((turn (t.val/2)).val,0)

lemma halfV_c : Continuous halfV :=
  (turn_c.comp (by fun_prop : Continuous fun t : I ↦ t.val / 2)).subtype_val.prodMk continuous_const

lemma halfV_ends : halfV 1 = -halfV 0 := by
  simp [halfV, turn, Circle.coe_exp, Complex.exp_pi_mul_I]

def fillV (z : I × I) : Vect :=
  (1-z.1.val + z.1.val * (lap z.2).val,z.1.val * (1-z.1.val) * z.2.val * (1-z.2.val))

lemma fillV_c : Continuous fillV := by unfold fillV; fun_prop

def codeV (a : Vect) := (a.1^2,a.2 • a.1,a.2)

lemma lap_dbl (t : I) : dbl lap t = lap t ^ 2 := by
  change _ = turn t.val ^ 2
  rw [← turn_mul]
  simp only [dbl,Path.trans_apply,Nat.cast_ofNat]
  split
  · rfl
  · apply turn_eq.mpr
    exact ⟨-1,by simp; ring⟩

lemma coverV : ∃ f : Q → Vect, (∀ x, f x ≠ 0) ∧
    (∀ t, f (qa (lap t)) = halfV t ∨ f (qa (lap t)) = -halfV t) ∧
    ∀ x, ∀ᶠ y in 𝓝 x, nearV (f x) (f y) := by
  let p (z : Circle) := (z.val,(0 : ℂ),(0 : ℝ))
  obtain ⟨k,ck,ha,hb⟩ := Glue.lift (f := attach) (g := (Subtype.val : Frame → I × I))
    (show Continuous p by unfold p; fun_prop)
    (show Continuous (codeV ∘ fillV) from (show Continuous codeV by unfold codeV; fun_prop).comp fillV_c)
    (by
      rintro ⟨⟨s,t⟩,e⟩
      change ends s ∨ ends t at e
      rcases e with (rfl|rfl)|e
      · rw [attach_other _ (.inl zero_ne_one)]
        simp [p,codeV,fillV]
      · rw [attach_top,lap_dbl]
        simp [p,codeV,fillV,Circle.coe_pow]
      · rw [attach_other _ (.inr e)]
        simp [p,codeV,fillV,lap_ends e]
        rcases e with rfl|rfl <;> simp)
  let π : I ⊕ (I × I) → Q := Sum.elim (qa ∘ lap) qb
  let v : I ⊕ (I × I) → Vect := Sum.elim halfV fillV
  have cp : Continuous π := continuous_sum_dom.mpr ⟨qa_c.comp lap.continuous,qb_c⟩
  have cv : Continuous v := continuous_sum_dom.mpr ⟨halfV_c,fillV_c⟩
  have sur : Function.Surjective π := by
    intro q
    rcases Glue.cases q with ⟨z,rfl⟩|⟨z,rfl⟩
    · obtain ⟨t,rfl⟩ := lap_surj z
      exact ⟨.inl t,rfl⟩
    exact ⟨.inr z,rfl⟩
  have nz (u) : v u ≠ 0 := by
    rcases u with t|⟨s,t⟩
    · intro h
      have eq : (turn (t.val/2)).val = 0 := congrArg Prod.fst h
      simpa [eq] using Circle.norm_coe (turn (t.val/2))
    intro h
    have eq : s.val * (1-s.val) * t.val * (1-t.val) = 0 := congrArg Prod.snd h
    have e : (1 : ℂ)-s.val + s.val * (lap t).val = 0 := congrArg Prod.fst h
    simp only [mul_eq_zero,sub_eq_zero] at eq
    rcases eq with ((e₁|e₁)|e₁)|e₁
    · simp [e₁] at e
    · simp [← e₁] at e
    · rw [show t = 0 from Subtype.ext e₁] at e
      simp at e
    · rw [show t = 1 from Subtype.ext e₁.symm] at e
      simp at e
  have enc (u) : k (π u) = codeV (v u) := by
    rcases u with t|z
    · change k (Glue.a _ _ (lap t)) = codeV (halfV t)
      rw [ha]
      simp [p,codeV,halfV,← Circle.coe_pow,← turn_mul,lap,show 2 * (t.val/2) = t.val by ring]
    exact hb z
  have uniq (u w) (e : π u = π w) : v u = v w ∨ v u = -v w := by
    have eq := (enc u).symm.trans ((congrArg k e).trans (enc w))
    obtain ⟨l,r⟩ := Prod.mk.inj eq
    obtain ⟨m,d⟩ := Prod.mk.inj r
    rw [d] at m
    by_cases h : (v w).2 = 0
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp l with a|a
      · exact .inl (Prod.ext a d)
      · exact .inr (Prod.ext a (by simp [d,h]))
    exact .inl (Prod.ext (smul_right_injective _ h m) d)
  choose s hs using sur
  refine ⟨v ∘ s,fun q ↦ nz _,fun t ↦ uniq _ (.inl t) (hs _),?_⟩
  intro x
  let U := {u | nearV (v (s x)) (v u)}
  have o : IsOpen U := by
    exact (isOpen_lt (continuous_const.sub cv).norm continuous_const).union
      (isOpen_lt (continuous_const.sub cv.neg).norm continuous_const)
  have nx : x ∉ π '' Uᶜ := by
    rintro ⟨w,h,rfl⟩
    apply h
    have pos := half_pos (half_pos (norm_pos_iff.mpr (nz w)))
    rcases uniq _ w (hs _) with a|a <;>
      simp [U,nearV,a,show 0 < ‖v w‖ / 4 by linarith]
  filter_upwards [(cp.isClosedMap _ o.isClosed_compl).isOpen_compl.mem_nhds nx] with y hy
  exact of_not_not fun h ↦ hy ⟨s y,h,hs y⟩

lemma q_class : ∃ f : C1 Q, (Lc fun u ↦ ∀ a ∈ u, ∀ b ∈ u, ∀ c ∈ u, d1 f a b c = 0) ∧
    (∃ u ∈ 𝓝 q0, ∀ a ∈ u, ∀ b ∈ u, f a b = 0) ∧ ¬cob1 f := by
  obtain ⟨v,nz,ev,hv⟩ := coverV
  let j (a : Q) := signBit (v q0) (v a)
  let f (a b : Q) := signBit (v a) (v b) - d0 j a b
  refine ⟨f,fun x ↦ ?_,?_,?_⟩
  · refine ⟨_,hv x,fun a ha b hb c hc ↦ ?_⟩
    unfold d1 f d0
    rw [sign_local ha hb,sign_local ha hc,sign_local hb hc]
    ring
  · exact ⟨_,hv q0,fun a ha b hb ↦ sub_eq_zero.mpr (sign_local ha hb)⟩
  rintro ⟨g,hg⟩
  let p := qa ∘ lap
  have cp : Continuous p := qa_c.comp lap.continuous
  let w (t : I) := signBit (halfV t) (v (p t)) - (g (p t) + j (p t))
  have loc : IsLocallyConstant w := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    obtain ⟨u,hu,e⟩ := hg (p t)
    have ne : halfV t ≠ 0 := by
      have h := nz (p t)
      rcases ev t with l|l <;> rw [show v (p t) = _ from l] at h <;> simpa using h
    have hn : ∀ᶠ s in 𝓝 t, ‖halfV t - halfV s‖ < ‖halfV t‖ / 4 :=
      (isOpen_lt (by have := halfV_c; fun_prop) continuous_const).mem_nhds
        (by simp [norm_pos_iff,ne])
    have a : nearV (halfV t) (v (p t)) := by
      rcases ev t with l|l <;> rw [show v (p t) = _ from l] <;> simp [nearV,norm_pos_iff,ne]
    filter_upwards [cp.continuousAt.preimage_mem_nhds hu,hn] with s hs h
    have b : nearV (halfV t) (v (p s)) := by
      rcases ev s with l|l <;> rw [show v (p s) = _ from l] <;> simp [nearV,h]
    have d := e (p t) (mem_of_mem_nhds hu) (p s) hs
    unfold f d0 at d
    rw [sign_local a b] at d
    unfold w
    rw [sign_diff h b]
    linear_combination -d
  have e := loc.apply_eq_of_preconnectedSpace 0 1
  simp only [w,p,Function.comp_apply,Path.source,Path.target,halfV_ends,sub_left_inj] at e
  have n : halfV 0 ≠ 0 := by simp [halfV,turn]
  have d : 0 < ‖halfV 0 + halfV 0‖ := by
    rw [← two_smul ℝ _,norm_smul]
    simp [norm_pos_iff,n]
  have l := ev 0
  rw [Path.source] at l
  have eq (a : Vect) : signBit (-a) (-a) = 0 ↔ signBit a a = 0 := by
    unfold signBit
    rw [show -a + -a = -(a+a) by abel,norm_neg,sub_self,sub_self]
  have d' : signBit (halfV 0) (halfV 0) = 0 := by simp [signBit,d]
  have k : signBit (halfV 0) (-halfV 0) = 1 := by simp [signBit,d.not_gt]
  have m : signBit (-halfV 0) (halfV 0) = 1 := by
    unfold signBit
    rw [show -halfV 0 - halfV 0 = -(halfV 0 + halfV 0) by abel,norm_neg,neg_add_cancel,norm_zero]
    exact if_neg d.not_gt
  rcases l with h|h <;> rw [h] at e <;> simp [d',k,m,(eq _).mpr d'] at e

end Twist
end


noncomputable section
namespace Twist

open Manifold OMA.S_mo_436667
open scoped ContDiff Topology unitInterval

open Filter

def pulse (x : ℝ) : Bit := if x < 0 then 0 else 1

abbrev Box := Disk × Q

def prodClass (f : C1 Q) : C3 Box := fun a b c d ↦
  (pulse b.1.val.re - pulse a.1.val.re) * ((pulse c.1.val.im - pulse b.1.val.im) * f c.2 d.2)

lemma prodCocycle {f : C1 Q}
    (h : Lc fun u ↦ ∀ a ∈ u, ∀ b ∈ u, ∀ c ∈ u, d1 f a b c = 0) :
    Lc fun u ↦ ∀ a ∈ u, ∀ b ∈ u, ∀ c ∈ u, ∀ d ∈ u, ∀ e ∈ u,
      d3 (prodClass f) a b c d e = 0 := by
  intro x
  obtain ⟨u,hu,l⟩ := h x.2
  refine ⟨Prod.snd ⁻¹' u, continuous_snd.continuousAt hu, ?_⟩
  intro a _ b _ c hc d hd e he
  have k := l _ hc _ hd _ he
  simp only [d1] at k
  unfold d3 prodClass
  linear_combination (pulse b.1.val.re - pulse a.1.val.re) *
    (pulse c.1.val.im - pulse b.1.val.im) * k

lemma pulse_lc {X : Type} [TopologicalSpace X] {f : X → ℝ} (c : Continuous f)
    {x : X} (h : f x ≠ 0) :
    ∀ᶠ a in 𝓝 x, pulse (f a) = pulse (f x) := by
  rcases lt_or_gt_of_ne h with l|l
  · filter_upwards [c.continuousAt (gt_mem_nhds l)] with a ha
    simp [pulse,l,show f a < 0 from ha]
  · filter_upwards [c.continuousAt (lt_mem_nhds l)] with a ha
    simp [pulse,not_lt.mpr l.le,not_lt.mpr (show 0 < f a from ha).le]

lemma center0 {f : C1 Q} {x : Box} (h : x.1.val ≠ 0) :
    ∃ u ∈ 𝓝 x, ∀ a ∈ u, ∀ b ∈ u, ∀ c ∈ u, ∀ d ∈ u, prodClass f a b c d = 0 := by
  by_cases l : x.1.val.re = 0
  · have k : x.1.val.im ≠ 0 := fun i ↦ h (Complex.ext l i)
    refine ⟨_,pulse_lc (f := fun a : Box ↦ a.1.val.im) (by fun_prop) (x := x) k,?_⟩
    intro a _ b hb c hc d _
    simp only [Set.mem_ofPred_eq] at hb hc
    simp [prodClass,hb,hc]
  · refine ⟨_,pulse_lc (f := fun a : Box ↦ a.1.val.re) (by fun_prop) (x := x) l,?_⟩
    intro a ha b hb c _ d _
    simp only [Set.mem_ofPred_eq] at ha hb
    simp [prodClass,ha,hb]

def pickP : P → Box := Function.surjInv node_onto

lemma picked (p : P) : node (pickP p) = p := Function.surjInv_eq node_onto _

lemma pick_node {a : Box} (d : ¬bound a) : pickP (node a) = a ∧ node a ≠ p0 := by
  have hh : a ∉ Set.range (Subtype.val : Subtype bound → Box) := by
    rintro ⟨b,rfl⟩
    exact d b.property
  have k := Glue.sep (f := fun _ : Subtype bound ↦ ()) continuous_subtype_val hh
  exact ⟨k.2 _ (picked _),Ne.symm (k.1 ())⟩

lemma pick_cont {x : P} (d : x ≠ p0) : ContinuousAt pickP x := by
  intro v hv
  have c := ((isOpen_interior (s := v)).isClosed_compl.isCompact.image node_c).isClosed
  have k : x ∉ node '' (interior v)ᶜ := by
    rintro ⟨a,ha,rfl⟩
    have e := (pick_node (a := a) (fun h ↦ d (proj_e (p := bound) h))).1
    exact ha (e ▸ mem_interior_iff_mem_nhds.mpr hv)
  rw [mem_map]
  filter_upwards [c.isOpen_compl.mem_nhds k] with a ha
  by_contra l
  exact ha ⟨pickP a,fun h ↦ (show pickP a ∉ v from l) (interior_subset h),picked a⟩

def guarded (v : Set P) (f : C1 Q) : C3 P := by
  classical
  exact fun a b c d ↦ if a ∈ v ∧ b ∈ v ∧ c ∈ v ∧ d ∈ v then
    prodClass f (pickP a) (pickP b) (pickP c) (pickP d) else 0

lemma guard_eq {f : C1 Q} {v : Set P} (pv : p0 ∉ v)
    (h : ∀ x : Box, x.1.val = 0 → node x ∉ interior v →
      ∃ u ∈ 𝓝 x.2, ∀ a ∈ u, ∀ b ∈ u, f a b = 0) :
    Lc fun u ↦ ∀ a ∈ u, ∀ b ∈ u, ∀ c ∈ u, ∀ d ∈ u,
      guarded v f (node a) (node b) (node c) (node d) = prodClass f a b c d := by
  have l (a : Box) (ha : node a ∈ v) : pickP (node a) = a :=
    (pick_node fun k ↦ pv ((show node a = p0 from proj_e (p := bound) k) ▸ ha)).1
  intro x
  by_cases e : node x ∈ interior v
  · refine ⟨node ⁻¹' v,node_c.continuousAt (mem_interior_iff_mem_nhds.mp e),?_⟩
    intro a ha b hb c hc d hd
    change node a ∈ v at ha
    change node b ∈ v at hb
    change node c ∈ v at hc
    change node d ∈ v at hd
    simp [guarded,ha,hb,hc,hd,l a ha,l b hb,l c hc,l d hd]
  have r : ∃ u ∈ 𝓝 x, ∀ a ∈ u, ∀ b ∈ u, ∀ c ∈ u, ∀ d ∈ u, prodClass f a b c d = 0 := by
    by_cases k : x.1.val = 0
    · obtain ⟨u,hu,fu⟩ := h x k e
      refine ⟨Prod.snd ⁻¹' u,continuous_snd.continuousAt hu,?_⟩
      intro a _ b _ c hc d hd
      simp [prodClass,fu _ hc _ hd]
    exact center0 k
  obtain ⟨u,hu,ru⟩ := r
  refine ⟨u,hu,?_⟩
  intro a ha b hb c hc d hd
  unfold guarded
  split
  · next h =>
      obtain ⟨i,j,k,m⟩ := h
      rw [l _ i,l _ j,l _ k,l _ m]
  exact (ru a ha b hb c hc d hd).symm

lemma guarded_cocycle {f : C1 Q}
    (h : Lc fun u ↦ ∀ a ∈ u, ∀ b ∈ u, ∀ c ∈ u, d1 f a b c = 0)
    (e : ∃ u ∈ 𝓝 q0, ∀ a ∈ u, ∀ b ∈ u, f a b = 0) :
    ∃ F : C3 P, (Lc fun u ↦ ∀ a ∈ u, ∀ b ∈ u, ∀ c ∈ u, ∀ d ∈ u, ∀ z ∈ u,
      d3 F a b c d z = 0) ∧ F p0 p0 p0 p0 = 0 ∧
      Lc fun u ↦ ∀ a ∈ u, ∀ b ∈ u, ∀ c ∈ u, ∀ d ∈ u,
        F (node a) (node b) (node c) (node d) = prodClass f a b c d := by
  obtain ⟨u,hu,eu⟩ := e
  let w := {a : Box | a.1.val = 0 ∧ a.2 ∉ interior u}
  have cw : IsClosed w := (isClosed_eq (by fun_prop) continuous_const).inter
    (isOpen_interior.isClosed_compl.preimage continuous_snd)
  have np : p0 ∉ node '' w := by
    rintro ⟨a,⟨ha,ka⟩,e⟩
    apply (pick_node (a := a) ?_).2 e
    rintro (l|l)
    · simp [outer,ha] at l
    exact ka (l.symm ▸ mem_interior_iff_mem_nhds.mpr hu)
  obtain ⟨r,i,j,-⟩ := exists_continuous_zero_one_of_isClosed
    (cw.isCompact.image node_c).isClosed (isClosed_singleton (x := p0))
    (Set.disjoint_singleton_right.mpr np)
  let v := {a | r a ≤ 1/2}
  have pv : p0 ∉ v := by change ¬r p0 ≤ 1/2; rw [j rfl]; norm_num
  have cv : IsClosed v := isClosed_le r.continuous continuous_const
  have eq := guard_eq (f := f) pv (by
    intro a ha la
    have k : a.2 ∈ interior u := by
      by_contra hn
      apply la
      apply mem_interior_iff_mem_nhds.mpr
      exact r.continuous.continuousAt (ge_mem_nhds (by rw [i ⟨a,⟨ha,hn⟩,rfl⟩]; norm_num))
    exact ⟨u,mem_interior_iff_mem_nhds.mp k,eu⟩)
  refine ⟨guarded v f,?_,by simp [guarded,pv],eq⟩
  intro x
  by_cases ex : x = p0
  · subst x
    refine ⟨vᶜ,cv.isOpen_compl.mem_nhds pv,?_⟩
    intro a ha b hb c _ d _ z _
    simp [d3,guarded,show a ∉ v from ha,show b ∉ v from hb]
  obtain ⟨s,hs,l⟩ := eq (pickP x)
  obtain ⟨t,ht,m⟩ := prodCocycle h (pickP x)
  refine ⟨pickP ⁻¹' (s ∩ t),pick_cont ex (inter_mem hs ht),?_⟩
  intro a ha b hb c hc d hd z hz
  have q (a b c d : P) (i : pickP a ∈ s) (j : pickP b ∈ s) (k : pickP c ∈ s)
      (o : pickP d ∈ s) : guarded v f a b c d = prodClass f (pickP a) (pickP b) (pickP c) (pickP d) :=
    by simpa only [picked] using l _ i _ j _ k _ o
  unfold d3
  rw [q b c d z hb.1 hc.1 hd.1 hz.1,q a c d z ha.1 hc.1 hd.1 hz.1,
    q a b d z ha.1 hb.1 hd.1 hz.1,q a b c z ha.1 hb.1 hc.1 hz.1,q a b c d ha.1 hb.1 hc.1 hd.1]
  exact m _ ha.2 _ hb.2 _ hc.2 _ hd.2 _ hz.2

abbrev Cube := I × I × Q

def coord (a : Cube) : ℂ := ⟨2 * a.1.val - 1, 2 * a.2.1.val - 1⟩
def block (a : Cube) : Box := (cap (coord a), a.2.2)

lemma block_c : Continuous block := by
  have cc : Continuous coord := by
    have eq : coord = fun a : Cube ↦ ((2*a.1.val-1 : ℝ) : ℂ) +
        ((2*a.2.1.val-1 : ℝ) : ℂ) * Complex.I := by
      funext a; apply Complex.ext <;> simp [coord]
    rw [eq]
    fun_prop
  exact (cap_c.comp cc).prodMk (by fun_prop)

lemma block_end (a : Cube) (h : ends a.1 ∨ ends a.2.1) : node (block a) = p0 := by
  apply node_r
  apply cap_out
  rcases h with (h|h)|(h|h)
  · simpa [coord,h,show (2:ℝ)-1=1 by norm_num] using Complex.abs_re_le_norm (coord a)
  · simpa [coord,h,show (2:ℝ)-1=1 by norm_num] using Complex.abs_re_le_norm (coord a)
  · simpa [coord,h,show (2:ℝ)-1=1 by norm_num] using Complex.abs_im_le_norm (coord a)
  · simpa [coord,h,show (2:ℝ)-1=1 by norm_num] using Complex.abs_im_le_norm (coord a)

lemma cap_sign (r : ℂ → ℝ) (e : ∀ t : ℝ, ∀ z, r (t • z) = t * r z) (z : ℂ) :
    pulse (r (cap z).val) = pulse (r z) := by
  have h : 0 < (max 1 ‖z‖)⁻¹ := by positivity
  simp only [cap,e,pulse,mul_neg_iff,not_lt.mpr h.le,h,false_and,or_false,true_and]

lemma block_class (f : C1 Q) (a b c d : Cube) :
    prodClass f (block a) (block b) (block c) (block d) =
      d0 jump a.1 b.1 * (d0 jump b.2.1 c.2.1 * f c.2.2 d.2.2) := by
  have l (s : I) : pulse (2*s.val - 1) = jump s := by
    simp only [pulse,jump,show 2*s.val-1 < 0 ↔ s.val < 1/2 by constructor <;> intro h <;> linarith]
  simp only [prodClass,block,cap_sign Complex.re (by simp [Complex.real_smul]),
    cap_sign Complex.im (by simp [Complex.real_smul]),coord,l,d0]

lemma noncontract : ¬Ht id (fun _ : P ↦ p0) := by
  intro h
  obtain ⟨H,ch,i,j⟩ := h.symm
  obtain ⟨f,hf,ef,nf⟩ := q_class
  obtain ⟨F,cf,l,k⟩ := guarded_cocycle hf ef
  obtain ⟨g,hg⟩ := contract_cob H ch F cf
  simp only [j,i,id_eq,l,sub_zero] at hg
  let B := node ∘ block
  have cb : Continuous B := node_c.comp block_c
  have be (s t : I) (q : Q) (e : ends s ∨ ends t) : B (s,t,q) = p0 :=
    block_end _ e
  obtain ⟨m,em,hm⟩ := drop3 (X := I × Q)
    (fun a b c ↦ d0 jump a.1 b.1 * f b.2 c.2)
    (fun a b c ↦ g (B a) (B b) (B c)) (fun a ↦ ends a.1)
    (by
      rintro ⟨s,x⟩ ⟨t,y⟩ ⟨u,z⟩
      simp only [be 0 _ _ (.inl (.inl rfl)),be 1 _ _ (.inl (.inr rfl))])
    (by
      rintro s t ⟨a,x⟩ ⟨b,y⟩ ha hb
      simp only [be _ a _ (.inr ha),be _ b _ (.inr hb)])
    (by
      intro x
      obtain ⟨s,hs,rs⟩ := hg (B x)
      obtain ⟨t,ht,rt⟩ := k (block x)
      refine ⟨B ⁻¹' s ∩ block ⁻¹' t,inter_mem (cb.continuousAt hs)
        (block_c.continuousAt ht),?_⟩
      intro a ha b hb c hc d hd
      exact (rs _ ha.1 _ hb.1 _ hc.1 _ hd.1).trans
        ((rt _ ha.2 _ hb.2 _ hc.2 _ hd.2).trans (block_class f a b c d)))
  apply nf
  exact drop2 f m (fun a b ↦ (em _ _ (.inl rfl) (.inl rfl)).trans
    (em _ _ (.inr rfl) (.inr rfl)).symm) hm

lemma new_example : Bad New := bad_new noncontract

end Twist
end


noncomputable section
namespace Twist

open Manifold OMA.S_mo_436667
open scoped ContDiff Topology unitInterval

variable {A B U V X Y Z W : Type} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace W]

def He (f : X → Y) : Prop :=
  Continuous f ∧ ∃ g : Y → X, Continuous g ∧ Ht (g ∘ f) id ∧ Ht (f ∘ g) id

def Same (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] : Prop := ∃ f : X → Y, He f

namespace He

variable {f : X → Y} {g : Y → Z} {h : Z → W}

lemma comp (q : He g) (p : He f) : He (g ∘ f) := by
  obtain ⟨cf,r,cr,l,m⟩ := p
  obtain ⟨cg,s,cs,a,b⟩ := q
  exact ⟨cg.comp cf,r ∘ s,cr.comp cs,((a.pre cf).post cr).trans l,
    ((m.pre cs).post cg).trans b⟩

lemma ht {f' : X → Y} (p : He f) (e : Ht f f') : He f' := by
  obtain ⟨_,r,cr,l,m⟩ := p
  exact ⟨e.right,r,cr,(e.symm.post cr).trans l,(e.symm.pre cr).trans m⟩

lemma six (cf : Continuous f) (cg : Continuous g) (ch : Continuous h)
    (p : He (g ∘ f)) (q : He (h ∘ g)) : He g := by
  obtain ⟨_,r,cr,-,m⟩ := p
  obtain ⟨_,s,cs,a,-⟩ := q
  have u : Ht (s ∘ h) (f ∘ r) :=
    (m.symm.post (cs.comp ch)).trans (a.pre (cf.comp cr))
  exact ⟨cg,s ∘ h,cs.comp ch,a,(u.post cg).trans m⟩

lemma ident : He (id : X → X) :=
  ⟨continuous_id,id,continuous_id,Ht.refl continuous_id,Ht.refl continuous_id⟩

lemma symm (p : He f) : ∃ r : Y → X, He r ∧ Ht (r ∘ f) id ∧ Ht (f ∘ r) id := by
  obtain ⟨c,r,d,l,m⟩ := p
  exact ⟨r,⟨d,f,c,m,l⟩,l,m⟩

lemma of_homeo (h : X ≃ₜ Y) : He h :=
  ⟨h.continuous,h.symm,h.symm.continuous,by simpa using
    (Ht.refl continuous_id : Ht (id : X → X) id),by simpa using
    (Ht.refl continuous_id : Ht (id : Y → Y) id)⟩

end He

namespace Same

lemma symm (e : Same X Y) : Same Y X := by
  obtain ⟨f,h⟩ := e
  obtain ⟨g,q,-⟩ := h.symm
  exact ⟨g,q⟩

lemma trans (e : Same X Y) (d : Same Y Z) : Same X Z := by
  obtain ⟨f,h⟩ := e
  obtain ⟨g,q⟩ := d
  exact ⟨_,q.comp h⟩

lemma homeo (e : X ≃ₜ Y) : Same X Y := ⟨_,He.of_homeo e⟩

lemma bad (e : Same X Y) (k : Bad X) : Bad Y := by
  obtain ⟨f,cf,g,cg,m,n⟩ := e
  obtain ⟨u,v,cu,cv,s,a,b⟩ := k
  refine ⟨f ∘ u ∘ g,f ∘ v ∘ g,cf.comp (cu.comp cg),cf.comp (cv.comp cg),?_,?_,?_⟩
  · intro A _ _ x q c
    exact ((s _ (c.comp cf)).pre cg).trans (n.post c)
  · exact ((m.pre (cv.comp cg)).post (cf.comp cu)).trans (((a.pre cg).post cf).trans n)
  · intro r cr l
    apply b (g ∘ r ∘ f) (cg.comp (cr.comp cf))
    exact (m.symm.post (cg.comp (cr.comp (cf.comp cu)))).trans (((l.pre cf).post cg).trans m)

end Same

namespace Glue

variable {g : U → B} {u v : U → A} {R : I × U → A} {h : Glue u g → Glue v g}

def Change (R : I × U → A) (h : Glue u g → Glue v g) : Prop :=
  Continuous h ∧ (∀ x, h (a u g x) = a v g x) ∧
    ∃ H : I × B → Glue v g, Continuous H ∧ (∀ z, H (0,z) = b v g z) ∧
      (∀ z, H (1,z) = h (b u g z)) ∧ ∀ t z, H (t,g z) = a v g (R (t,z))

lemma change (hg : Hep g) (cR : Continuous R)
    (l : ∀ z, R (0,z) = v z) (r : ∀ z, R (1,z) = u z) :
    ∃ h : Glue u g → Glue v g, Change R h := by
  obtain ⟨H,cH,i,j⟩ := hg _ _ (bc v g) ((ac v g).comp cR)
    (fun z ↦ by rw [Function.comp_apply,l,ab])
  obtain ⟨k,ck,m,n⟩ := lift (f := u) (g := g) (ac v g)
    (cH.comp ((continuous_const (y := 1)).prodMk continuous_id))
    (fun z ↦ ((j 1 z).trans (congrArg (a v g) (r z))).symm)
  exact ⟨k,ck,m,H,cH,i,fun z ↦ (n z).symm,j⟩

variable [CompactSpace B] [T2Space B] [CompactSpace U]

lemma Change.cancel {k : Glue v g → Glue u g} (hg : Hep g) (cg : Continuous g)
    (ig : Function.Injective g) (p : Change R h)
    (q : Change (fun z ↦ R (unitInterval.symm z.1,z.2)) k) : Ht (h ∘ k) id := by
  obtain ⟨ch,ah,F,cF,l,r,d⟩ := p
  obtain ⟨_,ak,G,cG,m,n,s⟩ := q
  obtain ⟨H,cH,e,w,t⟩ := hg.same cg ig
    (F := fun z ↦ F (unitInterval.symm z.1,z.2)) (by fun_prop) (ch.comp cG)
    (by simp [r,m]) (by intro t z; simp [d,s,ah])
  apply Ht.symm
  apply Glue.ht ((ac v g).comp continuous_snd) cH
  · intro i z
    rw [t,Function.comp_apply,unitInterval.symm_one,l,ab]
  · exact fun _ ↦ rfl
  · intro z
    rw [e,unitInterval.symm_one,l]; rfl
  · intro x
    change a v g x = h (k (a v g x))
    rw [ak,ah]
  · intro z
    rw [w]
    exact congrArg h (n z)

lemma Change.he (hg : Hep g) (cg : Continuous g) (ig : Function.Injective g)
    (p : Change R h) (cR : Continuous R)
    (l : ∀ z, R (0,z) = v z) (r : ∀ z, R (1,z) = u z) : He h := by
  obtain ⟨k,q⟩ := change hg (R := fun z ↦ R (unitInterval.symm z.1,z.2))
    (by fun_prop) (by simpa using r) (by simpa using l)
  exact ⟨p.1,k,q.1,q.cancel hg cg ig (by simpa using p),p.cancel hg cg ig q⟩

lemma same (hg : Hep g) (cg : Continuous g) (ig : Function.Injective g)
    (e : Ht u v) : Same (Glue u g) (Glue v g) := by
  obtain ⟨R,cR,l,r⟩ := e.symm
  obtain ⟨k,p⟩ := change hg cR l r
  exact ⟨k,p.he hg cg ig cR l r⟩

lemma move_base (hg : Hep g) (cg : Continuous g) (ig : Function.Injective g)
    (cu : Continuous u) {f : A → A} (e : Ht (id : A → A) f)
    (k : Glue u g → Glue (f ∘ u) g) (_ck : Continuous k)
    (s : ∀ x, k (a u g x) = a _ _ (f x)) (t : ∀ x, k (b u g x) = b _ _ x) : He k := by
  obtain ⟨F,cF,l,r⟩ := e
  let R (z : I × U) := F (unitInterval.symm z.1,u z.2)
  have cR : Continuous R := by unfold R; fun_prop
  obtain ⟨j,cj,m,H,cH,i,n,w⟩ := change (u := u) (v := f ∘ u) hg cR
    (by simp [R,r]) (by simp [R,l])
  have p : Change R j := ⟨cj,m,H,cH,i,n,w⟩
  apply (p.he hg cg ig cR (by simp [R,r]) (by simp [R,l])).ht
  apply Glue.ht ((ac (f ∘ u) g).comp cF)
    (G := fun z ↦ H (unitInterval.symm z.1,z.2)) (by fun_prop)
  · simp [w,R]
  · simp [l,m]
  · simp [n]
  · simp [r,s]
  · simp [i,t]

lemma base (hg : Hep g) (cg : Continuous g) (ig : Function.Injective g)
    (cu : Continuous u) {f : A → X} (p : He f) :
    Same (Glue u g) (Glue (f ∘ u) g) := by
  obtain ⟨cf,r,cr,l,m⟩ := p
  obtain ⟨j,cj,ja,jb⟩ := lift (f := u) (g := g)
    ((ac (f ∘ u) g).comp cf) (bc (f ∘ u) g) (fun z ↦ ab (f ∘ u) g z)
  obtain ⟨k,ck,ka,kb⟩ := lift (f := f ∘ u) (g := g)
    ((ac (r ∘ f ∘ u) g).comp cr) (bc (r ∘ f ∘ u) g) (fun z ↦ ab (r ∘ f ∘ u) g z)
  obtain ⟨i,ci,ia,ib⟩ := lift (f := r ∘ f ∘ u) (g := g)
    ((ac (f ∘ r ∘ f ∘ u) g).comp cf) (bc (f ∘ r ∘ f ∘ u) g)
    (fun z ↦ ab (f ∘ r ∘ f ∘ u) g z)
  have q := He.six cj ck ci
    (move_base hg cg ig cu l.symm _ (ck.comp cj) (by simp [ja,ka,Function.comp_assoc]) (by simp [jb,kb,Function.comp_assoc]))
    (move_base hg cg ig (cf.comp cu) m.symm _ (ci.comp ck) (by simp [ka,ia,Function.comp_assoc]) (by simp [kb,ib,Function.comp_assoc]))
  exact (same hg cg ig (l.symm.pre cu)).trans (Same.symm ⟨k,q⟩)

end Glue

def banks (U : Type) : U ⊕ U → I × U := Sum.elim (0,·) (1,·)

lemma banks_c : Continuous (banks U) :=
  continuous_sum_dom.mpr ⟨continuous_const.prodMk continuous_id,continuous_const.prodMk continuous_id⟩

omit [TopologicalSpace U] in
lemma banks_i : Function.Injective (banks U) := by
  rintro (a|a) (b|b) h <;> simp [banks] at h ⊢ <;> assumption

lemma banks_h [CompactSpace U] [T2Space U] : Hep (banks U) := by
  apply Ndr.hep (p := fun z : I × U ↦ ends z.1) _ banks_c banks_i
  · rintro ⟨t,z⟩
    constructor
    · rintro (h|h)
      · exact ⟨.inl z,Prod.ext h rfl⟩
      · exact ⟨.inr z,Prod.ext h rfl⟩
    · rintro ⟨a|a,h⟩
      · exact .inl (congrArg Prod.fst h)
      · exact .inr (congrArg Prod.fst h)
  · obtain ⟨u,H,cu,cH,hu,l,r,d⟩ := ends_ndr
    exact ⟨_,fun z : I × I × U ↦ (H (z.1,z.2.1),z.2.2),cu.comp continuous_fst,
      by fun_prop,fun _ ↦ hu _,fun z ↦ Prod.ext (l _) rfl,
      fun z h ↦ ⟨(r _ h).1,fun t ↦ Prod.ext ((r _ h).2 t) rfl⟩,fun _ _ ↦ d _ _⟩

def joinMap (f : U → A) (g : U → B) := Sum.map f g

abbrev DC (f : U → A) (g : U → B) := Glue (joinMap f g) (banks U)

namespace DC

variable {f : U → A} {g : U → B}

def left (f : U → A) (g : U → B) (x : A) : DC f g := Glue.a _ _ (Sum.inl x)
def right (f : U → A) (g : U → B) (x : B) : DC f g := Glue.a _ _ (Sum.inr x)
def mid (f : U → A) (g : U → B) : I × U → DC f g := Glue.b _ _

lemma lc : Continuous (left f g) := (Glue.ac _ _).comp continuous_inl
lemma rc : Continuous (right f g) := (Glue.ac _ _).comp continuous_inr
lemma mc : Continuous (mid f g) := Glue.bc _ _

lemma zero (x : U) : mid f g (0,x) = left f g (f x) :=
  (Glue.ab (joinMap f g) (banks U) (.inl x)).symm

lemma one (x : U) : mid f g (1,x) = right f g (g x) :=
  (Glue.ab (joinMap f g) (banks U) (.inr x)).symm

lemma lift [T2Space X] {p : A → X} {q : B → X} {R : I × U → X}
    (cp : Continuous p) (cq : Continuous q) (cR : Continuous R)
    (l : ∀ z, R (0,z) = p (f z)) (r : ∀ z, R (1,z) = q (g z)) :
    ∃ k : DC f g → X, Continuous k ∧ (∀ x, k (left f g x) = p x) ∧
      (∀ x, k (right f g x) = q x) ∧ ∀ z, k (mid f g z) = R z := by
  obtain ⟨k,ck,a,b⟩ := Glue.lift (f := joinMap f g) (g := banks U) (p := Sum.elim p q)
    (continuous_sum_dom.mpr ⟨cp,cq⟩) cR (by
      rintro (x|x)
      · exact (l x).symm
      · exact (r x).symm)
  exact ⟨k,ck,fun x ↦ a (.inl x),fun x ↦ a (.inr x),b⟩

lemma restrict_ex {r : V → U} (c : Continuous r) :
    ∃ k : DC (f ∘ r) (g ∘ r) → DC f g, Continuous k ∧
      (∀ x, k (Glue.a _ _ x) = Glue.a _ _ x) ∧
      ∀ z, k (mid _ _ z) = mid _ _ (z.1,r z.2) := by
  obtain ⟨k,ck,a,b,d⟩ := lift (f := f ∘ r) (g := g ∘ r)
    (lc (f := f) (g := g)) rc (R := fun z ↦ mid f g (z.1,r z.2))
    (mc.comp (by fun_prop)) (fun _ ↦ zero _) (fun _ ↦ one _)
  exact ⟨k,ck,by rintro (x|x); exact a _; exact b _,d⟩

variable [CompactSpace U] [T2Space U]

lemma restrict_id (cf : Continuous f) (cg : Continuous g) {r : U → U}
    (e : Ht id r) (k : DC (f ∘ r) (g ∘ r) → DC f g) (ck : Continuous k)
    (a : ∀ x, k (Glue.a _ _ x) = Glue.a _ _ x)
    (b : ∀ z, k (mid _ _ z) = mid _ _ (z.1,r z.2)) : He k := by
  obtain ⟨F,cF,l,m⟩ := e
  let R (z : I × (U ⊕ U)) := joinMap f g (Sum.map (fun x ↦ F (z.1,x)) (fun x ↦ F (z.1,x)) z.2)
  have cR : Continuous R := by
    convert ((cf.comp cF).sumMap (cg.comp cF)).comp Homeomorph.prodSumDistrib.continuous using 1
    funext ⟨t,x⟩
    cases x <;> rfl
  have h : Glue.Change R k := by
    refine ⟨ck,a,fun z ↦ mid f g (z.2.1,F (z.1,z.2.2)),mc.comp (by fun_prop),?_,?_,?_⟩
    · intro z; simp [l,mid]
    · intro z; simp only [m]; exact (b z).symm
    · rintro t (x|x)
      · exact zero _
      · exact one _
  exact h.he banks_h banks_c banks_i cR (by rintro (x|x) <;> simp [R,l,joinMap])
    (by rintro (x|x) <;> simp [R,m,joinMap])


lemma restrict_same [CompactSpace V] [T2Space V] (cf : Continuous f) (cg : Continuous g)
    {r : V → U} (h : He r) : Same (DC f g) (DC (f ∘ r) (g ∘ r)) := by
  obtain ⟨cr,s,cs,l,m⟩ := h
  obtain ⟨j,cj,ja,jb⟩ := restrict_ex (f := f) (g := g) cr
  obtain ⟨k,ck,ka,kb⟩ := restrict_ex (f := f ∘ r) (g := g ∘ r) cs
  obtain ⟨i,ci,ia,ib⟩ := restrict_ex (f := f ∘ r ∘ s) (g := g ∘ r ∘ s) cr
  have q := He.six ci ck cj
    (restrict_id (cf.comp cr) (cg.comp cr) l.symm _
      (ck.comp ci) (fun x ↦ (congrArg k (ia x)).trans (ka x))
      (fun z ↦ (congrArg k (ib z)).trans (kb _)))
    (restrict_id cf cg m.symm _ (cj.comp ck) (fun x ↦ (congrArg j (ka x)).trans (ja x))
      (fun z ↦ (congrArg j (kb z)).trans (jb _)))
  exact (Same.symm ⟨_,restrict_id cf cg m.symm _ (cj.comp ck)
    (fun x ↦ (congrArg j (ka x)).trans (ja x))
    (fun z ↦ (congrArg j (kb z)).trans (jb _))⟩).trans ⟨_,q⟩

omit [CompactSpace U] [T2Space U] in
lemma glue [T2Space B] (cf : Continuous f) (_cg : Continuous g) (hg : Hep g) :
    Same (Glue f g) (DC f g) := by
  obtain ⟨p,cp,i,j,k⟩ := lift (f := f) (g := g) (Glue.ac f g) (Glue.bc f g)
    (R := fun z ↦ Glue.a f g (f z.2)) (by have := Glue.ac f g; fun_prop)
    (fun _ ↦ rfl) (fun _ ↦ Glue.ab f g _)
  obtain ⟨F,cF,l,r⟩ := hg _ (fun z ↦ mid f g (unitInterval.symm z.1,z.2)) rc
    (mc.comp (by fun_prop)) (by simp [one])
  obtain ⟨q,cq,a,b⟩ := Glue.lift (f := f) (g := g) lc
    (cF.comp ((continuous_const (y := 1)).prodMk continuous_id))
    (by intro z; simp [r,zero])
  refine ⟨q,cq,p,cp,Ht.symm ?_,Ht.symm ?_⟩
  · apply Glue.ht ((Glue.ac f g).comp continuous_snd) (cp.comp cF)
    · simp [r,k]
    · exact fun _ ↦ rfl
    · simp [l,j]
    · simp [a,i]
    · simp [b]
  · let G := Sum.elim (fun z : I × A ↦ left f g z.2) F ∘
      (Homeomorph.prodSumDistrib : I × (A ⊕ B) ≃ₜ _)
    have cG : Continuous G := by
      unfold G
      apply Continuous.comp _ Homeomorph.prodSumDistrib.continuous
      exact continuous_sum_dom.mpr ⟨lc.comp continuous_snd,cF⟩
    let H (z : I × I × U) := mid f g (min (unitInterval.symm z.1) z.2.1,z.2.2)
    have cH : Continuous H := mc.comp (by fun_prop)
    apply Glue.ht cG cH
    · rintro t (x|x)
      · change left f g (f x) = mid f g (min _ 0,x)
        rw [min_eq_right (show (0:I) ≤ _ from (unitInterval.symm t).property.1),zero]
      · change F (t,g x) = mid f g (min _ 1,x)
        rw [min_eq_left (show _ ≤ (1:I) from (unitInterval.symm t).property.2),r]
    · rintro (x|x)
      · rfl
      · exact l x
    · intro z
      change mid f g (min (unitInterval.symm 0) z.1,z.2) = mid f g z
      rw [unitInterval.symm_zero,min_eq_right (show z.1 ≤ 1 from z.1.property.2)]
    · rintro (x|x)
      · change left f g x = q (p (left f g x))
        rw [i,a]
      · change F (1,x) = q (p (right f g x))
        rw [j,b]; rfl
    · intro z
      change mid f g (min (unitInterval.symm 1) z.1,z.2) = q (p (mid f g z))
      rw [unitInterval.symm_one,min_eq_left (show 0 ≤ z.1 from z.1.property.1),zero,k,a]

end DC

end Twist
end


noncomputable section
namespace Twist

open Manifold OMA.S_mo_436667
open scoped ContDiff Topology unitInterval

open Filter Set

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

def euc (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    V ≃L[ℝ] E (Module.finrank ℝ V) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [E])

def quad (x : V) := ‖euc V x‖ ^ 2

lemma quad_s : ContDiff ℝ ∞ (quad : V → ℝ) := (euc V).contDiff.norm_sq ℝ

lemma quad_nn (x : V) : 0 ≤ quad x := sq_nonneg _

lemma quad_z : quad (0 : V) = 0 := by simp [quad]

lemma quad_eq {x : V} : quad x = 0 ↔ x = 0 := by simp [quad]

lemma quad_mul (t : ℝ) (x : V) : quad (t • x) = t^2 * quad x := by
  simp [quad,norm_smul,mul_pow]

abbrev Block (h : V → ℝ) := {x // h x ≤ 0}


structure Reg (h : V → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ h
  compact : IsCompact {x | h x ≤ 0}
  nonzero : ∀ x, h x = 0 → fderiv ℝ h x ≠ 0

variable {h : V → ℝ}

lemma Reg.field (r : Reg h) : ∃ v : V → V, ContDiff ℝ ∞ v ∧
    ∀ x, h x = 0 → fderiv ℝ h x (v x) ≠ 0 := by
  let e := euc V
  let j := InnerProductSpace.toDual ℝ (E (Module.finrank ℝ V))
  let k := fun x ↦ (fderiv ℝ h x).comp e.symm.toContinuousLinearMap
  have ck : ContDiff ℝ ∞ k :=
    (r.smooth.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const
  refine ⟨fun x ↦ e.symm (j.symm (k x)),
    e.symm.contDiff.comp (j.symm.contDiff.comp ck), fun x hx a ↦ r.nonzero x hx ?_⟩
  have b : inner ℝ (j.symm (k x)) (j.symm (k x)) = 0 :=
    InnerProductSpace.toDual_symm_apply.trans a
  have c : k x = 0 := (map_eq_zero_iff _ j.symm.injective).mp (inner_self_eq_zero.mp b)
  ext y
  have d := DFunLike.congr_fun c (e y)
  simpa [k] using d

lemma near_inj {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {s : Set X} (cs : IsCompact s) {f : X → Y} (cf : Continuous f) (i : InjOn f s)
    (l : ∀ x ∈ s, ∃ u ∈ 𝓝 x, InjOn f u) :
    ∃ u : Set X, IsOpen u ∧ s ⊆ u ∧ InjOn f u := by
  let R := {z : X × X | f z.1 = f z.2 → z.1 = z.2}
  have b : s ×ˢ s ⊆ interior R := by
    rintro ⟨x,y⟩ ⟨a,b⟩
    rw [mem_interior_iff_mem_nhds]
    by_cases e : f x = f y
    · obtain rfl := show x = y from i a b e
      obtain ⟨u,m,h⟩ := l x a
      exact mem_of_superset (prod_mem_nhds m m) (fun _ q ↦ h q.1 q.2)
    · exact mem_of_superset ((isOpen_ne_fun (cf.comp continuous_fst)
        (cf.comp continuous_snd)).mem_nhds (show f (x,y).1 ≠ f (x,y).2 from e))
        (fun _ q r ↦ (q r).elim)
  obtain ⟨u,v,ou,ov,su,sv,t⟩ := generalized_tube_lemma cs cs isOpen_interior b
  exact ⟨u ∩ v,ou.inter ov,subset_inter su sv,fun x a y b ↦
    show (x,y) ∈ R from interior_subset (t ⟨a.1,b.2⟩)⟩

def IsoAt (f : V → V) (x : V) := ∃ e : V ≃L[ℝ] V, HasFDerivAt f e.toContinuousLinearMap x

lemma iso_at {f : V → V} {x : V} {L : V →L[ℝ] V} (d : HasFDerivAt f L x)
    (a : ∀ y, L y = 0 → y = 0) : IsoAt f x := by
  have i : Function.Injective L.toLinearMap :=
    LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr a)
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap
    ⟨i,LinearMap.injective_iff_surjective.mp i⟩).toContinuousLinearEquiv,d⟩

lemma IsoAt.near {f : V → V} {x : V} (i : IsoAt f x) (c : ContDiff ℝ ∞ f) :
    ∀ᶠ y in 𝓝 x, IsoAt f y := by
  let := FiniteDimensional.complete ℝ V
  obtain ⟨e,d⟩ := i
  have a : IsUnit (fderiv ℝ f x) := ⟨e.toUnit,d.fderiv.symm⟩
  have b := (c.fderiv_right (m := ∞) (by simp)).continuous.continuousAt
    (Units.isOpen.mem_nhds a)
  filter_upwards [b] with y hy
  change IsUnit (fderiv ℝ f y) at hy
  refine ⟨ContinuousLinearEquiv.ofUnit hy.unit, ?_⟩
  change HasFDerivAt f (↑hy.unit : V →L[ℝ] V) y
  rw [hy.unit_spec]
  exact (c.differentiable (by simp) y).hasFDerivAt

lemma local_inv {f : V → V} {x : V} (i : IsoAt f x) (c : ContDiff ℝ ∞ f) :
    ∃ g : V → V, ContDiffAt ℝ ∞ g (f x) ∧
      (∀ᶠ y in 𝓝 x, g (f y) = y) ∧ (∀ᶠ z in 𝓝 (f x), f (g z) = z) := by
  let := FiniteDimensional.complete ℝ V
  obtain ⟨e,d⟩ := i
  have a := c.contDiffAt.hasStrictFDerivAt' d (by simp)
  exact ⟨_, c.contDiffAt.to_localInverse d (by simp),a.eventually_left_inverse,
    a.eventually_right_inverse⟩

lemma compact_inv {f : V → V} {s : Set V} (c : ContDiff ℝ ∞ f)
    (cs : IsCompact s) (i : InjOn f s) (l : ∀ x ∈ s, IsoAt f x) :
    ∃ g : V → V, ∀ x ∈ s, (∀ᶠ y in 𝓝 x, g (f y) = y) ∧
      ∀ᶠ z in 𝓝 (f x), f (g z) = z ∧ ContDiffAt ℝ ∞ g z := by
  obtain ⟨u,o,t,j⟩ := near_inj cs c.continuous i (by
    intro x hx
    obtain ⟨g,_,e,_⟩ := local_inv (l x hx) c
    exact ⟨_,e,fun a ha b hb r ↦ Eq.trans (Eq.symm ha) ((congrArg g r).trans hb)⟩)
  let g := Function.invFunOn f u
  have a : ∀ x ∈ u, g (f x) = x := fun x hx ↦ j.leftInvOn_invFunOn hx
  have b : ∀ x ∈ u, IsoAt f x → ContDiffAt ℝ ∞ g (f x) := by
    intro x hx ix
    obtain ⟨k,ck,p,q⟩ := local_inv ix c
    have m : k (f x) ∈ u := p.self_of_nhds.symm ▸ hx
    apply ck.congr_of_eventuallyEq
    filter_upwards [q,ck.continuousAt (o.mem_nhds m)] with y hy my
    exact (congrArg g hy.symm).trans (a _ my)
  refine ⟨g,fun x hx ↦ ⟨mem_of_superset (o.mem_nhds (t hx)) (fun y ↦ a y),?_⟩⟩
  obtain ⟨k,ck,p,q⟩ := local_inv (l x hx) c
  have m : k (f x) ∈ u := p.self_of_nhds.symm ▸ t hx
  have n : IsoAt f (k (f x)) := p.self_of_nhds.symm ▸ l x hx
  filter_upwards [q,ck.continuousAt (o.mem_nhds m),
    ck.continuousAt.eventually (n.near c)] with y hy my iy
  rw [← hy]
  exact ⟨congrArg f (a _ my),b _ my iy⟩

def sleeve (h : V → ℝ) (v : V → V) (z : V × ℝ) := (z.1 + z.2 • v z.1,h z.1)

omit [FiniteDimensional ℝ V] in
lemma sleeve_s (r : Reg h) {v : V → V} (cv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (sleeve h v) := by
  unfold sleeve
  have := r.smooth
  fun_prop

lemma sleeve_iso (r : Reg h) {v : V → V} (cv : ContDiff ℝ ∞ v)
    {x : V} (n : fderiv ℝ h x (v x) ≠ 0) : IsoAt (sleeve h v) (x,0) := by
  have a := hasFDerivAt_fst (𝕜 := ℝ) (p := (x,(0 : ℝ)))
  have b := hasFDerivAt_snd (𝕜 := ℝ) (p := (x,(0 : ℝ)))
  have c := (cv.differentiable (by simp) x).hasFDerivAt.comp (x,0) a
  have d := (r.smooth.differentiable (by simp) x).hasFDerivAt.comp (x,0) a
  apply iso_at ((a.add (b.smul c)).prodMk d)
  rintro ⟨y,t⟩ e
  have p : y + t • v x = 0 := by simpa using congrArg Prod.fst e
  have q : fderiv ℝ h x y = 0 := congrArg Prod.snd e
  have w := congrArg (fderiv ℝ h x) p
  simp [q,n] at w
  simp [w] at p
  simp [w,p]

omit [FiniteDimensional ℝ V] in
lemma Reg.zero_compact (r : Reg h) : IsCompact {x | h x = 0} := by
  exact r.compact.of_isClosed_subset (isClosed_eq r.smooth.continuous continuous_const)
    (fun _ ha ↦ le_of_eq ha)

lemma Reg.inverse (r : Reg h) :
    ∃ v : V → V, ∃ g : V × ℝ → V × ℝ, ContDiff ℝ ∞ v ∧
      ∀ x, h x = 0 → (∀ᶠ y in 𝓝 (x,(0 : ℝ)), g (sleeve h v y) = y) ∧
        ∀ᶠ z in 𝓝 (x,(0 : ℝ)), sleeve h v (g z) = z ∧ ContDiffAt ℝ ∞ g z := by
  obtain ⟨v,cv,n⟩ := r.field
  have cs := r.zero_compact.prod (isCompact_singleton (x := (0 : ℝ)))
  obtain ⟨g,p⟩ := compact_inv (sleeve_s r cv) cs (by
    rintro ⟨x,t⟩ ⟨_,ht⟩ ⟨y,s⟩ ⟨_,hs⟩ e
    change t = 0 at ht
    change s = 0 at hs
    simpa [sleeve,ht,hs] using congrArg Prod.fst e)
    (by rintro ⟨x,t⟩ ⟨hx,ht⟩; change t = 0 at ht; subst t; exact sleeve_iso r cv (n x hx))
  refine ⟨v,g,cv,fun x hx ↦ ?_⟩
  simpa [show sleeve h v (x,0) = (x,0) by simp [sleeve,hx]] using p (x,0) ⟨hx,rfl⟩

lemma tube_at {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p : X × Y → Prop} {s : Set X} {y : Y} (c : IsCompact s)
    (e : ∀ x ∈ s, ∀ᶠ z in 𝓝 (x,y), p z) :
    ∃ u : Set X, IsOpen u ∧ s ⊆ u ∧ ∀ᶠ t in 𝓝 y, ∀ x ∈ u, p (x,t) := by
  obtain ⟨u,v,o,h,a,b,d⟩ := generalized_tube_lemma c (isCompact_singleton (x := y))
    (isOpen_interior (s := {z | p z})) (by
      rintro ⟨x,t⟩ ⟨hx,ht⟩
      obtain rfl := show t = y from ht
      exact mem_interior_iff_mem_nhds.mpr (e x hx))
  exact ⟨u,o,a,mem_of_superset (h.mem_nhds (b rfl)) (fun _ m _ n ↦ interior_subset (d ⟨n,m⟩))⟩

lemma Reg.trim (r : Reg h) :
    ∃ g : V × ℝ → V, ∃ u : Set V, ∃ δ : ℝ, 0 < δ ∧ IsOpen u ∧ {x | h x ≤ 0} ⊆ u ∧
    ∀ x ∈ u, ∀ t : ℝ, |t| ≤ δ → ContinuousAt g (x,t) ∧
      h (g (x,t)) = min (h x) t ∧ (h x ≤ t → g (x,t) = x) := by
  obtain ⟨v,g,_,a⟩ := r.inverse
  let F := fun z : V × ℝ ↦ (z.1,min (h z.1) z.2)
  have cf : Continuous F := by unfold F; have := r.smooth.continuous; fun_prop
  let R := fun z : V × ℝ ↦ if h z.1 < z.2 then z.1 else (g (F z)).1
  have b : ∀ x, h x = 0 → ∀ᶠ y in 𝓝 x, g (y,h y) = (y,0) := by
    intro x hx
    have d : Continuous fun y : V ↦ (y,(0 : ℝ)) := by fun_prop
    simpa [sleeve] using (d.continuousAt (x := x)).eventually (a x hx).1
  have m : ∀ x ∈ {x | h x ≤ 0}, ∀ᶠ z in 𝓝 (x,(0 : ℝ)), ContinuousAt R z ∧
      h (R z) = min (h z.1) z.2 ∧ (h z.1 ≤ z.2 → R z = z.1) := by
    intro x hx
    rcases (show h x ≤ 0 from hx).lt_or_eq with hlt|he
    · have o : IsOpen {z : V × ℝ | h z.1 < z.2} :=
        isOpen_lt (r.smooth.continuous.comp continuous_fst) continuous_snd
      filter_upwards [o.mem_nhds (show (x,(0 : ℝ)) ∈ _ from hlt)] with z hz
      have w : R =ᶠ[𝓝 z] Prod.fst := by
        filter_upwards [o.mem_nhds hz] with y hy using if_pos hy
      exact ⟨continuousAt_fst.congr w.symm,by rw [w.self_of_nhds,min_eq_left (le_of_lt hz)],
        fun _ ↦ w.self_of_nhds⟩
    · have w : R =ᶠ[𝓝 (x,(0 : ℝ))] fun z ↦ (g (F z)).1 := by
        filter_upwards [continuousAt_fst.eventually (b x he)] with z hz
        by_cases e : h z.1 < z.2
        · simp [R,F,e,min_eq_left e.le,hz]
        · simp [R,e]
      have d : F (x,0) = (x,0) := by simp [F,he]
      have p := (cf.continuousAt (x := (x,0))).eventually (d.symm ▸ (a x he).2 :
        ∀ᶠ z in 𝓝 (F (x,0)), sleeve h v (g z) = z ∧ ContDiffAt ℝ ∞ g z)
      filter_upwards [w.eventuallyEq_nhds,p,continuousAt_fst.eventually (b x he)] with z wz pz bz
      refine ⟨(pz.2.continuousAt.comp cf.continuousAt).fst.congr wz.symm,?_,?_⟩
      · rw [wz.self_of_nhds]
        exact congrArg Prod.snd pz.1
      · intro e
        rw [wz.self_of_nhds]
        simp [F,min_eq_left e,bz]
  obtain ⟨u,o,t,d⟩ := tube_at r.compact m
  obtain ⟨δ,p,k⟩ := Metric.mem_nhds_iff.mp d
  refine ⟨R,u,δ/2,half_pos p,o,t,fun x hx y hy ↦ k ?_ x hx⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero]
  linarith

lemma Reg.push (r : Reg h) : ∃ p : Block h → Block h,
    Ht id p ∧ ∀ x, h (p x) < 0 := by
  obtain ⟨g,u,δ,l,_,i,m⟩ := r.trim
  let y := fun z : I × Block h ↦ (z.2.val,-(z.1.val * δ))
  have cy : Continuous y := by unfold y; fun_prop
  have e (z : I × Block h) := m _ (i z.2.prop) (y z).2 (by
    simp only [y,abs_neg,abs_of_nonneg (mul_nonneg z.1.prop.1 l.le)]
    exact mul_le_of_le_one_left l.le z.1.prop.2)
  let H : I × Block h → Block h := fun z ↦
    ⟨g (y z),((e z).2.1.le.trans (min_le_left ..)).trans z.2.prop⟩
  refine ⟨fun x ↦ H (1,x), ⟨H,Continuous.subtype_mk (continuous_iff_continuousAt.mpr
    fun x ↦ (e x).1.comp (f := y) cy.continuousAt) _,fun x ↦ Subtype.ext ((e (0,x)).2.2
      (by simpa [y] using x.prop)),fun _ ↦ rfl⟩, fun x ↦ ?_⟩
  exact ((e (1,x)).2.1.le.trans (min_le_right ..)).trans_lt (by simpa [y])

omit [FiniteDimensional ℝ V] [NormedSpace ℝ V] in
lemma margin {s u : Set V} (cs : IsCompact s) (o : IsOpen u) (i : s ⊆ u) :
    ∃ δ > (0 : ℝ), ∀ x ∈ s, ∀ y, dist y x ≤ δ → y ∈ u := by
  obtain ⟨_,_,a,e⟩ := tube_at (p := fun z : V × V ↦ z.1 + z.2 ∈ u) (y := 0) cs
    (fun x hx ↦ (continuous_fst.add continuous_snd).continuousAt
      (o.mem_nhds (show (x,(0 : V)).1 + (x,(0 : V)).2 ∈ u by simpa using i hx)))
  obtain ⟨δ,l,k⟩ := Metric.mem_nhds_iff.mp e
  refine ⟨δ/2,half_pos l,fun x hx y hy ↦ ?_⟩
  have b : y - x ∈ Metric.ball (0 : V) δ := by
    rw [Metric.mem_ball,dist_zero_right,← dist_eq_norm]
    linarith
  simpa using k b x (a hx)

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

lemma smooth_approx {s : Set V} (c : IsCompact s) {f : s → W} (cf : Continuous f)
    {ε : ℝ} (p : 0 < ε) :
    ∃ g : V → W, ContDiff ℝ ∞ g ∧ ∀ x : s, dist (g x) (f x) < ε := by
  let : TietzeExtension W := TietzeExtension.of_homeo
    (Module.finBasis ℝ W).equivFun.toContinuousLinearEquiv.toHomeomorph
  obtain ⟨F,e⟩ := ContinuousMap.exists_restrict_eq c.isClosed (⟨f,cf⟩ : C(s,W))
  obtain ⟨g,d,h,_⟩ := F.continuous.exists_contDiff_approx ⊤ continuous_const (fun _ ↦ p)
  exact ⟨g,d,fun x ↦ (show F x = f x from DFunLike.congr_fun e x) ▸ h x⟩

lemma Reg.approx {k : W → ℝ} (r : Reg h) (s : Reg k) {f : Block h → Block k}
    (c : Continuous f) : ∃ g : V → W, ContDiff ℝ ∞ g ∧
      ∃ a : ∀ x : Block h, k (g x) < 0, Ht f (fun x ↦ ⟨g x,(a x).le⟩) := by
  obtain ⟨p,e,d⟩ := s.push
  let F := fun x ↦ (p (f x)).val
  have cf : Continuous F := continuous_subtype_val.comp (e.right.comp c)
  have : CompactSpace (Block h) := isCompact_iff_compactSpace.mp r.compact
  obtain ⟨δ,l,m⟩ := margin (isCompact_range cf) (isOpen_lt s.smooth.continuous continuous_const)
    (show range F ⊆ {y | k y < 0} from by rintro _ ⟨x,rfl⟩; exact d _)
  obtain ⟨g,b,a⟩ := smooth_approx r.compact cf l
  let H := fun z : I × Block h ↦ F z.2 + z.1.val • (g z.2.val - F z.2)
  have q : ∀ z, k (H z) < 0 := by
    intro z
    apply m _ (mem_range_self z.2)
    unfold H
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg z.1.prop.1,
      ← dist_eq_norm]
    exact (mul_le_of_le_one_left dist_nonneg z.1.prop.2).trans (a z.2).le
  refine ⟨g,b,fun x ↦ m _ (mem_range_self x) _ (a x).le,
    (e.pre c).trans ⟨fun z ↦ ⟨H z,(q z).le⟩,?_,?_,?_⟩⟩
  · exact Continuous.subtype_mk (by unfold H; have := b.continuous; fun_prop) _
  · intro x; exact Subtype.ext (by simp [H,F])
  · intro x; exact Subtype.ext (by simp [H])

end Twist
end


noncomputable section
namespace Twist

open Manifold OMA.S_mo_436667
open scoped ContDiff Topology unitInterval

open Set Filter

variable {V W U : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  {h : V → ℝ}

def widen (h : V → ℝ) (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (z : V × W) := h z.1 + quad z.2

omit [FiniteDimensional ℝ V] in
lemma Reg.widen (r : Reg h) (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] : Reg (Twist.widen h W) := by
  have c : ContDiff ℝ ∞ (Twist.widen h W) :=
    (r.smooth.comp contDiff_fst).add (quad_s.comp contDiff_snd)
  refine ⟨c,?_,?_⟩
  · obtain ⟨M,d⟩ := r.compact.bddAbove_image r.smooth.continuous.neg.continuousOn
    refine (r.compact.prod ((isCompact_closedBall 0 (M+1)).image
      (euc W).symm.continuous)).of_isClosed_subset (isClosed_le c.continuous continuous_const) ?_
    rintro ⟨x,y⟩ (e : h x + quad y ≤ 0)
    have l : h x ≤ 0 := by linarith [quad_nn y]
    refine ⟨l,euc W y,?_,(euc W).symm_apply_apply _⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    have b : -h x ≤ M := d ⟨x,l,rfl⟩
    unfold quad at e
    nlinarith [sq_nonneg (‖euc W y‖ - 1)]
  · rintro ⟨x,y⟩ (e : h x + quad y = 0) n
    have z : ∀ {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
        (f : A → V × W) (cf : ContDiff ℝ ∞ f) (a : A), f a = (x,y) →
        fderiv ℝ (Twist.widen h W ∘ f) a = 0 := by
      intros A _ _ f cf a ha
      rw [fderiv_comp _ (c.differentiable (by simp) _) (cf.differentiable (by simp) _),ha,n]
      simp
    have k := z (fun t : ℝ ↦ (x,t • y)) (by fun_prop) 1 (by simp)
    have D : HasDerivAt (Twist.widen h W ∘ fun t : ℝ ↦ (x,t • y))
        (2 * quad y) 1 := by
      simp only [Function.comp_def,Twist.widen,quad_mul]
      simpa using ((((hasDerivAt_id' (1 : ℝ)).pow 2).mul_const (quad y)).const_add (h x))
    have l := D.deriv
    rw [deriv,k] at l
    have hy : quad y = 0 := by simpa using l.symm
    apply r.nonzero x (by linarith)
    rw [quad_eq.mp hy] at z
    simpa [Function.comp_def,Twist.widen,quad_z] using z (fun a ↦ (a,0)) (by fun_prop) x rfl

def core (h : V → ℝ) (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (x : Block h) : Block (widen h W) :=
  ⟨(x.val,0),by simpa [widen,quad_z] using x.prop⟩

omit [FiniteDimensional ℝ V] [NormedSpace ℝ V] in
lemma core_he : He (core h W) := by
  let p : Block (widen h W) → Block h := fun x ↦ ⟨x.val.1,by
    have e : h x.val.1 + quad x.val.2 ≤ 0 := x.prop
    linarith [quad_nn x.val.2]⟩
  refine ⟨by unfold core; fun_prop,p,by unfold p; fun_prop,Ht.refl continuous_id,?_⟩
  let F := fun z : I × Block (widen h W) ↦ (z.2.val.1,z.1.val • z.2.val.2)
  have l : ∀ z, widen h W (F z) ≤ 0 := by
    intro z
    simp only [F,widen,quad_mul]
    apply le_trans _ z.2.prop
    exact add_le_add le_rfl (mul_le_of_le_one_left (quad_nn _) (by
      nlinarith [z.1.prop.1,z.1.prop.2]))
  exact ⟨fun z ↦ ⟨F z,l z⟩,Continuous.subtype_mk (by unfold F; fun_prop) _,
    fun _ ↦ Subtype.ext (by simp [F,p,core]),fun _ ↦ Subtype.ext (by simp [F])⟩

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
lemma Reg.change (r : Reg h) (f : W → V) (g : V → W)
    (cf : ContDiff ℝ ∞ f) (cg : ContDiff ℝ ∞ g)
    (e : ∀ x, f (g x) = x) (d : ∀ x, g (f x) = x) :
    Reg (h ∘ f) ∧ He (fun x : Block h ↦
      (⟨g x.val,by simpa [Function.comp,e] using x.prop⟩ : Block (h ∘ f))) := by
  refine ⟨⟨r.smooth.comp cf,?_,?_⟩,Continuous.subtype_mk
    (cg.continuous.comp continuous_subtype_val) _,
    fun x ↦ ⟨f x.val,x.prop⟩,Continuous.subtype_mk
    (cf.continuous.comp continuous_subtype_val) _,?_,?_⟩
  · refine (r.compact.image cg.continuous).of_isClosed_subset
      (isClosed_le (r.smooth.comp cf).continuous continuous_const) ?_
    exact fun x hx ↦ ⟨f x,hx,d x⟩
  · intro x l n
    apply r.nonzero (f x) l
    have q : (h ∘ f) ∘ g = h := by ext; simp [e]
    have t := fderiv_comp (𝕜 := ℝ) (f x)
      ((r.smooth.comp cf).differentiable (by simp) (g (f x))) (cg.differentiable (by simp) _)
    simpa [q,d,n] using t
  · convert Ht.refl (continuous_id (X := Block h)) using 1
    exact funext fun x ↦ Subtype.ext (e _)
  · convert Ht.refl (continuous_id (X := Block (h ∘ f))) using 1
    exact funext fun x ↦ Subtype.ext (d _)

def subIn {a b : V → ℝ} (l : ∀ x, a x ≤ 0 → b x < 0) (x : Block a) : Block b :=
  ⟨x.val,(l _ x.prop).le⟩

omit [FiniteDimensional ℝ V] [NormedSpace ℝ V] in
lemma subIn_c {a b : V → ℝ} {l : ∀ x, a x ≤ 0 → b x < 0} : Continuous (subIn l) :=
  continuous_subtype_val.subtype_mk _

lemma small_real {p : ℝ → Prop} (e : ∀ᶠ t in 𝓝 (0 : ℝ), p t) :
    ∃ t : ℝ, p t ∧ t ≠ 0 := by
  exact ((e.filter_mono (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))).and
    (show ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 from self_mem_nhdsWithin)).exists

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ V] in
lemma expand_ex (r : Reg h) (f : U → V × W) (g : V × W → U)
    (cf : ContDiff ℝ ∞ f) (cg : ContDiff ℝ ∞ g)
    (e : ∀ x, f (g x) = x) (d : ∀ x, g (f x) = x)
    {s : Set U} (cs : IsCompact s) (l : ∀ x ∈ s, h (f x).1 < 0) :
    ∃ a : U → ℝ, Reg a ∧ (∀ x ∈ s, a x < 0) ∧
    ∃ p : Block a → Block h, He p ∧ ∀ x, (p x).val = (f x.val).1 := by
  let F := fun z : U × ℝ ↦ ((f z.1).1,z.2 • (f z.1).2)
  have ct : Continuous (widen h W ∘ F) := (r.widen W).smooth.continuous.comp
    (by have := cf.continuous; unfold F; fun_prop)
  obtain ⟨_,_,i,b⟩ := tube_at (p := fun z ↦ widen h W (F z) < 0) (y := 0) cs
    (fun x hx ↦ ct.continuousAt (gt_mem_nhds (show (widen h W ∘ F) (x,0) < 0
      by simpa [F,widen,quad_z] using l x hx)))
  obtain ⟨t,a,n⟩ := small_real b
  let G := fun z : V × W ↦ g (z.1,t⁻¹ • z.2)
  have ⟨k,u⟩ := (r.widen W).change (fun x ↦ F (x,t)) G
    (by unfold F; fun_prop) (by unfold G; fun_prop)
    (fun x ↦ by simp [F,G,e,smul_inv_smul₀ n])
    (fun x ↦ by simp [G,F,inv_smul_smul₀ n,d])
  let p : Block (widen h W ∘ fun x ↦ F (x,t)) → Block h :=
    fun x ↦ ⟨(f x.val).1,by
      have l' : h (f x.val).1 + quad (t • (f x.val).2) ≤ 0 := x.prop
      linarith [quad_nn (t • (f x.val).2)]⟩
  refine ⟨_,k,fun x hx ↦ a x (i hx),p,?_,fun x ↦ rfl⟩
  have cp : Continuous p := Continuous.subtype_mk
    ((cf.continuous.comp continuous_subtype_val).fst) _
  generalize_proofs pr at u
  have w := u.comp (core_he (h := h) (W := W))
  obtain ⟨q,cq,_,hq⟩ := w.symm
  apply cq.ht
  apply Ht.symm
  apply (hq.post cp).symm.trans
  have idp : p ∘ ((fun x ↦ ⟨G x.val,pr x⟩) ∘ core h W) = id := by
    exact funext fun x ↦ Subtype.ext (by simp [core,p,G,e])
  convert Ht.refl cq.1 using 1
  exact funext fun x ↦ congrFun idp (q x)

omit [FiniteDimensional ℝ V] in
lemma shrink_ex (r : Reg h) {f : V → W} (c : ContDiff ℝ ∞ f)
    {u : Set (V × W)} (o : IsOpen u) (s : ∀ x, h x ≤ 0 → (x,f x) ∈ u) :
    ∃ a : V × W → ℝ, Reg a ∧ (∀ x, a x ≤ 0 → x ∈ u) ∧
    ∃ p : Block h → Block a, He p ∧ ∀ x, (p x).val = (x.val,f x.val) := by
  let G := fun z : (V × W) × ℝ ↦ (z.1.1,f z.1.1 + z.2 • z.1.2)
  have ct : Continuous G := by have := c.continuous; unfold G; fun_prop
  obtain ⟨_,_,i,b⟩ := tube_at (p := fun z ↦ G z ∈ u) (y := 0) (r.widen W).compact
    (fun x hx ↦ ct.continuousAt (o.mem_nhds (show G (x,0) ∈ u by
      have l : h x.1 + quad x.2 ≤ 0 := hx
      simpa [G] using s x.1 (by linarith [quad_nn x.2]))))
  obtain ⟨t,a,n⟩ := small_real b
  let F := fun z : V × W ↦ (z.1,t⁻¹ • (z.2 - f z.1))
  have d : ∀ x, G (F x,t) = x := by intro x; simp [F,G,smul_inv_smul₀ n]
  have ⟨k,v⟩ := (r.widen W).change F (fun x ↦ G (x,t))
    (by unfold F; fun_prop) (by unfold G; fun_prop)
    (fun x ↦ by simp [F,G,inv_smul_smul₀ n]) d
  exact ⟨_,k,fun x hx ↦ d x ▸ a (F x) (i hx),_,v.comp core_he,
    fun x ↦ by simp [G,core]⟩

lemma graph_ex {a : V → ℝ} {b : W → ℝ} {c : U → ℝ}
    (ra : Reg a) (rb : Reg b) (rc : Reg c)
    {f : Block c → Block a} {g : Block c → Block b} (cf : Continuous f) (cg : Continuous g) :
    ∃ A B C : U × V × W → ℝ, Reg A ∧ Reg B ∧ Reg C ∧
      ∃ (l : ∀ x, C x ≤ 0 → A x < 0) (r : ∀ x, C x ≤ 0 → B x < 0)
        (p : Block A → Block a) (q : Block B → Block b) (s : Block c → Block C),
        He p ∧ He q ∧ He s ∧ Ht f (p ∘ subIn l ∘ s) ∧ Ht g (q ∘ subIn r ∘ s) := by
  obtain ⟨F,dF,aF,eF⟩ := rc.approx ra cf
  obtain ⟨G,dG,aG,eG⟩ := rc.approx rb cg
  have k := rc.compact.image (f := fun x ↦ (x,F x,G x))
    (continuous_id.prodMk (dF.continuous.prodMk dG.continuous))
  obtain ⟨A,hA,u,p,hp,ep⟩ := expand_ex ra (fun x : U × V × W ↦ (x.2.1,x.1,x.2.2))
    (fun y ↦ (y.2.1,y.1,y.2.2)) (by fun_prop) (by fun_prop) (fun _ ↦ rfl) (fun _ ↦ rfl)
    k (by rintro _ ⟨x,hx,rfl⟩; exact aF ⟨x,hx⟩)
  obtain ⟨B,hB,v,q,hq,eq⟩ := expand_ex rb (fun x : U × V × W ↦ (x.2.2,x.1,x.2.1))
    (fun y ↦ (y.2.1,y.2.2,y.1)) (by fun_prop) (by fun_prop) (fun _ ↦ rfl) (fun _ ↦ rfl)
    k (by rintro _ ⟨x,hx,rfl⟩; exact aG ⟨x,hx⟩)
  obtain ⟨C,hC,w,s,hs,es⟩ := shrink_ex rc (dF.prodMk dG)
    ((isOpen_lt hA.smooth.continuous continuous_const).inter
      (isOpen_lt hB.smooth.continuous continuous_const))
    (fun x hx ↦ ⟨u _ ⟨x,hx,rfl⟩,v _ ⟨x,hx,rfl⟩⟩)
  refine ⟨A,B,C,hA,hB,hC,fun x hx ↦ (w x hx).1,fun x hx ↦ (w x hx).2,
    p,q,s,hp,hq,hs,?_,?_⟩
  · convert eF using 1
    exact funext fun x ↦ Subtype.ext (by simp [ep,subIn,es])
  · convert eG using 1
    exact funext fun x ↦ Subtype.ext (by simp [eq,subIn,es])

end Twist
end


noncomputable section
namespace Twist

open Manifold OMA.S_mo_436667
open scoped ContDiff Topology unitInterval

open Set Filter expNegInvGlue

def wall (t : ℝ) := expNegInvGlue (t-2) * (t-2)

def arm (a t : ℝ) := expNegInvGlue (t-1) * (a + wall t)

def half (a c t : ℝ) := expNegInvGlue (4-t^2) * c + arm a t

lemma wall_z {t : ℝ} (l : t ≤ 2) : wall t = 0 := by
  simp [wall,zero_of_nonpos (sub_nonpos.mpr l)]

lemma arm_z {a t : ℝ} (l : t ≤ 1) : arm a t = 0 := by
  simp [arm,zero_of_nonpos (sub_nonpos.mpr l)]

lemma half_l {a c t : ℝ} (l : 0 ≤ t) (h : t ≤ 1) :
    half a c t = expNegInvGlue (4-t^2) * c ∧ 0 < expNegInvGlue (4-t^2) :=
  ⟨by rw [half,arm_z h,add_zero],pos_of_pos (by nlinarith)⟩

lemma half_r {a c t : ℝ} (l : 2 ≤ t) : half a c t = expNegInvGlue (t-1) * (a + wall t) ∧
    0 < expNegInvGlue (t-1) :=
  ⟨by rw [half,zero_of_nonpos (show 4-t^2 ≤ 0 by nlinarith),zero_mul,zero_add]; rfl,
    pos_of_pos (by linarith)⟩

lemma wall_m {s t : ℝ} (l : 2 ≤ s) (k : s ≤ t) : wall s ≤ wall t :=
  mul_le_mul (expNegInvGlue.monotone (by linarith : s-2 ≤ t-2)) (by linarith)
    (by linarith) (nonneg _)

lemma half_mid {a c t : ℝ} (l : 0 ≤ t) (h : t ≤ 2) (e : c ≤ 0 → a < 0) :
    half a c t ≤ 0 → a ≤ 0 := by
  intro r
  by_contra! d
  have p : 0 < c := by by_contra! n; exact (e n).not_ge d.le
  unfold half arm at r
  rw [wall_z h,add_zero] at r
  rcases h.eq_or_lt with rfl|s
  · linarith [mul_pos (pos_of_pos (by norm_num : (0:ℝ) < 2-1)) d,
      mul_nonneg (nonneg (4-2^2)) p.le]
  · linarith [mul_pos (pos_of_pos (by nlinarith : 0 < 4-t^2)) p,
      mul_nonneg (nonneg (t-1)) d.le]

lemma half_out {a c t : ℝ} (l : 0 ≤ t) (e : c ≤ 0 → a < 0) (r : half a c t ≤ 0) :
    a ≤ 0 ∧ wall t ≤ -a := by
  rcases le_total t 2 with h|h
  · have p := half_mid l h e r
    rw [wall_z h]
    exact ⟨p,by linarith⟩
  obtain ⟨eq,p⟩ := half_r (a:=a) (c:=c) h
  rw [eq] at r
  have b := nonpos_of_mul_nonpos_right r p
  have w := wall_m le_rfl h
  rw [wall_z le_rfl] at w
  constructor <;> linarith

lemma half_slide {a c t s : ℝ} (l : 0 ≤ t) (e : c ≤ 0 → a < 0) (r : half a c t ≤ 0)
    (k : t ≤ s ∧ s ≤ 2 ∨ 2 ≤ s ∧ s ≤ t) : half a c s ≤ 0 := by
  rcases k with ⟨d,h⟩|⟨d,h⟩
  · have p := half_mid l (d.trans h) e r
    unfold half arm at *
    rw [wall_z h,add_zero]
    rw [wall_z (d.trans h),add_zero] at r
    rcases le_total c 0 with w|w
    · exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (nonneg _) w)
        (mul_nonpos_of_nonneg_of_nonpos (nonneg _) p)
    exact le_trans (add_le_add
      (mul_le_mul_of_nonneg_right (expNegInvGlue.monotone (by nlinarith : 4-s^2 ≤ 4-t^2)) w)
      (mul_le_mul_of_nonpos_right (expNegInvGlue.monotone (by linarith : t-1 ≤ s-1)) p)) r
  · rw [(half_r d).1]
    exact mul_nonpos_of_nonneg_of_nonpos (nonneg _) (by
      linarith [(half_out l e r).2,wall_m d h])

lemma half_in {a c t : ℝ} (l : 0 ≤ t) (h : t ≤ 2) (e : c ≤ 0 → a < 0)
    (r : c ≤ 0) : half a c t ≤ 0 := by
  apply half_slide (t:=0) le_rfl e _ (.inl ⟨l,h⟩)
  rw [(half_l le_rfl zero_le_one).1]
  exact mul_nonpos_of_nonneg_of_nonpos (nonneg _) r

lemma bump_d (x : ℝ) : HasDerivAt expNegInvGlue (x⁻¹ ^ 2 * expNegInvGlue x) x := by
  simpa using hasDerivAt_polynomial_eval_inv_mul 1 x

lemma half_deriv {a c t : ℝ} (l : 1 < t) (h : t ≠ 2) (e : c ≤ 0 → a < 0)
    (r : half a c t = 0) : deriv (half a c) t ≠ 0 := by
  have d := hasDerivAt_id' t
  have p := pos_of_pos (sub_pos.mpr l)
  rcases lt_or_gt_of_ne h with u|u
  · have b := half_mid (by linarith) u.le e r.le
    have w := pos_of_pos (by nlinarith : 0 < 4-t^2)
    unfold half arm at r
    rw [wall_z u.le,add_zero] at r
    have g : 0 < c := by
      by_contra! n
      linarith [mul_neg_of_pos_of_neg p (e n),mul_nonpos_of_nonneg_of_nonpos w.le n]
    have D := (((bump_d _).comp t ((d.pow 2).const_sub 4)).mul_const c).add
      (((bump_d _).comp t (d.sub_const 1)).mul_const a)
    have E : half a c =ᶠ[𝓝 t] fun s ↦
        expNegInvGlue (4-s^2) * c + expNegInvGlue (s-1) * a := by
      filter_upwards [gt_mem_nhds u] with s hs
      simp [half,arm,wall_z hs.le]
    rw [E.deriv_eq]
    refine D.deriv.trans_ne ?_
    apply ne_of_lt
    apply add_neg_of_neg_of_nonpos
    · have w1 : 0 < 4-t^2 := by nlinarith
      simp only [Pi.pow_apply,Nat.cast_ofNat, Nat.reduceSub,pow_one]
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (by linarith)) g
    · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) b
  · have b := (half_r (a:=a) (c:=c) u.le).1
    rw [b,mul_eq_zero,or_iff_right p.ne'] at r
    have D := ((bump_d _).comp t (d.sub_const 1)).mul
      ((((bump_d _).comp t (d.sub_const 2)).mul (d.sub_const 2)).const_add a)
    have E : half a c =ᶠ[𝓝 t] arm a := by
      filter_upwards [lt_mem_nhds u] with s hs using (half_r hs.le).1
    rw [E.deriv_eq]
    have v := pos_of_pos (sub_pos.mpr u)
    unfold arm wall
    refine D.deriv.trans_ne ?_
    unfold wall at r
    simp only [Pi.mul_apply,Function.comp_apply,r,mul_zero,zero_add]
    positivity
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {a b c : V → ℝ}

def bridge (a b c : V → ℝ) (z : ℝ × V) :=
  expNegInvGlue (4-z.1^2) * c z.2 + arm (a z.2) (-z.1) + arm (b z.2) z.1

lemma bridge_s (ra : Reg a) (rb : Reg b) (rc : Reg c) : ContDiff ℝ ∞ (bridge a b c) := by
  have := ra.smooth
  have := rb.smooth
  have := rc.smooth
  have l : ContDiff ℝ ∞ expNegInvGlue := expNegInvGlue.contDiff
  unfold bridge arm wall
  fun_prop

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
lemma bridge_l {t : ℝ} (l : -1 ≤ t) (x : V) :
    bridge a b c (-t,x) = half (a x) (c x) t := by
  simp [bridge,half,arm_z (show -t ≤ 1 by linarith)]

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
lemma bridge_r {t : ℝ} (l : -1 ≤ t) (x : V) :
    bridge a b c (t,x) = half (b x) (c x) t := by
  simp [bridge,half,arm_z (show -t ≤ 1 by linarith)]

lemma half_bound (ra : Reg a) (e : ∀ x, c x ≤ 0 → a x < 0) :
    ∃ M : ℝ, ∀ x t, 0 ≤ t → half (a x) (c x) t ≤ 0 → t ≤ M ∧ a x ≤ 0 := by
  obtain ⟨M,k⟩ := ra.compact.bddAbove_image ra.smooth.continuous.neg.continuousOn
  have p := pos_of_pos (by norm_num : (0:ℝ) < 1)
  refine ⟨max 3 (M / expNegInvGlue 1 + 2),fun x t ht h ↦ ?_⟩
  obtain ⟨n,d⟩ := half_out ht (e x) h
  refine ⟨?_,n⟩
  rcases le_total t 3 with u|u
  · exact le_max_of_le_left u
  apply le_max_of_le_right
  rw [← sub_le_iff_le_add, le_div_iff₀ p,mul_comm]
  exact le_trans (mul_le_mul_of_nonneg_right
    (expNegInvGlue.monotone (by linarith : 1 ≤ t-2)) (by linarith)) (d.trans (k ⟨x,n,rfl⟩))

lemma half_regular (ra : Reg a) (rc : Reg c) (e : ∀ x, c x ≤ 0 → a x < 0)
    {t : ℝ} {x : V} (l : 0 ≤ t) (r : half (a x) (c x) t = 0)
    (z : fderiv ℝ (fun y ↦ half (a y) (c y) t) x = 0)
    (d : deriv (half (a x) (c x)) t = 0) : False := by
  rcases le_or_gt t 1 with u|u
  · simp only [(half_l l u).1] at r z
    have p := (half_l (a:=a x) (c:=c x) l u).2
    rw [fderiv_const_mul (rc.smooth.differentiable (by simp) x),smul_eq_zero] at z
    exact rc.nonzero x ((mul_eq_zero.mp r).resolve_left p.ne') (z.resolve_left p.ne')
  by_cases h : t = 2
  · subst t
    have p := (half_r (a:=a x) (c:=c x) (le_refl 2)).2
    simp only [(half_r (le_refl 2)).1,wall_z (le_refl 2),add_zero] at r z
    rw [fderiv_const_mul (ra.smooth.differentiable (by simp) x),smul_eq_zero] at z
    exact ra.nonzero x ((mul_eq_zero.mp r).resolve_left p.ne') (z.resolve_left p.ne')
  exact half_deriv u h (e x) r d

lemma bridge_reg (ra : Reg a) (rb : Reg b) (rc : Reg c)
    (i : ∀ x, c x ≤ 0 → a x < 0) (j : ∀ x, c x ≤ 0 → b x < 0) : Reg (bridge a b c) := by
  have d := bridge_s ra rb rc
  refine ⟨d,?_,?_⟩
  · obtain ⟨L,l⟩ := half_bound ra i
    obtain ⟨R,r⟩ := half_bound rb j
    refine ((isCompact_Icc (a:=min (-L) 0) (b:=max R 0)).prod
      (ra.compact.union rb.compact)).of_isClosed_subset
        (isClosed_le d.continuous continuous_const) ?_
    rintro ⟨t,x⟩ (e : bridge a b c (t,x) ≤ 0)
    rcases le_total 0 t with p|p
    · rw [bridge_r (by linarith : -1 ≤ t)] at e
      have h := r x t p e
      exact ⟨⟨min_le_of_right_le p,le_max_of_le_left h.1⟩,Or.inr h.2⟩
    · rw [← neg_neg t,bridge_l (by linarith : -1 ≤ -t)] at e
      have h := l x (-t) (neg_nonneg.mpr p) e
      exact ⟨⟨min_le_of_left_le (by linarith),le_max_of_le_right p⟩,Or.inl h.2⟩
  · rintro ⟨t,x⟩ (e : bridge a b c (t,x) = 0) n
    have z : ∀ {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
        (f : A → ℝ × V) (cf : ContDiff ℝ ∞ f) (y : A), f y = (t,x) →
        fderiv ℝ (bridge a b c ∘ f) y = 0 := by
      intros A _ _ f cf y hy
      rw [fderiv_comp _ (d.differentiable (by simp) _) (cf.differentiable (by simp) _),hy,n]
      simp
    rcases le_total 0 t with p|p
    · have h : -1 < t := by linarith
      rw [bridge_r h.le] at e
      apply half_regular rb rc j p e
      · simpa only [Function.comp_def,bridge_r h.le] using z (fun y ↦ (t,y)) (by fun_prop) x rfl
      have E : half (b x) (c x) =ᶠ[𝓝 t] bridge a b c ∘ fun s ↦ (s,x) := by
        filter_upwards [lt_mem_nhds h] with s hs using (bridge_r hs.le x).symm
      rw [E.deriv_eq,deriv,z _ (by fun_prop) t rfl]
      rfl
    · have h : -1 < -t := by linarith
      rw [← neg_neg t,bridge_l h.le] at e
      apply half_regular ra rc i (neg_nonneg.mpr p) e
      · simpa only [Function.comp_def,bridge_l h.le] using
          z (fun y ↦ (- -t,y)) (by fun_prop) x (by simp)
      have E : half (a x) (c x) =ᶠ[𝓝 (-t)] bridge a b c ∘ fun s ↦ (-s,x) := by
        filter_upwards [lt_mem_nhds h] with s hs using (bridge_l hs.le x).symm
      rw [E.deriv_eq,deriv,z _ (by fun_prop) (-t) (by simp)]
      rfl

end Twist
end


noncomputable section
namespace Twist

open Manifold OMA.S_mo_436667
open scoped ContDiff Topology unitInterval

open Set

lemma he_slide {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space Y] {f : X → Y} (cf : Continuous f) (i : Function.Injective f)
    {H : I × Y → Y} (c : Continuous H) (l : ∀ y, H (0,y) = y)
    (r : ∀ y, H (1,y) ∈ range f) (s : ∀ t x, H (t,f x) ∈ range f) : He f := by
  choose g e using r
  choose G d using s
  have h := (cf.isClosedEmbedding i).isEmbedding
  refine ⟨cf,g,h.continuous_iff.mpr ?_,Ht.symm ⟨Function.uncurry G,h.continuous_iff.mpr ?_,?_,?_⟩,
    Ht.symm ⟨H,c,l,fun y ↦ (e y).symm⟩⟩
  · exact (c.comp (continuous_const.prodMk continuous_id)).congr fun y ↦ (e y).symm
  · exact (c.comp (continuous_fst.prodMk (cf.comp continuous_snd))).congr
      fun z ↦ (d z.1 z.2).symm
  · intro x; apply i; simp only [Function.uncurry,d,l,id]
  · intro x; apply i; simp only [Function.uncurry,d,Function.comp_apply,e]

lemma half_end {a c : ℝ} (h : a ≤ 0) : half a c 2 ≤ 0 := by
  obtain ⟨e,l⟩ := half_r (a := a) (c := c) le_rfl
  rw [e,wall_z le_rfl,add_zero]
  exact mul_nonpos_of_nonneg_of_nonpos l.le h

def stretch (t : ℝ) := min 2 (max (-2) (2*t))

def drift (u : I) (t : ℝ) := (1-u.val)*t + u.val*stretch t

lemma drift_neg (u : I) (t : ℝ) : drift u (-t) = -drift u t := by
  have e : stretch (-t) = -stretch t := by unfold stretch; grind
  unfold drift
  rw [e]; ring

lemma drift_half {a c t : ℝ} (l : 0 ≤ t) (i : c ≤ 0 → a < 0)
    (e : half a c t ≤ 0) (u : I) : 0 ≤ drift u t ∧ half a c (drift u t) ≤ 0 := by
  have p : t ≤ drift u t ∧ drift u t ≤ 2 ∨ 2 ≤ drift u t ∧ drift u t ≤ t := by
    rcases le_total t 2 with h|h
    · have q : t ≤ stretch t ∧ stretch t ≤ 2 := by unfold stretch; grind
      left; unfold drift; constructor <;> nlinarith [u.prop.1,u.prop.2,q.1,q.2]
    · have q : stretch t = 2 := by unfold stretch; grind
      right; unfold drift; rw [q]; constructor <;> nlinarith [u.prop.1,u.prop.2]
  exact ⟨by grind,half_slide l i e p⟩

variable {V : Type} {a b c : V → ℝ} {i : ∀ x, c x ≤ 0 → a x < 0}
  {j : ∀ x, c x ≤ 0 → b x < 0}

def Spine (a b c : V → ℝ) (t : ℝ) (x : V) :=
  t = -2 ∧ a x ≤ 0 ∨ t = 2 ∧ b x ≤ 0 ∨ -2 ≤ t ∧ t ≤ 2 ∧ c x ≤ 0

lemma spine_slide {t : ℝ} {x : V} (e : Spine a b c t x) (u : I) :
    Spine a b c (drift u t) x := by
  rcases e with ⟨rfl,h⟩|⟨rfl,h⟩|⟨l,r,h⟩
  · left; refine ⟨?_,h⟩; norm_num [drift,stretch]; ring
  · right; left; refine ⟨?_,h⟩; norm_num [drift,stretch]; ring
  · have p : -2 ≤ stretch t ∧ stretch t ≤ 2 := by unfold stretch; grind
    right; right
    refine ⟨?_,?_,h⟩ <;> unfold drift <;> nlinarith [u.prop.1,u.prop.2,p.1,p.2]

lemma spine_end (i : ∀ x, c x ≤ 0 → a x < 0) (j : ∀ x, c x ≤ 0 → b x < 0)
    {t : ℝ} {x : V} (e : bridge a b c (t,x) ≤ 0) : Spine a b c (drift 1 t) x := by
  have r : drift 1 t = stretch t := by simp [drift]
  rw [r]
  rcases le_or_gt t (-1) with h|h
  · have k : half (a x) (c x) (-t) ≤ 0 := by
      rw [← bridge_l (by linarith),neg_neg]; exact e
    exact Or.inl ⟨by unfold stretch; grind,(half_out (by linarith) (i x) k).1⟩
  rw [bridge_r h.le] at e
  rcases le_or_gt 1 t with q|q
  · exact Or.inr (Or.inl ⟨by unfold stretch; grind,(half_out (by linarith) (j x) e).1⟩)
  right; right
  refine ⟨by unfold stretch; grind,by unfold stretch; grind,?_⟩
  rw [half,arm_z q.le,add_zero] at e
  exact nonpos_of_mul_nonpos_right e (expNegInvGlue.pos_of_pos (by nlinarith))

lemma drift_bridge (i : ∀ x, c x ≤ 0 → a x < 0) (j : ∀ x, c x ≤ 0 → b x < 0)
    {t : ℝ} {x : V} (e : bridge a b c (t,x) ≤ 0) (u : I) :
    bridge a b c (drift u t,x) ≤ 0 := by
  rcases le_total 0 t with h|h
  · rw [bridge_r (by linarith)] at e
    obtain ⟨r,k⟩ := drift_half h (j x) e u
    rw [bridge_r (by linarith)]; exact k
  · have k : half (a x) (c x) (-t) ≤ 0 := by
      rw [← bridge_l (by linarith),neg_neg]; exact e
    obtain ⟨r,d⟩ := drift_half (by linarith) (i x) k u
    rw [drift_neg] at r d
    rw [← bridge_l (by linarith),neg_neg] at d
    exact d

lemma spine_in (i : ∀ x, c x ≤ 0 → a x < 0) (j : ∀ x, c x ≤ 0 → b x < 0)
    {t : ℝ} {x : V} (e : Spine a b c t x) : bridge a b c (t,x) ≤ 0 := by
  rcases e with ⟨rfl,h⟩|⟨rfl,h⟩|⟨l,r,h⟩
  · rw [bridge_l (by norm_num)]; exact half_end h
  · rw [bridge_r (by norm_num)]; exact half_end h
  · rcases le_total 0 t with q|q
    · rw [bridge_r (by linarith)]; exact half_in q r (j x) h
    · have k := half_in (t := -t) (by linarith) (by linarith) (i x) h
      rw [← bridge_l (by linarith),neg_neg] at k
      exact k

lemma DC.cases {A B U : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace U]
    {f : U → A} {g : U → B} (z : DC f g) :
    (∃ x, z = DC.left f g x) ∨ (∃ y, z = DC.right f g y) ∨
      ∃ t x, z = DC.mid f g (t,x) := by
  rcases Glue.cases z with ⟨x|x,rfl⟩|⟨⟨t,x⟩,rfl⟩
  · exact Or.inl ⟨_,rfl⟩
  · exact Or.inr (Or.inl ⟨_,rfl⟩)
  · exact Or.inr (Or.inr ⟨_,_,rfl⟩)

variable [TopologicalSpace V]

lemma spine_map [T2Space V] (i : ∀ x, c x ≤ 0 → a x < 0) (j : ∀ x, c x ≤ 0 → b x < 0) :
    ∃ k : DC (subIn i) (subIn j) → Block (bridge a b c),
      Continuous k ∧ Function.Injective k ∧
      ∀ z, z ∈ range k ↔ Spine a b c z.val.1 z.val.2 := by
  let L (x : Block a) : Block (bridge a b c) :=
    ⟨(-2,x.val),spine_in i j (Or.inl ⟨rfl,x.prop⟩)⟩
  let R (x : Block b) : Block (bridge a b c) :=
    ⟨(2,x.val),spine_in i j (Or.inr (Or.inl ⟨rfl,x.prop⟩))⟩
  let M (x : I × Block c) : Block (bridge a b c) :=
    ⟨(4*x.1.val-2,x.2.val),spine_in i j (Or.inr (Or.inr
      ⟨by linarith [x.1.prop.1],by linarith [x.1.prop.2],x.2.prop⟩))⟩
  obtain ⟨k,ck,kl,kr,km⟩ := DC.lift (f := subIn i) (g := subIn j) (p := L) (q := R)
    (R := M) (by unfold L; fun_prop) (by unfold R; fun_prop) (by unfold M; fun_prop)
    (fun x ↦ Subtype.ext (Prod.ext (by norm_num [M,L]) rfl))
    (fun x ↦ Subtype.ext (Prod.ext (by norm_num [M,R]) rfl))
  have ul : ∀ z x, k z = L x → z = DC.left _ _ x := by
    intro z x h
    rcases DC.cases z with ⟨y,rfl⟩|⟨y,rfl⟩|⟨t,y,rfl⟩
    · rw [kl] at h
      exact congrArg _ (Subtype.ext (congrArg (fun z ↦ z.val.2) h))
    · rw [kr] at h
      have d : (2:ℝ) = -2 := congrArg (fun z ↦ z.val.1) h
      norm_num at d
    · rw [km] at h
      have d : 4*t.val-2 = -2 := congrArg (fun z ↦ z.val.1) h
      rw [show t = 0 from Subtype.ext (show t.val = 0 by linarith),DC.zero]
      exact congrArg _ (Subtype.ext (congrArg (fun z ↦ z.val.2) h))
  have ur : ∀ z x, k z = R x → z = DC.right _ _ x := by
    intro z x h
    rcases DC.cases z with ⟨y,rfl⟩|⟨y,rfl⟩|⟨t,y,rfl⟩
    · rw [kl] at h
      have d : (-2:ℝ) = 2 := congrArg (fun z ↦ z.val.1) h
      norm_num at d
    · rw [kr] at h
      exact congrArg _ (Subtype.ext (congrArg (fun z ↦ z.val.2) h))
    · rw [km] at h
      have d : 4*t.val-2 = 2 := congrArg (fun z ↦ z.val.1) h
      rw [show t = 1 from Subtype.ext (show t.val = 1 by linarith),DC.one]
      exact congrArg _ (Subtype.ext (congrArg (fun z ↦ z.val.2) h))
  refine ⟨k,ck,?_,?_⟩
  · intro z y e
    rcases DC.cases y with ⟨x,rfl⟩|⟨x,rfl⟩|⟨t,x,rfl⟩
    · exact ul _ _ (e.trans (kl x))
    · exact ur _ _ (e.trans (kr x))
    rcases DC.cases z with ⟨v,rfl⟩|⟨v,rfl⟩|⟨s,v,rfl⟩
    · exact (ul _ _ (e.symm.trans (kl v))).symm
    · exact (ur _ _ (e.symm.trans (kr v))).symm
    rw [km,km] at e
    have d : 4*s.val-2 = 4*t.val-2 := congrArg (fun z ↦ z.val.1) e
    exact congrArg _ (Prod.ext (Subtype.ext (show s.val = t.val by linarith))
      (Subtype.ext (congrArg (fun z ↦ z.val.2) e)))
  · rintro ⟨⟨t,x⟩,h⟩
    constructor
    · rintro ⟨z,e⟩
      rw [← e]
      rcases DC.cases z with ⟨v,rfl⟩|⟨v,rfl⟩|⟨s,v,rfl⟩
      · rw [kl]; exact Or.inl ⟨rfl,v.prop⟩
      · rw [kr]; exact Or.inr (Or.inl ⟨rfl,v.prop⟩)
      · rw [km]
        exact Or.inr (Or.inr ⟨show -2 ≤ 4*s.val-2 by linarith [s.prop.1],
          show 4*s.val-2 ≤ 2 by linarith [s.prop.2],v.prop⟩)
    · change Spine a b c t x → _
      rintro (⟨rfl,r⟩|⟨rfl,r⟩|⟨l,r,m⟩)
      · exact ⟨_,kl ⟨x,r⟩⟩
      · exact ⟨_,kr ⟨x,r⟩⟩
      · let u : I := ⟨(t+2)/4,by constructor <;> linarith⟩
        refine ⟨_,(km (u,⟨x,m⟩)).trans (Subtype.ext (Prod.ext ?_ rfl))⟩
        change 4*((t+2)/4)-2 = t
        ring

lemma bridge_same [CompactSpace (Block a)] [CompactSpace (Block b)] [CompactSpace (Block c)]
    [T2Space V] (i : ∀ x, c x ≤ 0 → a x < 0) (j : ∀ x, c x ≤ 0 → b x < 0) :
    Same (DC (subIn i) (subIn j)) (Block (bridge a b c)) := by
  obtain ⟨k,ck,ik,e⟩ := spine_map i j
  let H (z : I × Block (bridge a b c)) : Block (bridge a b c) :=
    ⟨(drift z.1 z.2.val.1,z.2.val.2),drift_bridge i j z.2.prop z.1⟩
  refine ⟨k,he_slide ck ik (H := H) (by unfold H drift stretch; fun_prop)
    (fun y ↦ Subtype.ext (Prod.ext (by simp [H,drift]) rfl)) ?_ ?_⟩
  · exact fun y ↦ (e _).mpr (spine_end i j y.prop)
  · exact fun t x ↦ (e _).mpr (spine_slide ((e _).mp ⟨x,rfl⟩) t)

variable {A B U X Y : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace U]
  [TopologicalSpace X] [TopologicalSpace Y]

lemma Ht.sum {f g : A → X} {p q : B → Y} (e : Ht f g) (d : Ht p q) :
    Ht (Sum.map f p) (Sum.map g q) := by
  obtain ⟨F,c,l,r⟩ := e
  obtain ⟨G,k,u,v⟩ := d
  refine ⟨Sum.map F G ∘ Homeomorph.prodSumDistrib,(c.sumMap k).comp
    Homeomorph.prodSumDistrib.continuous,?_,?_⟩
  · rintro (x|y)
    · exact congrArg Sum.inl (l x)
    · exact congrArg Sum.inr (u y)
  · rintro (x|y)
    · exact congrArg Sum.inl (r x)
    · exact congrArg Sum.inr (v y)

lemma He.sum {f : A → X} {g : B → Y} (e : He f) (d : He g) : He (Sum.map f g) := by
  obtain ⟨c,i,k,l,r⟩ := e
  obtain ⟨a,j,b,m,n⟩ := d
  refine ⟨c.sumMap a,Sum.map i j,k.sumMap b,?_,?_⟩
  · convert l.sum m using 1 <;> funext x <;> cases x <;> rfl
  · convert r.sum n using 1 <;> funext x <;> cases x <;> rfl

lemma DC.base [CompactSpace U] [T2Space U] {f : U → A} {g : U → B}
    {p : A → X} {q : B → Y} (cf : Continuous f) (cg : Continuous g) (hp : He p) (hq : He q) :
    Same (DC f g) (DC (p ∘ f) (q ∘ g)) := by
  have e : Sum.map p q ∘ joinMap f g = joinMap (p ∘ f) (q ∘ g) := by
    funext x; cases x <;> rfl
  unfold DC
  rw [← e]
  exact Glue.base banks_h banks_c banks_i (cf.sumMap cg) (hp.sum hq)

lemma DC.ht [CompactSpace U] [T2Space U] {f f' : U → A} {g g' : U → B}
    (e : Ht f f') (d : Ht g g') : Same (DC f g) (DC f' g') :=
  Glue.same banks_h banks_c banks_i (e.sum d)

def Thick (X : Type) [TopologicalSpace X] : Prop :=
  ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W) (_ : FiniteDimensional ℝ W)
    (a : W → ℝ), Reg a ∧ Same X (Block a)

lemma Thick.of_same (e : Same X Y) (h : Thick Y) : Thick X := by
  obtain ⟨W,n,l,d,h,r,q⟩ := h
  exact ⟨W,n,l,d,h,r,e.trans q⟩

lemma Thick.blocks {D L R : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]
    {a : L → ℝ} {b : R → ℝ} {c : D → ℝ} (ra : Reg a) (rb : Reg b) (rc : Reg c)
    {f : Block c → Block a} {g : Block c → Block b} (cf : Continuous f) (cg : Continuous g) :
    Thick (DC f g) := by
  obtain ⟨A,B,C,hA,hB,hC,l,r,p,q,s,hp,hq,hs,m,n⟩ := graph_ex ra rb rc cf cg
  have : CompactSpace (Block c) := isCompact_iff_compactSpace.mp rc.compact
  have : CompactSpace (Block A) := isCompact_iff_compactSpace.mp hA.compact
  have : CompactSpace (Block B) := isCompact_iff_compactSpace.mp hB.compact
  have : CompactSpace (Block C) := isCompact_iff_compactSpace.mp hC.compact
  refine ⟨_,_,_,inferInstance,_,bridge_reg hA hB hC l r,(DC.ht m n).trans ?_⟩
  exact (DC.restrict_same (hp.1.comp subIn_c) (hq.1.comp subIn_c) hs).symm.trans
    ((DC.base subIn_c subIn_c hp hq).symm.trans (bridge_same l r))

lemma Thick.dc [CompactSpace U] [T2Space U] {f : U → A} {g : U → B}
    (cf : Continuous f) (cg : Continuous g) (a : Thick A) (b : Thick B) (u : Thick U) :
    Thick (DC f g) := by
  obtain ⟨L,_,_,_,_,ra,p,hp⟩ := a
  obtain ⟨R,_,_,_,_,rb,q,hq⟩ := b
  obtain ⟨D,_,_,_,c,rc,e⟩ := u
  obtain ⟨s,hs⟩ := e.symm
  have : CompactSpace (Block c) := isCompact_iff_compactSpace.mp rc.compact
  apply Thick.of_same (DC.base cf cg hp hq)
  apply Thick.of_same (DC.restrict_same (hp.1.comp cf) (hq.1.comp cg) hs)
  exact Thick.blocks ra rb rc ((hp.1.comp cf).comp hs.1) ((hq.1.comp cg).comp hs.1)

lemma Thick.glue [CompactSpace U] [T2Space U] [T2Space B] {f : U → A} {g : U → B}
    (cf : Continuous f) (cg : Continuous g) (hg : Hep g)
    (a : Thick A) (b : Thick B) (u : Thick U) : Thick (Glue f g) :=
  Thick.of_same (DC.glue cf cg hg) (Thick.dc cf cg a b u)

end Twist
end


noncomputable section
namespace Twist

open Manifold OMA.S_mo_436667
open scoped ContDiff Topology unitInterval

variable {A B U X Y Z : Type} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace U] [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

lemma Same.bij [CompactSpace X] [T2Space Y] {f : X → Y} (cf : Continuous f)
    (i : Function.Injective f) (s : Function.Surjective f) : Same X Y :=
  .homeo (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨i,s⟩) cf)

def Good (X : Type) [TopologicalSpace X] :=
  ∀ (Z : Type) [TopologicalSpace Z] [CompactSpace Z] [T2Space Z], Thick Z → Thick (Z × X)

lemma Good.homeo (e : X ≃ₜ Y) (h : Good X) : Good Y := fun Z _ _ _ hz ↦
  Thick.of_same (.homeo ((Homeomorph.refl Z).prodCongr e.symm)) (h Z hz)

lemma Good.bij [CompactSpace X] [T2Space Y] {f : X → Y} (cf : Continuous f)
    (i : Function.Injective f) (s : Function.Surjective f) (h : Good X) : Good Y :=
  h.homeo (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨i,s⟩) cf)

lemma Good.prod [CompactSpace X] [T2Space X] (a : Good X) (b : Good Y) : Good (X × Y) :=
  fun Z _ _ _ hz ↦ Thick.of_same (.homeo (Homeomorph.prodAssoc Z X Y).symm) (b _ (a _ hz))

lemma Good.point [Unique X] : Good X := fun Z _ _ _ hz ↦
  Thick.of_same (.homeo (Homeomorph.prodUnique Z X)) hz

lemma Good.contract {x : X} (p : Ht (fun _ : X ↦ x) id) : Good X := by
  intro Z _ _ _ hz
  obtain ⟨F,c,l,r⟩ := p
  exact Thick.of_same ⟨Prod.fst, continuous_fst, fun z ↦ (z,x), by fun_prop,
    ⟨fun z ↦ (z.2.1,F (z.1,z.2.2)), by fun_prop, fun z ↦ Prod.ext rfl (l z.2),
      fun z ↦ Prod.ext rfl (r z.2)⟩, .refl continuous_id⟩ hz

lemma Good.seg : Good I :=
  .contract (x := 0) ⟨fun z ↦ z.1*z.2, by fun_prop, by simp, by simp⟩

lemma Good.disk : Good Disk :=
  .contract (x := cap 0) ⟨fun z ↦ cap (z.1.val • z.2.val), cap_c.comp (by fun_prop),
    by simp, by simp [cap_id]⟩

lemma Good.glue [CompactSpace U] [T2Space U] [T2Space A] [T2Space B]
    {f : U → A} {g : U → B} (cf : Continuous f) (cg : Continuous g) (hg : Hep g)
    (a : Good A) (b : Good B) (u : Good U) : Good (Glue f g) := by
  intro Z _ _ _ hz
  let F := Prod.map (id : Z → Z) f
  let G := Prod.map (id : Z → Z) g
  obtain ⟨k,ck,l,r⟩ := Glue.liftP (f := f) (g := g) (Z := Z)
    (Glue.ac F G) (Glue.bc F G) (fun z v ↦ Glue.ab F G (z,v))
  obtain ⟨d,cd,p,q⟩ := Glue.lift (f := F) (g := G)
    (continuous_fst.prodMk ((Glue.ac f g).comp continuous_snd))
    (continuous_fst.prodMk ((Glue.bc f g).comp continuous_snd))
    (fun z ↦ Prod.ext rfl (Glue.ab _ _ z.2))
  have h : He k := by
    refine ⟨ck,d,cd,?_,?_⟩
    · have eq : d ∘ k = id := by
        funext ⟨z,x⟩
        rcases Glue.cases x with ⟨x,rfl⟩|⟨y,rfl⟩
        · rw [Function.comp_apply,l,p]; rfl
        · rw [Function.comp_apply,r,q]; rfl
      rw [eq]; exact .refl continuous_id
    · have eq : k ∘ d = id := by
        funext x
        rcases Glue.cases x with ⟨⟨z,x⟩,rfl⟩|⟨⟨z,y⟩,rfl⟩
        · rw [Function.comp_apply,p]; exact l z x
        · rw [Function.comp_apply,q]; exact r z y
      rw [eq]; exact .refl continuous_id
  exact Thick.of_same ⟨_,h⟩ (.glue (by unfold F; fun_prop) (by unfold G; fun_prop)
    hg.prod (a Z hz) (b Z hz) (u Z hz))

lemma Thick.empty [IsEmpty X] : Thick X := by
  let f := fun _ : ℝ ↦ (1 : ℝ)
  have r : Reg f := ⟨contDiff_const,by norm_num [f],by simp [f]⟩
  have : IsEmpty (Block f) := ⟨fun x ↦ (not_le_of_gt zero_lt_one) x.property⟩
  exact ⟨ℝ,inferInstance,inferInstance,inferInstance,f,r,
    ⟨isEmptyElim,continuous_of_discreteTopology,isEmptyElim,continuous_of_discreteTopology,
      ⟨isEmptyElim,continuous_of_discreteTopology,isEmptyElim,isEmptyElim⟩,
      ⟨isEmptyElim,continuous_of_discreteTopology,isEmptyElim,isEmptyElim⟩⟩⟩

lemma Good.sum [CompactSpace A] [CompactSpace B] [T2Space A] [T2Space B]
    (a : Good A) (b : Good B) : Good (A ⊕ B) := by
  let f : Empty → A := Empty.elim
  let g : Empty → B := Empty.elim
  have h : Hep g := by
    intro X _ _ p q cp _ _
    exact ⟨p ∘ Prod.snd,cp.comp continuous_snd,fun _ ↦ rfl,fun _ u ↦ u.elim⟩
  obtain ⟨k,c,l,r⟩ := Glue.lift (f := f) (g := g) continuous_inl continuous_inr
    (fun u ↦ u.elim)
  refine Good.bij c ?_ ?_ (.glue continuous_of_discreteTopology continuous_of_discreteTopology h a b
    (fun _ _ _ _ _ ↦ Thick.empty))
  · intro x y
    rcases Glue.cases x with ⟨_,rfl⟩|⟨_,rfl⟩ <;>
      rcases Glue.cases y with ⟨_,rfl⟩|⟨_,rfl⟩ <;> simp [l,r] <;> exact fun e ↦ by rw [e]
  · rintro (x|y)
    · exact ⟨_,l x⟩
    · exact ⟨_,r y⟩

lemma Good.ends : Good (Subtype Twist.ends) := by
  let f : Unit ⊕ Unit → Subtype Twist.ends := Sum.elim
    (fun _ ↦ ⟨0,.inl rfl⟩) (fun _ ↦ ⟨1,.inr rfl⟩)
  refine Good.bij (f := f) (continuous_sum_dom.mpr ⟨continuous_const,continuous_const⟩)
    ?_ ?_ (.sum .point .point)
  · rintro (⟨⟩|⟨⟩) (⟨⟩|⟨⟩) <;> simp [f,Subtype.ext_iff]
  · rintro ⟨t,h|h⟩
    · exact ⟨.inl (),Subtype.ext h.symm⟩
    · exact ⟨.inr (),Subtype.ext h.symm⟩

lemma Good.circle : Good Circle := by
  obtain ⟨k,c,l,r⟩ := Glue.lift (f := fun _ : Subtype Twist.ends ↦ ())
    (g := Subtype.val) (p := fun _ ↦ 1) continuous_const lap.continuous
    (fun u ↦ (lap_ends u.property).symm)
  have a (x) : ∃ t, x = proj Twist.ends t := by
    rcases proj_cases x with h|h
    · exact ⟨0,h.trans (proj_e (p := Twist.ends) (.inl rfl)).symm⟩
    · exact h
  refine Good.bij c ?_ ?_ (.glue continuous_const continuous_subtype_val
    ends_ndr.incl .point .seg .ends)
  · intro x y
    obtain ⟨s,rfl⟩ := a x
    obtain ⟨t,rfl⟩ := a y
    unfold proj
    rw [r,r]
    intro h
    rcases lap_rel h with rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · exact (proj_e (p := Twist.ends) (.inl rfl)).trans (proj_e (.inr rfl)).symm
    · exact (proj_e (p := Twist.ends) (.inr rfl)).trans (proj_e (.inl rfl)).symm
  · intro z
    obtain ⟨t,rfl⟩ := lap_surj z
    exact ⟨_,r t⟩

lemma Good.union [CompactSpace A] [CompactSpace B] [T2Space A] [T2Space B]
    {p : A → Prop} {q : B → Prop} [CompactSpace (Subtype p)] [CompactSpace (Subtype q)]
    (hp : Ndr p) (a : Good A) (b : Good B) (u : Good (Subtype p)) (v : Good (Subtype q)) :
    Good {z : A × B // p z.1 ∨ q z.2} := by
  let W := {z : A × B // p z.1 ∨ q z.2}
  let f : Subtype q × Subtype p → Subtype p × B := fun z ↦ (z.2,z.1.val)
  let g : Subtype q × Subtype p → Subtype q × A := Prod.map id Subtype.val
  let i : Subtype p × B → W := fun z ↦ ⟨(z.1.val,z.2),.inl z.1.property⟩
  let j : Subtype q × A → W := fun z ↦ ⟨(z.2,z.1.val),.inr z.1.property⟩
  obtain ⟨k,c,l,r⟩ := Glue.lift (f := f) (g := g) (p := i) (q := j)
    (by unfold i; fun_prop) (by unfold j; fun_prop) (fun _ ↦ rfl)
  refine Good.bij c ?_ ?_ (.glue (by unfold f; fun_prop) (by unfold g; fun_prop)
    (Hep.prod (B := Subtype q) (Ndr.incl hp)) (u.prod b) (v.prod a) (v.prod u))
  · have mix (x : Subtype p × B) (y : Subtype q × A) (e : i x = j y) :
        Glue.a f g x = Glue.b f g y := by
      obtain ⟨ex,ey⟩ := Prod.mk.inj (congrArg Subtype.val e)
      change x.1.val = y.2 at ex
      change x.2 = y.1.val at ey
      exact (congrArg (Glue.a f g) (Prod.ext rfl ey : x = f (y.1,x.1))).trans
        ((Glue.ab _ _ _).trans (congrArg (Glue.b f g) (Prod.ext rfl ex)))
    intro x y
    rcases Glue.cases x with ⟨x,rfl⟩|⟨x,rfl⟩ <;>
      rcases Glue.cases y with ⟨y,rfl⟩|⟨y,rfl⟩ <;> simp only [l,r] <;> intro e
    · obtain ⟨h,t⟩ := Prod.mk.inj (congrArg Subtype.val e)
      exact congrArg _ (Prod.ext (Subtype.ext h) t)
    · exact mix _ _ e
    · exact (mix _ _ e.symm).symm
    · obtain ⟨h,t⟩ := Prod.mk.inj (congrArg Subtype.val e)
      exact congrArg _ (Prod.ext (Subtype.ext t) h)
  · rintro ⟨⟨x,y⟩,h|h⟩
    · exact ⟨_,l (⟨x,h⟩,y)⟩
    · exact ⟨_,r (⟨y,h⟩,x)⟩

lemma Good.moore : Good Q :=
  .glue attach_c continuous_subtype_val frame_hep .circle (.prod .seg .seg)
    (Good.union ends_ndr .seg .seg .ends .ends)

lemma Good.sphere : Good (Subtype outer) := by
  let i : Circle → Subtype outer :=
    fun z ↦ ⟨⟨z.val,by simp [Metric.mem_closedBall,Circle.norm_coe]⟩,Circle.norm_coe z⟩
  refine Good.bij (f := i) (by unfold i; fun_prop)
    (fun _ _ h ↦ Circle.ext (congrArg (fun z ↦ z.val.val) h)) ?_ .circle
  rintro ⟨x,h⟩
  exact ⟨⟨x.val,by change x.val ∈ Metric.sphere (0 : ℂ) 1; simpa [Metric.mem_sphere] using (show ‖x.val‖ = 1 from h)⟩,rfl⟩

lemma Good.smash : Good P := by
  have : CompactSpace (Subtype outer) := isCompact_iff_compactSpace.mp outer_c.isCompact
  have : Unique (Subtype (· = q0)) := ⟨⟨⟨q0,rfl⟩⟩,fun z ↦ Subtype.ext z.property⟩
  exact .glue continuous_const continuous_subtype_val
    (Ndr.incl (p := bound) (outer_ndr.union q0_w.ndr isClosed_singleton)) .point (.prod .disk .moore)
    (Good.union (q := (· = q0)) outer_ndr .disk .moore .sphere .point)

lemma Good.new : Good New :=
  .glue ka5_c j_c j_h
    (.glue kf_c kg_c kg_h .circle (.prod .seg .circle) (.sum .circle .circle))
    (.prod .circle .smash) .circle

lemma Thick.unit : Thick Unit := by
  let f : E 0 → ℝ := fun _ ↦ -1
  have r : Reg f := ⟨contDiff_const,by simp [f],
    by simp [f]⟩
  exact ⟨E 0,inferInstance,inferInstance,inferInstance,f,r,
    Same.bij (continuous_const (y := (⟨0,by simp [f]⟩ : Block f)))
      (Function.injective_of_subsingleton _) (fun y ↦ ⟨(),Subtype.ext (Subsingleton.elim _ _)⟩)⟩

lemma new_thick : Thick New :=
  Thick.of_same (.homeo (Homeomorph.uniqueProd Unit New).symm) (Good.new Unit .unit)

end Twist
end


noncomputable section
namespace Twist

open Manifold OMA.S_mo_436667
open scoped ContDiff Topology unitInterval

open Set Filter
open scoped Classical

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {h : V → ℝ} {Z X : Type} [TopologicalSpace Z] [TopologicalSpace X]

def depth (h : V → ℝ) (x : V) : ℝ :=
  if {y | 0 ≤ h y}.Nonempty then Metric.infDist x {y | 0 ≤ h y} / 2 else 1

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
lemma depth_c : Continuous (depth h) := by
  unfold depth
  split_ifs
  · exact (Metric.continuous_infDist_pt _).div_const _
  · exact continuous_const

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
lemma depth_two (x y : V) (hy : 0 ≤ h y) : 2 * depth h x ≤ dist x y := by
  rw [depth,if_pos (show {y | 0 ≤ h y}.Nonempty from ⟨y,hy⟩)]
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact Metric.infDist_le_dist_of_mem hy

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
lemma depth_le (x y : V) (hy : 0 ≤ h y) : depth h x ≤ dist x y := by
  linarith [depth_two x y hy,dist_nonneg (x := x) (y := y)]

omit [FiniteDimensional ℝ V] in
lemma Reg.deep (r : Reg h) {x : V} (hx : h x < 0) : 0 < depth h x := by
  unfold depth
  split_ifs with e
  · apply div_pos _ (by norm_num)
    rw [← Metric.infDist_pos_iff_notMem_closure e,
      (isClosed_le continuous_const r.smooth.continuous).closure_eq]
    exact not_le.mpr hx
  · exact one_pos

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
lemma inf_bound {s : Set (OnePoint V)} (h : s ∈ 𝓝 OnePoint.infty) :
    ∃ M > (0 : ℝ), ∀ y : V, M < ‖y‖ → OnePoint.some y ∈ s := by
  have a := OnePoint.tendsto_coe_infty h
  rw [coclosedCompact_eq_cocompact,mem_map,mem_cocompact] at a
  obtain ⟨k,c,i⟩ := a
  obtain ⟨M,b⟩ := c.exists_bound_of_continuousOn (f := id) continuous_id.continuousOn
  exact ⟨max 1 M,zero_lt_one.trans_le (le_max_left ..),
    fun y hy ↦ i (show y ∉ k from fun e ↦ (not_lt_of_ge
      ((b y e).trans (le_max_right ..))) hy)⟩

lemma inf_large (M : ℝ) : ∀ᶠ y in 𝓝 (OnePoint.infty : OnePoint V),
    ∀ v, y = OnePoint.some v → M < ‖v‖ := by
  rw [OnePoint.nhds_infty_eq,eventually_sup]
  refine ⟨?_,fun v e ↦ (OnePoint.infty_ne_coe v e).elim⟩
  rw [eventually_map,coclosedCompact_eq_cocompact]
  filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop M)]
    with x hx v e
  rwa [← OnePoint.coe_injective e]

lemma op_cases {V : Type} (y : OnePoint V) :
    y = OnePoint.infty ∨ ∃ v, OnePoint.some v = y :=
  or_iff_not_imp_left.mpr OnePoint.ne_infty_iff_exists.mp

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
lemma infinity_cont {f : Z → OnePoint V} {z : Z} (e : f z = OnePoint.infty)
    (l : ∀ M > (0 : ℝ), ∀ᶠ x in 𝓝 z, ∀ v, f x = OnePoint.some v → M < ‖v‖) :
    ContinuousAt f z := by
  intro s hs
  rw [e] at hs
  obtain ⟨M,p,b⟩ := inf_bound hs
  rw [mem_map]
  filter_upwards [l M p] with x hx
  change f x ∈ s
  rcases op_cases (f x) with d|⟨v,d⟩
  · exact d.symm ▸ mem_of_mem_nhds hs
  · rw [← d]
    exact b v (hx v d.symm)

def blast (u : V) (r a : ℝ) : OnePoint V :=
  if 0 < r - a * ‖u‖ then OnePoint.some ((r - a * ‖u‖)⁻¹ • u) else OnePoint.infty

omit [FiniteDimensional ℝ V] in
lemma blast_eq {u v : V} {r a : ℝ} (e : blast u r a = OnePoint.some v) :
    0 < r - a * ‖u‖ ∧ ‖u‖ = (r - a * ‖u‖) * ‖v‖ := by
  unfold blast at e
  split_ifs at e with h
  · rw [← OnePoint.coe_injective e,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),
      mul_inv_cancel_left₀ h.ne']
    exact ⟨h,rfl⟩
  · exact (OnePoint.infty_ne_coe v e).elim

omit [FiniteDimensional ℝ V] in
lemma blast_out {u : V} {r a : ℝ} (e : r ≤ a * ‖u‖) : blast u r a = OnePoint.infty :=
  if_neg (not_lt.mpr (sub_nonpos.mpr e))

omit [FiniteDimensional ℝ V] in
lemma blast_ca {u : Z → V} {r a : Z → ℝ} {z : Z}
    (cu : ContinuousAt u z) (cr : ContinuousAt r z) (ca : ContinuousAt a z) (p : 0 < r z) :
    ContinuousAt (fun y ↦ blast (u y) (r y) (a y)) z := by
  have cd := cr.sub (ca.mul cu.norm)
  by_cases h : 0 < r z - a z * ‖u z‖
  · apply (OnePoint.continuous_coe.continuousAt.comp
      ((cd.inv₀ h.ne').smul cu)).congr
    filter_upwards [cd.eventually (lt_mem_nhds h)] with y hy using (if_pos hy).symm
  have n : 0 < ‖u z‖ := by
    by_contra! w
    rw [w.antisymm (norm_nonneg _),mul_zero,sub_zero] at h
    exact h p
  refine infinity_cont (if_neg h) ?_
  intro M m
  have d : (r z - a z * ‖u z‖) * M < ‖u z‖ :=
    (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) m.le).trans_lt n
  filter_upwards [(((cd.mul (continuousAt_const (y := M))).sub cu.norm).eventually
    (gt_mem_nhds (sub_neg.mpr d)))] with y hy v e
  obtain ⟨p',d'⟩ := blast_eq e
  exact lt_of_mul_lt_mul_left ((sub_neg.mp hy).trans_eq d') p'.le

def fill (x : X) (F : Z × V → X) (z : Z × OnePoint V) :=
  z.2.elim x (fun y ↦ F (z.1,y))

lemma fill_c {x : X} {F : Z × V → X} (c : Continuous F)
    (b : ∀ u ∈ 𝓝 x, ∃ M : ℝ, ∀ z y, M < ‖y‖ → F (z,y) ∈ u) :
    Continuous (fill x F) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨z,y⟩
  rcases op_cases y with rfl|⟨v,rfl⟩
  · intro u hu
    obtain ⟨M,m⟩ := b u hu
    rw [mem_map]
    filter_upwards [continuousAt_snd.eventually (inf_large (V := V) M)] with a ha
    change fill x F a ∈ u
    rcases a with ⟨z,w⟩
    rcases op_cases w with rfl|⟨v,rfl⟩
    · exact mem_of_mem_nhds hu
    · exact m z v (ha _ rfl)
  · exact ((Topology.IsOpenEmbedding.id.prodMap
      OnePoint.isOpenEmbedding_coe).continuousAt_iff (x := (z,v))).mp c.continuousAt

def extB (x : X) (F : Z × Block h → X) : Z × OnePoint V → X :=
  fill x fun z ↦ if e : h z.2 ≤ 0 then F (z.1,⟨z.2,e⟩) else x

omit [FiniteDimensional ℝ V] [NormedSpace ℝ V] [NormedAddCommGroup V] [TopologicalSpace Z] [TopologicalSpace X] in
lemma extB_val (x : X) (F : Z × Block h → X) (z : Z) (v : Block h) :
    extB x F (z,OnePoint.some v.val) = F (z,v) := dif_pos v.prop

omit [FiniteDimensional ℝ V] [NormedSpace ℝ V] [NormedAddCommGroup V] [TopologicalSpace Z] [TopologicalSpace X] in
lemma extB_zero {x : X} {F : Z × Block h → X} (z : Z) (q : ∀ v, F (z,v) = x)
    (y : OnePoint V) : extB x F (z,y) = x := by
  rcases op_cases y with rfl|⟨v,rfl⟩
  · rfl
  change (if e : h v ≤ 0 then F (z,⟨v,e⟩) else x) = x
  split <;> simp [q]

lemma extB_c (r : Reg h) {x : X} {F : Z × Block h → X} (c : Continuous F)
    (e : ∀ z v, h v.val = 0 → F (z,v) = x) : Continuous (extB x F) := by
  apply fill_c
  · let s := {z : Z × V | h z.2 ≤ 0}
    let t := {z : Z × V | 0 ≤ h z.2}
    have d := r.smooth.continuous.comp (continuous_snd (X := Z))
    have a : s ∪ t = univ := eq_univ_of_forall fun z ↦ le_total (h z.2) 0
    rw [← continuousOn_univ,← a]
    apply ContinuousOn.union_of_isClosed _ _ (isClosed_le d continuous_const)
      (isClosed_le continuous_const d)
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (c.comp (show Continuous fun z : s ↦
        (z.val.1,(⟨z.val.2,z.prop⟩ : Block h)) from
          continuous_subtype_val.fst.prodMk (continuous_subtype_val.snd.subtype_mk _))).congr
        fun z ↦ (extB_val x F _ ⟨z.val.2,z.prop⟩).symm
    · apply continuousOn_const.congr
      intro z hz
      dsimp
      split_ifs with b
      · exact e _ _ (b.antisymm hz)
      · rfl
  · intro u hu
    obtain ⟨M,b⟩ := r.compact.exists_bound_of_continuousOn (f := id) continuous_id.continuousOn
    refine ⟨M,fun z y hy ↦ ?_⟩
    dsimp
    rw [dif_neg (show ¬ h y ≤ 0 from fun w ↦ (b _ w).not_gt hy)]
    exact mem_of_mem_nhds hu

lemma uniform_ca {A B : Type} [TopologicalSpace A] [TopologicalSpace B] [CompactSpace B]
    {F : A × B → X} (c : Continuous F) {a : A} {x : X}
    (e : ∀ b, F (a,b) = x) {s : Set X} (d : s ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 a, ∀ b, F (y,b) ∈ s := by
  obtain ⟨u,_,m,t⟩ := tube_at (p := fun z : B × A ↦ F (z.2,z.1) ∈ s)
    isCompact_univ (y := a) (fun b _ ↦ (c.comp continuous_swap).continuousAt
      (show s ∈ 𝓝 (F (a,b)) by rwa [e]))
  filter_upwards [t] with y hy b using hy b (m (mem_univ b))

lemma ignore_ca {A B : Type} [TopologicalSpace A] [TopologicalSpace B] [CompactSpace B]
    {F : A × B → X} (c : Continuous F) {a : Z → A} {b : Z → B} {z : Z}
    (d : ContinuousAt a z) {x : X} (e : ∀ v, F (a z,v) = x) :
    ContinuousAt (fun w ↦ F (a w,b w)) z := by
  intro s hs
  change s ∈ 𝓝 (F (a z,b z)) at hs
  rw [e] at hs
  rw [mem_map]
  filter_upwards [d.eventually (uniform_ca c e hs)] with y hy using hy _

structure Vanish (h : V → ℝ) (x : X) (F : OnePoint V × OnePoint V → X) : Prop where
  cont : Continuous F
  left : ∀ y, F (OnePoint.infty,y) = x
  right : ∀ y, F (y,OnePoint.infty) = x
  empty : ∀ v y, 0 ≤ h v → F (OnePoint.some v,y) = x

lemma vanish_ex (r : Reg h) {x : X} {F : Block h × OnePoint V → X} (c : Continuous F)
    (l : ∀ v y, h v.val = 0 → F (v,y) = x) (b : ∀ v, F (v,OnePoint.infty) = x) :
    ∃ G, Vanish h x G ∧ ∀ v y, G (OnePoint.some v.val,y) = F (v,y) := by
  let g := F ∘ Prod.swap
  refine ⟨extB x g ∘ Prod.swap,
    ⟨(extB_c r (c.comp continuous_swap) (fun z v e ↦ l v z e)).comp continuous_swap,
      fun _ ↦ rfl,extB_zero _ b,?_⟩,fun v y ↦ extB_val x g y v⟩
  intro v y hv
  change (if e : h v ≤ 0 then F (⟨v,e⟩,y) else x) = x
  split_ifs with e
  · exact l _ _ (e.antisymm hv)
  · rfl

end Twist
end


noncomputable section
namespace Twist

open Manifold OMA.S_mo_436667
open scoped ContDiff Topology unitInterval

open Set Filter
open scoped Classical

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {h : V → ℝ} {X : Type} [TopologicalSpace X]
  {x : X} {F : OnePoint V × OnePoint V → X}

abbrev Plate (h : V → ℝ) := Block h × OnePoint V

def onEdge (z : Plate h) := h z.1.val = 0 ∨ z.2 = OnePoint.infty

def lower (F : OnePoint V × OnePoint V → X) (z : Plate h) :=
  F (OnePoint.some z.1.val,z.2)

def bend (h : V → ℝ) (F : OnePoint V × OnePoint V → X)
    (z : (I × I × Block h) × V) :=
  let a := z.1.1.val
  let b := z.1.2.1.val
  let v := z.1.2.2.val
  let u := z.2 - a • v
  let w := v + a • u
  F (OnePoint.some w,blast u ((1-b)*depth h w + b) a)

omit [FiniteDimensional ℝ V] in
lemma radius_pos (r : Reg h) {w : V} (e : h w < 0) (b : I) :
    0 < (1-b.val)*depth h w + b.val := by
  rcases b.prop.1.eq_or_lt with j|j
  · simpa [← j] using r.deep e
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr b.prop.2) (r.deep e).le) j

omit [FiniteDimensional ℝ V] in
lemma bend_c (r : Reg h) (q : Vanish h x F) :
    Continuous (bend h F) := by
  let Z := (I × I × Block h) × V
  let a (z : Z) := z.1.1.val
  let b (z : Z) := z.1.2.1.val
  let u (z : Z) := z.2 - a z • z.1.2.2.val
  let w (z : Z) := z.1.2.2.val + a z • u z
  have ca : Continuous a := by unfold a; fun_prop
  have cb : Continuous b := by unfold b; fun_prop
  have cu : Continuous u := by unfold u; fun_prop
  have cw : Continuous w := by unfold w; fun_prop
  rw [continuous_iff_continuousAt]
  intro z
  have cw' := OnePoint.continuous_coe.comp cw
  rcases lt_or_ge (h (w z)) 0 with e|e
  · exact q.cont.continuousAt.comp (cw'.continuousAt.prodMk_nhds
      (blast_ca cu.continuousAt
        (((continuous_const.sub cb).mul (depth_c.comp cw) |>.add cb).continuousAt)
        ca.continuousAt (radius_pos r e z.1.2.1)))
  · exact ignore_ca (b := fun y ↦ blast (u y) ((1-b y)*depth h (w y) + b y) (a y))
      q.cont cw'.continuousAt (x := x) (fun v ↦ q.empty _ v e)

omit [FiniteDimensional ℝ V] in
lemma bend_large (r : Reg h) (q : Vanish h x F) (s : Set X) (d : s ∈ 𝓝 x) :
    ∃ M : ℝ, ∀ z y, M < ‖y‖ → bend h F (z,y) ∈ s := by
  obtain ⟨N,n,b⟩ := inf_bound (V := V) (uniform_ca (q.cont.comp continuous_swap) q.right d)
  obtain ⟨L,l⟩ := r.compact.exists_bound_of_continuousOn (f := id) continuous_id.continuousOn
  obtain ⟨K,k⟩ := r.compact.exists_bound_of_continuousOn depth_c.continuousOn
      (f := depth h)
  refine ⟨(K+1)*N+L,?_⟩
  rintro ⟨a,t,v⟩ y hy
  let u := y - a.val • v.val
  let w := v.val + a.val • u
  let D := (1-t.val)*depth h w + t.val
  change F (OnePoint.some w,blast u D a.val) ∈ s
  rcases lt_or_ge (h w) 0 with hw|hw
  · rcases op_cases (blast u D a.val) with e|⟨z,e⟩
    · rw [e,q.right]
      exact mem_of_mem_nhds d
    rw [← e]
    apply b
    obtain ⟨p,g⟩ := blast_eq e.symm
    have hb : D - a.val * ‖u‖ ≤ K+1 := by
      have hk := (le_abs_self _).trans (Real.norm_eq_abs _ ▸ k w hw.le :
        |depth h w| ≤ K)
      unfold D
      nlinarith [r.deep hw,t.prop.1,t.prop.2,mul_nonneg a.prop.1 (norm_nonneg u)]
    have av : ‖a.val • v.val‖ ≤ L := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg a.prop.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) a.prop.2).trans (l _ v.prop)
    have hy' : ‖y‖ ≤ ‖u‖ + L :=
      (norm_le_norm_sub_add y _).trans (by exact add_le_add le_rfl av)
    apply lt_of_mul_lt_mul_left _ p.le
    rw [← g]
    exact (mul_le_mul_of_nonneg_right hb n.le).trans_lt (by linarith)
  · rw [q.empty _ _ hw]
    exact mem_of_mem_nhds d

def roll (h : V → ℝ) (x : X) (F : OnePoint V × OnePoint V → X)
    (a b : I) (z : Plate h) :=
  fill x (bend h F) ((a,b,z.1),z.2)

lemma roll_c (r : Reg h) (q : Vanish h x F) {a b : I → I} (ca : Continuous a)
    (cb : Continuous b) :
    Continuous (fun z : I × Plate h ↦ roll h x F (a z.1) (b z.1) z.2) :=
  (fill_c (bend_c r q) (bend_large r q)).comp
    (show Continuous (fun z : I × Plate h ↦ ((a z.1,b z.1,z.2.1),z.2.2)) by fun_prop)

omit [FiniteDimensional ℝ V] in
lemma roll_edge (q : Vanish h x F) {a b : I} (e : a = 0 ∨ b = 0)
    (z : Plate h) (hz : onEdge z) : roll h x F a b z = x := by
  rcases z with ⟨v,y⟩
  rcases op_cases y with rfl|⟨w,rfl⟩
  · rfl
  have hv : h v.val = 0 := hz.resolve_right (OnePoint.coe_ne_infty w)
  let u := w - a.val • v.val
  let k := v.val + a.val • u
  change F (OnePoint.some k,blast u ((1-b.val)*depth h k + b.val) a.val) = _
  rcases e with rfl|rfl
  · apply q.empty
    simpa [k] using hv.ge
  rw [blast_out,q.right]
  simp
  apply (depth_le k v.val hv.ge).trans
  rw [dist_eq_norm,show k - v.val = a.val • u from add_sub_cancel_left ..,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg a.prop.1]

omit [FiniteDimensional ℝ V] in
lemma roll_end (q : Vanish h x F) : roll h x F 0 1 = lower (h := h) F := by
  funext ⟨v,y⟩
  rcases op_cases y with rfl|⟨w,rfl⟩
  · exact (q.right _).symm
  · change bend h F ((0,1,v),w) = _
    simp [bend,lower,blast]

def focus (h : V → ℝ) (F : OnePoint V × OnePoint V → X)
    (p : Block h → Block h) (z : Block h × Block h) :=
  F (OnePoint.some z.2.val,blast ((p z.2).val - z.1.val) (depth h (p z.2).val) 1)

omit [FiniteDimensional ℝ V] in
lemma roll_start (q : Vanish h x F) : roll h x F 1 0 = extB x (focus h F id) := by
  funext ⟨v,y⟩
  rcases op_cases y with rfl|⟨w,rfl⟩
  · rfl
  change bend h F ((1,0,v),w) = (if e : h w ≤ 0 then focus h F id (v,⟨w,e⟩) else x)
  simp [bend,show v.val + (w - v.val) = w by abel]
  split_ifs with e
  · simp [focus]
  · exact q.empty _ _ (le_of_not_ge e)

lemma shear_ht (r : Reg h) (q : Vanish h x F) :
    Rht onEdge x (extB x (focus h F id)) (lower F) := by
  rw [← roll_start q,← roll_end q]
  exact Rht.trans (g := roll h x F 0 0)
    (Rht.symm ⟨_,roll_c r q continuous_id continuous_const,fun _ ↦ rfl,fun _ ↦ rfl,
      fun _ ↦ roll_edge q (Or.inr rfl)⟩)
    ⟨_,roll_c r q continuous_const continuous_id,fun _ ↦ rfl,fun _ ↦ rfl,
      fun _ ↦ roll_edge q (Or.inl rfl)⟩

def Slides (h : V → ℝ) (p : Block h → Block h) : Prop :=
  (∀ x, h (p x) < 0) ∧ ∃ H : I × Block h → Block h, Continuous H ∧
    (∀ x, H (0,x) = x) ∧ (∀ x, H (1,x) = p x) ∧
    ∀ z, h (H z) ≤ h z.2

omit [FiniteDimensional ℝ V] [NormedSpace ℝ V] in
lemma Slides.ht {p : Block h → Block h} (a : Slides h p) : Ht id p := by
  obtain ⟨H,c,l,r,_⟩ := a.2
  exact ⟨H,c,l,r⟩

lemma plates_ht (r : Reg h) {f g : Block h × Block h → X}
    (d : Rht (fun z ↦ h z.1.val = 0 ∨ h z.2.val = 0) x f g) :
    Rht onEdge x (extB x f) (extB x g) := by
  obtain ⟨H,c,l,u,e⟩ := d
  let G (z : (I × Block h) × Block h) := H (z.1.1,z.1.2,z.2)
  have m (t : I) (k : Block h × Block h → X) (j : ∀ z, H (t,z) = k z)
      (v : Block h) (y : OnePoint V) : extB x G ((t,v),y) = extB x k (v,y) := by
    rcases op_cases y with rfl|⟨w,rfl⟩
    · rfl
    · change (if i : h w ≤ 0 then G ((t,v),⟨w,i⟩) else x) = _
      simp [G,j,extB,fill]
  have a : Continuous G := by unfold G; fun_prop
  have b := extB_c r a (x := x) (fun z v j ↦ e z.1 (z.2,v) (Or.inr j))
  refine ⟨fun z ↦ extB x G ((z.1,z.2.1),z.2.2),by fun_prop,
    fun z ↦ m 0 f l _ _,fun z ↦ m 1 g u _ _,?_⟩
  rintro t ⟨v,y⟩ (h'|h')
  · exact extB_zero (t,v) (F := G) (fun w ↦ e t (v,w) (Or.inl h')) y
  · change y = _ at h'
    subst y
    rfl

lemma slide_ht (r : Reg h) (q : Vanish h x F) {p : Block h → Block h} (a : Slides h p) :
    Rht onEdge x (extB x (focus h F p)) (lower F) := by
  refine Rht.trans (Rht.symm (plates_ht r ?_)) (shear_ht r q)
  obtain ⟨H,c,l,u,m⟩ := a.2
  let k (z : I × Block h × Block h) := (H (z.1,z.2.2)).val
  have ck : Continuous k := by unfold k; fun_prop
  refine ⟨fun z ↦ focus h F (fun w ↦ H (z.1,w)) z.2,?_,
    by simp [focus,l],by simp [focus,u],?_⟩
  · let y (z : I × Block h × Block h) := OnePoint.some z.2.2.val
    have cy : Continuous y := OnePoint.continuous_coe.comp continuous_snd.snd.subtype_val
    rw [continuous_iff_continuousAt]
    intro z
    rcases lt_or_ge (h z.2.2.val) 0 with j|j
    · exact q.cont.continuousAt.comp (cy.continuousAt.prodMk_nhds
        (blast_ca (ck.sub continuous_snd.fst.subtype_val).continuousAt
          (depth_c.comp ck).continuousAt continuousAt_const (r.deep ((m _).trans_lt j))))
    · exact ignore_ca (b := fun w ↦ blast (k w - w.2.1.val) (depth h (k w)) 1)
        q.cont cy.continuousAt (x := x) (fun v ↦ q.empty _ v j)
  · rintro t ⟨v,w⟩ (e|e)
    · change h v.val = 0 at e
      dsimp only [focus]
      rw [blast_out,q.right]
      simpa [dist_eq_norm] using depth_le (H (t,w)).val v.val e.ge
    · exact q.empty _ _ e.ge
lemma Reg.slides (r : Reg h) : ∃ p, Slides h p := by
  obtain ⟨g,u,δ,l,_,i,m⟩ := r.trim
  let y := fun z : I × Block h ↦ (z.2.val,-(z.1.val * δ))
  have cy : Continuous y := by unfold y; fun_prop
  have e (z : I × Block h) := m _ (i z.2.prop) (y z).2 (by
    simp only [y,abs_neg,abs_of_nonneg (mul_nonneg z.1.prop.1 l.le)]
    exact mul_le_of_le_one_left l.le z.1.prop.2)
  let H : I × Block h → Block h := fun z ↦
    ⟨g (y z),((e z).2.1.le.trans (min_le_left ..)).trans z.2.prop⟩
  refine ⟨fun x ↦ H (1,x), ?_,H,Continuous.subtype_mk (continuous_iff_continuousAt.mpr
    fun x ↦ (e x).1.comp (f := y) cy.continuousAt) _,fun x ↦ Subtype.ext ((e (0,x)).2.2
      (by simpa [y] using x.prop)),fun _ ↦ rfl,
      fun z ↦ (e z).2.1.le.trans (min_le_left ..)⟩
  intro x
  exact ((e (1,x)).2.1.le.trans (min_le_right ..)).trans_lt (by simpa [y])

end Twist
end


noncomputable section
namespace Twist

open Manifold OMA.S_mo_436667
open scoped ContDiff Topology unitInterval

variable {X A B : Type} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]
  {x : X}

lemma Stable.param [T2Space X] [LocallyCompactSpace B] {s : A → A} (h : Stable s)
    {u : A × B → LP x} (c : Continuous u) {p : B → Prop}
    (e : ∀ a b, p b → u (a,b) = Path.refl x) :
    ∃ H : I × A × B → LP x, Continuous H ∧ (∀ a b, H (0,a,b) = u (s a,b)) ∧
      (∀ a b, H (1,a,b) = u (a,b)) ∧ ∀ t a b, p b → H (t,a,b) = Path.refl x := by
  let F (a : A) : LP (rc p x) :=
    ⟨⟨fun t ↦ ⟨⟨fun b ↦ u (a,b) t,by fun_prop⟩,
      fun b hb ↦ by dsimp; rw [e a b hb]; rfl⟩,by
        apply rel_cont
        change Continuous fun z : I × B ↦ u (a,z.2) z.1
        fun_prop⟩,by apply rel_ext; intro b; exact (u (a,b)).source,
          by apply rel_ext; intro b; exact (u (a,b)).target⟩
  have d : Continuous F := by
    apply Path.continuous_uncurry_iff.mp
    apply rel_cont
    change Continuous fun z : (A × I) × B ↦ u (z.1.1,z.2) z.1.2
    fun_prop
  obtain ⟨G,cg,l,r⟩ := h F d
  let D (z : I × A × B) : LP x :=
    ⟨⟨fun t ↦ (G (z.1,z.2.1) t).val z.2.2,rel_eval (G (z.1,z.2.1)).continuous
      continuous_const⟩,by simp; rfl,by simp; rfl⟩
  refine ⟨D,?_,?_,?_,?_⟩
  · apply Path.continuous_uncurry_iff.mp
    exact rel_eval ((cg.comp (continuous_fst.fst.prodMk continuous_fst.snd.fst)).eval
      continuous_snd) continuous_fst.snd.snd
  · intro a b
    ext t
    change (G (0,a) t).val b = _
    rw [l]; rfl
  · intro a b
    ext t
    change (G (1,a) t).val b = _
    rw [r]; rfl
  · intro t a b hb
    ext v
    exact (G (t,a) v).prop b hb

lemma Stable.prod [LocallyCompactSpace B] {s : A → A} (h : Stable s) :
    Stable (Prod.map s (id : B → B)) := by
  intro X _ _ x u c
  obtain ⟨H,d,l,r,-⟩ := h.param c (p := fun _ ↦ False) (by simp)
  exact ⟨H,d,fun z ↦ l z.1 z.2,fun z ↦ r z.1 z.2⟩

lemma Stable.snd [LocallyCompactSpace B] {s : A → A} (h : Stable s) :
    Stable (Prod.map (id : B → B) s) := by
  intro X _ _ x u c
  exact (h.prod (u ∘ Prod.swap) (c.comp continuous_swap)).pre continuous_swap

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {h : V → ℝ} {p s : Block h → Block h}

lemma top_ht [T2Space X] {F : OnePoint V × OnePoint V → LP x} (r : Reg h)
    (q : Vanish h (Path.refl x) F) (a : Slides h p) (b : Stable s) :
    Rht onEdge (Path.refl x) (extB (Path.refl x) (focus h F (p ∘ s))) (lower F) := by
  have : CompactSpace (Block h) := isCompact_iff_compactSpace.mp r.compact
  refine Rht.trans (plates_ht r ?_) (slide_ht r q a)
  let U (z : Block h × Block h × Block h) :=
    focus h F (fun _ ↦ p z.1) z.2
  have cp := a.ht.right
  have c : Continuous U := by
    rw [continuous_iff_continuousAt]
    intro z
    exact q.cont.continuousAt.comp
      ((OnePoint.continuous_coe.comp continuous_snd.snd.subtype_val).continuousAt.prodMk_nhds
      (blast_ca (((cp.comp continuous_fst).subtype_val).sub
        continuous_snd.fst.subtype_val).continuousAt
        (depth_c.comp (cp.comp continuous_fst).subtype_val).continuousAt continuousAt_const
        (r.deep (a.1 _))))
  let E (z : Block h × Block h) := h z.1.val = 0 ∨ h z.2.val = 0
  have e : ∀ v z, E z → U (v,z) = Path.refl x := by
    rintro v ⟨w,y⟩ (j|j)
    · dsimp only [U,focus]
      rw [blast_out,q.right]
      simpa [dist_eq_norm] using depth_le (p v).val w.val j.ge
    · exact q.empty _ _ j.ge
  obtain ⟨H,d,l,k,m⟩ := b.param c e
  exact ⟨fun z ↦ H (z.1,z.2.2,z.2),by fun_prop,fun z ↦ l z.2 z,
    fun z ↦ k z.2 z,fun t z ↦ m t z.2 z⟩

def pin (z : Plate h) : Plate h := (z.1,OnePoint.infty)

structure Double (h : V → ℝ) (π : Plate h → A) (fold : A → Block h) : Prop where
  cont : Continuous π
  onto : Function.Surjective π
  fc : Continuous fold
  left : ∀ z, fold (π z) = z.1
  edge : ∀ z, onEdge z ↔ π z = π (pin z)
  sep : ∀ z w, π z = π w → onEdge z ∨ z = w
  hep : Hep (fun v ↦ π (v,OnePoint.infty))

variable {π : Plate h → A} {fold : A → Block h}

def bottom (π : Plate h → A) (v : Block h) := π (v,OnePoint.infty)

omit [FiniteDimensional ℝ V] [NormedSpace ℝ V] in
lemma Double.bc (d : Double h π fold) : Continuous (bottom π) :=
  d.cont.comp (continuous_id.prodMk continuous_const)

omit [FiniteDimensional ℝ V] [NormedSpace ℝ V] in
lemma Double.fb (d : Double h π fold) (v) : fold (bottom π v) = v := d.left _

omit [FiniteDimensional ℝ V] in
lemma Double.lift_ht [T2Space A] (r : Reg h) (d : Double h π fold)
    {f g : A → X} (k : Rht onEdge x (f ∘ π) (g ∘ π)) : Ht f g := by
  have : CompactSpace (Block h) := isCompact_iff_compactSpace.mp r.compact
  obtain ⟨H,c,l,u,e⟩ := k
  let q := Prod.map (id : I → I) π
  have cq : Continuous q := continuous_id.prodMap d.cont
  have sq : Function.Surjective q := Function.Surjective.prodMap Function.surjective_id d.onto
  have z : ∀ a b, q a = q b → H a = H b := by
    rintro ⟨t,v⟩ ⟨s,w⟩ he
    obtain ⟨rfl,hw⟩ := Prod.mk.inj he
    rcases d.sep v w hw with j|rfl
    · rcases d.sep w v hw.symm with i|rfl
      · exact (e t v j).trans (e t w i).symm
      · rfl
    · rfl
  obtain ⟨G,b,m⟩ := descend q cq sq H c z
  refine ⟨G,b,?_,?_⟩
  · intro a
    obtain ⟨v,rfl⟩ := d.onto a
    exact (m (0,v)).trans (l v)
  · intro a
    obtain ⟨v,rfl⟩ := d.onto a
    exact (m (1,v)).trans (u v)
structure Over (π : Plate h → A) (fold : A → Block h)
    (φ w : Block h → Block h) (f : A → A) : Prop where
  cont : Continuous f
  retract : Ht (fold ∘ f) (φ ∘ fold)
  bot : ∀ v, f (bottom π v) = bottom π (φ v)
  out : ∀ v y, 0 < h y → ∃ t, f (π (v,OnePoint.some y)) = bottom π t
  top : ∀ v (y : Block h),
    let b := blast ((w y).val - v.val) (depth h (w y).val) 1
    f (π (v,OnePoint.some y.val)) = π (y,b) ∨
      (b = OnePoint.infty ∧ ∃ t, f (π (v,OnePoint.some y.val)) = bottom π t)

variable {φ : Block h → Block h} {f : A → A}

lemma Double.top [T2Space X] [T2Space A] (r : Reg h) (d : Double h π fold)
    (k : Over π fold φ (p ∘ s) f) (a : Slides h p) (b : Stable s)
    {u : A → LP x} (cu : Continuous u) (e : ∀ v, u (bottom π v) = Path.refl x) :
    Ht (u ∘ f) u := by
  obtain ⟨F,q,m⟩ := vanish_ex r (cu.comp d.cont) (x := Path.refl x) (by
    intro v y i
    rw [Function.comp_apply,(d.edge _).mp (Or.inl i)]
    exact e v) e
  refine d.lift_ht (x := Path.refl x) r ?_
  have l : (u ∘ f) ∘ π = extB (Path.refl x) (focus h F (p ∘ s)) := by
    funext ⟨v,y⟩
    rcases op_cases y with rfl|⟨w,rfl⟩
    · exact (congrArg u (k.bot v)).trans (e _)
    by_cases hw : h w ≤ 0
    · let z : Block h := ⟨w,hw⟩
      change u (f (π (v,OnePoint.some z.val))) =
        extB (Path.refl x) (focus h F (p ∘ s)) (v,OnePoint.some z.val)
      rw [extB_val,focus,m]
      rcases k.top v z with i|⟨i,t,j⟩
      · rw [i]; rfl
      · rw [j,e,i]
        exact (e z).symm
    · obtain ⟨t,i⟩ := k.out v w (lt_of_not_ge hw)
      exact ((congrArg u i).trans (e t)).trans (by simp [extB,fill,hw])
  rw [l,show u ∘ π = lower (h := h) F from funext fun z ↦ (m z.1 z.2).symm]
  exact top_ht r q a b

lemma Double.stable [T2Space A] [CompactSpace A] (r : Reg h) (d : Double h π fold)
    (k : Over π fold φ (p ∘ s) f) (a : Slides h p) (b : Stable s) (c : Stable φ) :
    Stable f := by
  have : CompactSpace (Block h) := isCompact_iff_compactSpace.mp r.compact
  intro X _ _ x u cu
  let v := u ∘ bottom π
  have cv := cu.comp d.bc
  obtain ⟨g,cg,e,hg⟩ := split_loop d.hep d.bc cu (cv.comp d.fc) (by
    intro z
    change u (bottom π z) = u (bottom π (fold (bottom π z)))
    rw [d.fb])
  exact merge_loop cu (cu.comp k.cont)
    ((k.retract.post cv).trans ((c v cv).pre d.fc))
    ((hg.pre k.cont).trans ((d.top r k a b cg e).trans hg.symm))

def Obstruction (A : Type) [TopologicalSpace A] : Prop :=
  ∃ f : A → A, Continuous f ∧ Stable f ∧ ∀ g : A → A, Continuous g → ¬Ht (g ∘ f) id

lemma Obstruction.prod [LocallyCompactSpace B] [Nonempty B] (o : Obstruction A) :
    Obstruction (A × B) := by
  obtain ⟨f,c,d,k⟩ := o
  obtain ⟨b⟩ := ‹Nonempty B›
  refine ⟨_,c.prodMap continuous_id,d.prod,?_⟩
  intro g cg hg
  have i : Continuous (fun a : A ↦ (a,b)) := continuous_id.prodMk continuous_const
  exact k _ (continuous_fst.comp (cg.comp i)) ((hg.pre i).post continuous_fst)

end Twist
end


noncomputable section
namespace Twist

open Manifold OMA.S_mo_436667
open scoped ContDiff Topology unitInterval

open Set Filter

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {h : V → ℝ}

abbrev Level (h : V → ℝ) := {x // h x = 0}

lemma Reg.level_ret (r : Reg h) :
    ∃ P : V → V, ∃ δ > (0 : ℝ), (∀ x : Level h, P x = x.val) ∧
    ∀ x : Level h, ∀ y, dist y x.val ≤ δ → ContinuousAt P y ∧ h (P y) = 0 := by
  obtain ⟨v,g,-,e⟩ := r.inverse
  let P (x : V) := (g (x,0)).1
  let s := {x | ContinuousAt P x ∧ h (P x) = 0}
  have b : {x | h x = 0} ⊆ interior s := by
    intro x hx
    rw [mem_interior_iff_mem_nhds]
    have c : Continuous (fun x : V ↦ (x,(0 : ℝ))) := by fun_prop
    filter_upwards [c.continuousAt (x := x) |>.eventually (e x hx).2] with y hy
    exact ⟨(hy.2.continuousAt.comp (f := fun x : V ↦ (x,(0 : ℝ))) c.continuousAt).fst,congrArg Prod.snd hy.1⟩
  obtain ⟨δ,p,d⟩ := margin r.zero_compact isOpen_interior b
  refine ⟨P,δ,p,fun x ↦ ?_,fun x y hy ↦ interior_subset (s := s) (d x.val x.prop y hy)⟩
  have k := (e x.val x.prop).1.self_of_nhds
  simpa [sleeve,P,x.prop] using congrArg Prod.fst k

lemma Reg.level_hep (r : Reg h) {A : Type} [TopologicalSpace A] [CompactSpace A]
    {i : A → Level h} (ci : Continuous i) {j : Level h → A}
    (cj : Continuous j) (l : Function.LeftInverse j i) : Hep i := by
  obtain ⟨P,δ,p,k,d⟩ := r.level_ret
  have : CompactSpace (Level h) := isCompact_iff_compactSpace.mp r.zero_compact
  let f (x : Level h) := (i (j x)).val - x.val
  have cf : Continuous f := (ci.comp cj).subtype_val.sub continuous_subtype_val
  let u (x : Level h) := ‖f x‖ / δ
  let t (z : I × Level h) := cut (z.1.val * δ / ‖f z.2‖)
  let H (z : I × Level h) := z.2.val + (t z).val • f z.2
  have near (z : I × Level h) : dist (H z) z.2.val ≤ δ := by
    simp only [H,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (t z).prop.1]
    by_cases a : f z.2 = 0
    · simp [a,p.le]
    have b := norm_pos_iff.mpr a
    apply (le_div_iff₀ b).mp
    change max 0 (min 1 _) ≤ _
    exact max_le (by positivity) ((min_le_right _ _).trans
      (div_le_div_of_nonneg_right (mul_le_of_le_one_left p.le z.1.prop.2) b.le))
  have ch : Continuous H := by
    apply continuous_iff_continuousAt.mpr
    intro z
    apply (continuous_snd.subtype_val.continuousAt).add
    by_cases a : f z.2 = 0
    · exact ignore_ca (F := fun y : V × I ↦ y.2.val • y.1) (b := t) (x := 0) (a := fun y : I × Level h ↦ f y.2) (by fun_prop)
        (cf.comp continuous_snd).continuousAt (by simp [a])
    · have ct : ContinuousAt t z := cut_c.continuousAt.comp
        ((continuous_fst.subtype_val.continuousAt.mul (continuousAt_const (y := δ))).div
        (cf.comp continuous_snd).continuousAt.norm (norm_ne_zero_iff.mpr a))
      exact (continuous_subtype_val.continuousAt.comp ct).smul (cf.comp continuous_snd).continuousAt
  let G (z : I × Level h) : Level h := ⟨P (H z),(d _ _ (near z)).2⟩
  refine @Ndr.hep _ _ _ _ _ _ _ _ (p := fun x ↦ i (j x) = x) ?_ ci l.injective
    (fun x ↦ ⟨fun e ↦ ⟨j x,e.symm⟩,by rintro ⟨y,rfl⟩; rw [l y]⟩)
  refine ⟨u,G,by unfold u; fun_prop,?_,fun x ↦ div_nonneg (norm_nonneg _) p.le,?_,?_,?_⟩
  · exact Continuous.subtype_mk (continuous_iff_continuousAt.mpr
      fun z ↦ (d _ _ (near z)).1.comp ch.continuousAt) _
  · intro x
    apply Subtype.ext
    change P (H (0,x)) = _
    simpa [H,t,cut_lo le_rfl] using k x
  · intro x e
    have a : f x = 0 := by simp [f,e]
    exact ⟨by simp [u,a],fun s ↦ Subtype.ext (by
      change P (H (s,x)) = _
      simpa [H,a] using k x)⟩
  · intro s x a
    have b : H (s,x) = (i (j x)).val := by
      by_cases q : f x = 0
      · simp [H,q,sub_eq_zero.mp (show (i (j x)).val - x.val = 0 from q)]
      have w : t (s,x) = 1 := cut_hi ((one_le_div (norm_pos_iff.mpr q)).mpr
        ((div_lt_iff₀ p).mp a).le)
      simp [H,w,f]
    have y : G (s,x) = i (j x) := Subtype.ext (by
      change P (H (s,x)) = _
      rw [b,k])
    rw [y,l _]

def vec (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (y : OnePoint V) : V × ℝ :=
  (euc (V × ℝ)).symm
    (onePointEquivSphereOfFinrankEq (ι := Fin (Module.finrank ℝ (V × ℝ)))
      (by simp [Module.finrank_prod]) y).val

lemma vec_props : Continuous (vec V) ∧ Function.Injective (vec V) ∧
    (∀ y, quad (vec V y) = 1) ∧ ∀ v : V × ℝ, quad v = 1 → ∃ y, vec V y = v := by
  let e := onePointEquivSphereOfFinrankEq (V := V)
    (ι := Fin (Module.finrank ℝ (V × ℝ))) (by simp [Module.finrank_prod])
  refine ⟨(euc _).symm.continuous.comp e.continuous.subtype_val,
    (euc _).symm.injective.comp (Subtype.val_injective.comp e.injective),?_,?_⟩
  · intro y
    have a : ‖(e y).val‖ = 1 := by simp
    change quad ((euc _).symm (e y).val) = _
    simp [quad,a]
  · intro v hv
    have a : ‖euc _ v‖ = 1 := by unfold quad at hv; nlinarith [norm_nonneg (euc _ v)]
    obtain ⟨y,hy⟩ := e.surjective ⟨euc _ v,by simp [a]⟩
    exact ⟨y,by change (euc _).symm (e y).val = _; rw [hy]; simp⟩

lemma double_ex (r : Reg h) :
    ∃ π fold, Double h (π : Plate h → Level (widen h (V × ℝ))) fold := by
  obtain ⟨c,i,n,o⟩ := vec_props (V := V)
  have : CompactSpace (Block h) := isCompact_iff_compactSpace.mp r.compact
  let R (x : Block h) := Real.sqrt (-h x)
  have e (x : Block h) : R x ^ 2 = -h x := Real.sq_sqrt (neg_nonneg.mpr x.prop)
  have z (x : Block h) : R x = 0 ↔ h x = 0 := by
    constructor
    · intro a
      have l := e x
      rw [a] at l
      linarith
    · intro a
      simp [R,a]
  let π : Plate h → Level (widen h (V × ℝ)) := fun w ↦
    ⟨(w.1.val,R w.1 • vec V w.2),by simp [widen,quad_mul,n,e]⟩
  let fold : Level (widen h (V × ℝ)) → Block h := fun v ↦
    ⟨v.val.1,by
      have a : h v.val.1 + quad v.val.2 = 0 := v.prop
      linarith [quad_nn v.val.2]⟩
  have cp : Continuous π := by
    have cr := r.smooth.continuous
    unfold π R
    fun_prop
  have cf : Continuous fold := by unfold fold; fun_prop
  have edge (w : Plate h) : onEdge w → π w = π (pin w) := by
    rintro (a|a)
    · exact Subtype.ext (by simp [π,pin,(z _).mpr a])
    · exact congrArg π (Prod.ext rfl a)
  have sep (v w : Plate h) (a : π v = π w) : onEdge v ∨ v = w := by
    obtain ⟨x,y⟩ := v
    obtain ⟨x',y'⟩ := w
    have b : x = x' := congrArg fold a
    subst x'
    have l : R x • vec V y = R x • vec V y' := congrArg (fun u ↦ u.val.2) a
    by_cases g : R x = 0
    · exact .inl (.inl ((z x).mp g))
    · exact .inr (Prod.ext rfl (i (by simpa [inv_smul_smul₀ g] using congrArg (fun a ↦ (R x)⁻¹ • a) l)))
  refine ⟨π,fold,cp,?_,cf,fun _ ↦ rfl,fun v ↦ ⟨edge v,fun a ↦ (sep _ _ a).elim id
    (fun e ↦ .inr (congrArg Prod.snd e))⟩,sep,?_⟩
  · intro v
    let x := fold v
    have l : quad v.val.2 = R x ^ 2 := by
      rw [e]
      exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact v.prop)
    by_cases g : R x = 0
    · have a : v.val.2 = 0 := quad_eq.mp (by rw [l,g]; simp)
      exact ⟨(x,OnePoint.infty),Subtype.ext (Prod.ext rfl (by dsimp only [π]; rw [g,a,zero_smul]))⟩
    · obtain ⟨y,hy⟩ := o ((R x)⁻¹ • v.val.2) (by rw [quad_mul,l,inv_pow,inv_mul_cancel₀
        (pow_ne_zero 2 g)])
      exact ⟨(x,y),Subtype.ext (Prod.ext rfl (by dsimp only [π]; rw [hy,smul_inv_smul₀ g]))⟩
  · exact (r.widen _).level_hep (cp.comp (continuous_id.prodMk continuous_const)) cf
      (fun _ ↦ rfl)

lemma Same.connected {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [ConnectedSpace A] (e : Same A B) : ConnectedSpace B := by
  obtain ⟨f,c,g,-,-,H,d,l,k⟩ := e
  have b : IsConnected (range f) := isConnected_range c
  rw [connectedSpace_iff_univ]
  refine ⟨b.nonempty.mono (subset_univ _),?_⟩
  intro u v cu cv s hu hv
  obtain ⟨x,-,hx⟩ := hu
  obtain ⟨y,-,hy⟩ := hv
  have t (a : B) : IsConnected (range fun w : I ↦ H (w,a)) :=
    isConnected_range (d.comp (continuous_id.prodMk continuous_const))
  let D (a : B) := range f ∪ range fun w : I ↦ H (w,a)
  have m (a : B) : IsPreconnected (D a) :=
    IsPreconnected.union (f (g a)) ⟨g a,rfl⟩ ⟨0,l a⟩ b.2 (t a).2
  have n (a : B) : a ∈ D a := .inr ⟨1,k a⟩
  obtain ⟨z,-,hz⟩ := (IsPreconnected.union (f (g x))
    (.inl ⟨g x,rfl⟩) (.inl ⟨g x,rfl⟩) (m x) (m y)) u v cu cv
    ((subset_univ _).trans s) ⟨x,.inl (n x),hx⟩ ⟨y,.inr (n y),hy⟩
  exact ⟨z,trivial,hz⟩

omit [FiniteDimensional ℝ V] in
lemma one_conn [NoncompactSpace V] : ConnectedSpace (OnePoint V) := by
  rw [connectedSpace_iff_univ,← (OnePoint.denseRange_coe (X := V)).closure_range]
  exact (isConnected_range OnePoint.continuous_coe).closure

end Twist
end


noncomputable section
namespace Twist

open Manifold OMA.S_mo_436667
open scoped ContDiff Topology unitInterval

open Set Filter

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {h : V → ℝ} {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
  [CompactSpace A] [T2Space A] [CompactSpace B]

lemma Reg.modify (r : Reg h) {p : A → Block h} (cp : Continuous p)
    {i : B → A} (ci : Continuous i) (ii : Function.Injective i)
    {q : B → Block h} (k : Ht (p ∘ i) q)
    {s : Set A} (cs : IsClosed s) (d : ∀ b, i b ∉ s) :
    ∃ f : A → Block h, Ht p f ∧ (∀ b, f (i b) = q b) ∧ Set.EqOn f p s := by
  obtain ⟨g,u,δ,l,o,j,m⟩ := r.trim
  obtain ⟨H,c,e,a⟩ := k
  let : TietzeExtension V := TietzeExtension.of_homeo
    (Module.finBasis ℝ V).equivFun.toContinuousLinearEquiv.toHomeomorph
  let inc := Prod.map (id : I → I) i
  have he : Topology.IsClosedEmbedding inc :=
    (continuous_id.prodMap ci).isClosedEmbedding (Function.injective_id.prodMap ii)
  obtain ⟨F,hF⟩ := ContinuousMap.exists_extension he
    (⟨fun z ↦ (H z).val,c.subtype_val⟩ : C(I × B,V))
  have heq (t b) : F (t,i b) = (H (t,b)).val := DFunLike.congr_fun hF (t,b)
  let G := fun z : I × A ↦ F z - F (0,z.2) + (p z.2).val
  have cg : Continuous G := by unfold G; fun_prop
  have eg (t b) : G (t,i b) = (H (t,b)).val := by
    simp [G,heq,e]
  have zg (x) : G (0,x) = (p x).val := by simp [G]
  let v := Prod.snd '' (G ⁻¹' uᶜ)
  have cv : IsClosed v := ((o.isClosed_compl.preimage cg).isCompact.image continuous_snd).isClosed
  obtain ⟨w,w0,w1,_⟩ := exists_continuous_zero_one_of_isClosed (cs.union cv)
    (isCompact_range ci).isClosed (by
      rw [Set.disjoint_left]
      rintro _ (hb|⟨⟨t,x⟩,hx,hb⟩) ⟨b,rfl⟩
      · exact d _ hb
      · change x = i b at hb
        subst x
        exact hx (show G (t,i b) ∈ u by rw [eg]; exact j (H _).prop))
  let L := fun z : I × A ↦ G (min z.1 (cut (w z.2)),z.2)
  have cl : Continuous L :=
    cg.comp ((continuous_fst.min (cut_c.comp (w.continuous.comp continuous_snd))).prodMk
      continuous_snd)
  have eq0 (x) (hx : x ∈ s ∪ v) (t) : L (t,x) = (p x).val := by
    have : w x = 0 := w0 hx
    simp [L,this,cut_lo le_rfl,zg]
  have hu (z) : L z ∈ u := by
    by_cases h : z.2 ∈ v
    · rw [show L z = _ from eq0 _ (Or.inr h) z.1]
      exact j (p _).prop
    · by_contra b
      exact h ⟨(_,z.2),show G (min z.1 (cut (w z.2)),z.2) ∈ uᶜ from b,rfl⟩
  have ht (z) := m _ (hu z) 0 (by rw [abs_zero]; exact l.le)
  let K := fun z ↦ (⟨g (L z,0),by rw [(ht z).2.1]; exact min_le_right ..⟩ : Block h)
  have ck : Continuous K := by
    apply Continuous.subtype_mk
    exact continuous_iff_continuousAt.mpr fun z ↦
      (ht z).1.comp (f := fun w ↦ (L w,0)) (cl.prodMk continuous_const).continuousAt
  have ek (z x) (hz : L z = (x : Block h).val) : K z = x :=
    Subtype.ext (((ht z).2.2 (by rw [hz]; exact x.prop)).trans hz)
  refine ⟨fun x ↦ K (1,x),⟨K,ck,fun x ↦ ek _ _ (by simp [L,zg]),fun _ ↦ rfl⟩,
    fun b ↦ ek _ _ ?_,fun x hx ↦ ek _ _ (eq0 _ (Or.inl hx) _)⟩
  have h1 : w (i b) = 1 := w1 (mem_range_self b)
  simp [L,h1,cut_hi le_rfl,eg,a]

variable {w φ : Block h → Block h} {π : Plate h → A} {fold : A → Block h}

def coreSet (w : Block h → Block h) :=
  {z : Block h × Block h | dist (w z.2).val z.1.val ≤ depth h (w z.2).val}

omit [FiniteDimensional ℝ V] [NormedSpace ℝ V] in
lemma coreSet_c (cw : Continuous w) : IsClosed (coreSet w) :=
  isClosed_le (((cw.comp continuous_snd).subtype_val).dist continuous_fst.subtype_val)
    (depth_c.comp (cw.comp continuous_snd).subtype_val)

abbrev Patch (w : Block h → Block h) := ↥(coreSet w)

def injectPatch (π : Plate h → A) (w : Block h → Block h) (z : Patch w) :=
  π (z.val.1,OnePoint.some z.val.2.val)

omit [FiniteDimensional ℝ V] in
lemma patch_int (r : Reg h) (hw : ∀ x, h (w x) < 0) (z : Patch w) :
    h z.val.1 < 0 := by
  by_contra! e
  have a : dist (w z.val.2).val z.val.1.val ≤ depth h (w z.val.2) := z.prop
  linarith [depth_two (w z.val.2).val _ e,r.deep (hw z.val.2)]

omit [FiniteDimensional ℝ V] in
lemma patch_ht (r : Reg h) (hw : ∀ x, h (w x) < 0) (cw : Continuous w)
    (cf : Continuous φ) (k : Ht (φ ∘ w) id) :
    Ht (fun z : Patch w ↦ φ z.val.1) (fun z ↦ z.val.2) := by
  let L (z : I × Patch w) :=
    (w z.2.val.2).val + z.1.val • (z.2.val.1.val - (w z.2.val.2).val)
  have cl : Continuous L := by unfold L; fun_prop
  have l (z) : h (L z) ≤ 0 := by
    by_contra! e
    have d := depth_two (w z.2.val.2).val _ e.le
    have a : dist (w z.2.val.2).val z.2.val.1.val ≤ depth h (w z.2.val.2) := z.2.prop
    unfold L at d
    rw [dist_comm,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg z.1.prop.1,← dist_eq_norm,dist_comm] at d
    linarith [mul_le_of_le_one_left (dist_nonneg (x := (w z.2.val.2).val)
      (y := z.2.val.1.val)) z.1.prop.2,r.deep (hw z.2.val.2)]
  have t : Ht (fun z : Patch w ↦ w z.val.2) (fun z ↦ z.val.1) :=
    ⟨fun z ↦ ⟨L z,l z⟩,cl.subtype_mk _,fun _ ↦ Subtype.ext (by simp [L]),
      fun _ ↦ Subtype.ext (by simp [L])⟩
  exact (t.symm.post cf).trans (k.pre continuous_subtype_val.snd)

omit [CompactSpace A] [T2Space A] [FiniteDimensional ℝ V] in
lemma patch_sep (r : Reg h) (d : Double h π fold) (hw : ∀ x, h (w x) < 0)
    (z : Patch w) (a : Plate h) (e : injectPatch π w z = π a) :
    (z.val.1,OnePoint.some z.val.2.val) = a := by
  rcases d.sep _ _ e with (l|l)|l
  · exact ((patch_int r hw z).ne l).elim
  · exact (OnePoint.coe_ne_infty _ l).elim
  · exact l

lemma patch_map (r : Reg h) (d : Double h π fold) (hw : ∀ x, h (w x) < 0)
    (cw : Continuous w) (cf : Continuous φ) (k : Ht (φ ∘ w) id) :
    ∃ F, Ht (φ ∘ fold) F ∧ (∀ z : Patch w, F (injectPatch π w z) = z.val.2) ∧
      ∀ v, F (bottom π v) = φ v := by
  have : CompactSpace (Block h) := isCompact_iff_compactSpace.mp r.compact
  have : CompactSpace (Patch w) := isCompact_iff_compactSpace.mp (coreSet_c cw).isCompact
  have ci : Continuous (injectPatch π w) :=
    d.cont.comp (continuous_subtype_val.fst.prodMk
      (OnePoint.continuous_coe.comp continuous_subtype_val.snd.subtype_val))
  have ii : Function.Injective (injectPatch π w) := by
    intro z a e
    obtain ⟨l,j⟩ := Prod.mk.inj (patch_sep r d hw z
      (a.val.1,OnePoint.some a.val.2.val) e)
    exact Subtype.ext (Prod.ext l (Subtype.ext (OnePoint.coe_injective j)))
  have ht : Ht ((φ ∘ fold) ∘ injectPatch π w) (fun z ↦ z.val.2) := by
    simpa only [Function.comp_def,injectPatch,d.left] using patch_ht r hw cw cf k
  obtain ⟨F,m,n,j⟩ := r.modify (cf.comp d.fc) ci ii ht (isCompact_range d.bc).isClosed
    (by
      rintro z ⟨v,e⟩
      exact OnePoint.coe_ne_infty _ (Prod.mk.inj
        (patch_sep r d hw z (v,OnePoint.infty) e.symm)).2)
  exact ⟨F,m,n,fun v ↦ (j (mem_range_self v)).trans (congrArg φ (d.fb v))⟩

omit [CompactSpace A] [T2Space A] [FiniteDimensional ℝ V] [NormedSpace ℝ V] in
lemma double_desc (d : Double h π fold) {G : Plate h → A}
    {u : Block h → A} (e : ∀ z, onEdge z → G z = u z.1)
    (z a : Plate h) (l : π z = π a) : G z = G a := by
  rcases d.sep _ _ l with i|rfl
  · rcases d.sep _ _ l.symm with j|rfl
    · rw [e z i,e a j,← d.left z,← d.left a,l]
    · rfl
  · rfl

lemma over_ex (r : Reg h) (d : Double h π fold) (hw : ∀ x, h (w x) < 0)
    (cw : Continuous w) (cf : Continuous φ) (k : Ht (φ ∘ w) id) :
    ∃ f, Over π fold φ w f := by
  have : CompactSpace (Block h) := isCompact_iff_compactSpace.mp r.compact
  obtain ⟨F,m,n,j⟩ := patch_map r d hw cw cf k
  let D := Block h × Block h
  let i (z : D) : Plate h := (z.1,OnePoint.some z.2.val)
  have ci : Continuous i := continuous_fst.prodMk
    (OnePoint.continuous_coe.comp continuous_snd.subtype_val)
  let b (z : D) := blast ((w z.2).val - z.1.val) (depth h (w z.2).val) 1
  have cb : Continuous b := continuous_iff_continuousAt.mpr fun z ↦
    blast_ca (((cw.comp continuous_snd).subtype_val.sub continuous_fst.subtype_val).continuousAt)
      (depth_c.comp (cw.comp continuous_snd).subtype_val).continuousAt
      continuousAt_const (r.deep (hw _))
  let a := F ∘ π
  have ca := m.right.comp d.cont
  let U := (OnePoint.some '' {y | h y < 0})ᶜ
  have cu : IsClosed U := (OnePoint.isOpenEmbedding_coe.isOpenMap _
    (isOpen_lt r.smooth.continuous continuous_const)).isClosed_compl
  let S := {z : Plate h | z.2 ∈ U}
  have : CompactSpace S := isCompact_iff_compactSpace.mp (cu.preimage continuous_snd).isCompact
  have cG : Continuous (fun z : D ↦ π (a (i z),b z)) :=
    d.cont.comp ((ca.comp ci).prodMk cb)
  have eu (z : D) (l : h z.2.val = 0) : π (a (i z),b z) = bottom π (a (i z)) := by
    by_cases t : z ∈ coreSet w
    · have e : a (i z) = z.2 := n ⟨z,t⟩
      rw [e]
      exact (d.edge _).mp (Or.inl l)
    · have he : b z = OnePoint.infty := blast_out (by
        rw [one_mul,← dist_eq_norm]; exact le_of_not_ge t)
      rw [he]; rfl
  obtain ⟨G,cg,l,u⟩ := cover_lift ci (continuous_subtype_val (p := fun z ↦ z ∈ S))
    (by
      intro z v e
      obtain ⟨l,b⟩ := Prod.mk.inj e
      exact Prod.ext l (Subtype.ext (OnePoint.coe_injective b)))
    Subtype.val_injective (by
      intro z
      by_cases e : z ∈ S
      · exact Or.inr ⟨⟨z,e⟩,rfl⟩
      · obtain ⟨y,hy,ey⟩ := not_not.mp e
        exact Or.inl ⟨(z.1,⟨y,le_of_lt hy⟩),Prod.ext rfl ey.symm⟩)
    cG (d.bc.comp (ca.comp continuous_subtype_val)) (by
      intro z v e
      change π (a (i z),b z) = bottom π (a v.val)
      rw [← e]
      apply eu
      apply le_antisymm z.2.prop
      exact not_lt.mp fun h ↦ v.prop ⟨_,h,congrArg Prod.snd e⟩)
  have out (z : Plate h) (hz : z ∈ S) : G z = bottom π (a z) := u ⟨z,hz⟩
  have endsG (z : Plate h) (hz : onEdge z) : G z = (bottom π ∘ φ) z.1 := by
    have he : a z = φ z.1 := by
      unfold a Function.comp
      rw [(d.edge z).mp hz]
      exact j _
    by_cases iS : z ∈ S
    · rw [out z iS,he]; rfl
    obtain ⟨y,hy,ey⟩ := not_not.mp iS
    let v : D := (z.1,⟨y,le_of_lt hy⟩)
    have e : z = i v := Prod.ext rfl ey.symm
    have hn : v ∉ coreSet w := by
      intro hv
      rcases hz with h|h
      · exact (patch_int r hw ⟨v,hv⟩).ne h
      · exact OnePoint.coe_ne_infty _ (ey.trans h)
    have hb : b v = OnePoint.infty := blast_out (by
      rw [one_mul,← dist_eq_norm]; exact le_of_not_ge hn)
    rw [e,l]
    change π (a (i v),b v) = _
    rw [hb,← e,he]
    rfl
  obtain ⟨f,c,ef⟩ := descend π d.cont d.onto G cg (double_desc d endsG)
  have rF : fold ∘ f = F := by
    funext x
    obtain ⟨z,rfl⟩ := d.onto x
    rw [Function.comp_apply,ef]
    by_cases e : z ∈ S
    · rw [out z e,d.fb]; rfl
    obtain ⟨y,hy,ey⟩ := not_not.mp e
    let v : D := (z.1,⟨y,le_of_lt hy⟩)
    rw [show z = i v from Prod.ext rfl ey.symm,l,d.left]
    rfl
  refine ⟨f,c,rF.symm ▸ m.symm,fun v ↦ (ef _).trans (endsG _ (Or.inr rfl)),?_,?_⟩
  · intro v y hy
    exact ⟨_,(ef _).trans (out _ (by
      rintro ⟨z,hz,e⟩
      exact hy.not_ge ((OnePoint.coe_injective e) ▸ le_of_lt hz)))⟩
  · intro v y
    rw [ef,l (v,y)]
    change π (a (i (v,y)),b (v,y)) = _ ∨ _
    by_cases h : (v,y) ∈ coreSet w
    · left; rw [show a (i (v,y)) = y from n ⟨_,h⟩]
    · have e : b (v,y) = OnePoint.infty := blast_out (by
        rw [one_mul,← dist_eq_norm]; exact le_of_not_ge h)
      exact Or.inr ⟨e,_,by rw [e]; rfl⟩

lemma Double.obs (d : Double h π fold) (r : Reg h) (o : Bad (Block h)) :
    Obstruction A := by
  obtain ⟨φ,s,cf,cs,t,k,b⟩ := o
  obtain ⟨p,hp⟩ := r.slides
  have a : Ht (φ ∘ (p ∘ s)) id := ((hp.ht.symm.pre cs).post cf).trans k
  obtain ⟨f,m⟩ := over_ex r d (fun x ↦ hp.1 (s x)) (hp.ht.right.comp cs) cf a
  refine ⟨f,m.cont,d.stable r m hp (t.right cs k) t,?_⟩
  intro g cg hg
  have l := (hg.pre d.bc).post d.fc
  apply b _ (d.fc.comp (cg.comp d.bc))
  simp only [Function.comp_def,id_eq,m.bot,d.fb] at l
  exact l

lemma level_obs :
    ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W) (_ : FiniteDimensional ℝ W)
      (a : W → ℝ), Reg a ∧ ConnectedSpace (Level a) ∧ Obstruction (Level a) := by
  obtain ⟨U,b,c,d,g,r,e⟩ := new_thick
  let h := widen g ℝ
  have k : Same New (Block h) := e.trans ⟨_,core_he⟩
  have l := r.widen ℝ
  let a := widen h ((U × ℝ) × ℝ)
  have m : Reg a := l.widen _
  have : CompactSpace (Level a) := isCompact_iff_compactSpace.mp m.zero_compact
  have : ConnectedSpace (Block h) := k.connected
  have : ConnectedSpace (OnePoint (U × ℝ)) := one_conn
  obtain ⟨π,fold,q⟩ := double_ex l
  exact ⟨_,inferInstance,inferInstance,inferInstance,a,m,q.onto.connectedSpace q.cont,
    q.obs l (k.bad new_example)⟩

end Twist
end


noncomputable section
namespace Twist

open Manifold OMA.S_mo_436667
open scoped ContDiff Topology unitInterval

open Set Filter

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

lemma mutual_charts (f : X → Y) (g : Y → X) {s : Set X} {t : Set Y}
    (os : IsOpen s) (ot : IsOpen t) (cf : ContinuousOn f s) (cg : ContinuousOn g t)
    (l : LeftInvOn g f s) (r : LeftInvOn f g t) :
    ∃ e : OpenPartialHomeomorph X Y, (⇑e = f) ∧ (⇑e.symm = g) ∧
      e.source = s ∩ f ⁻¹' t ∧ e.target = t ∩ g ⁻¹' s := by
  let p := PartialEquiv.mk f g (s ∩ f ⁻¹' t) (t ∩ g ⁻¹' s)
    (fun x hx ↦ ⟨hx.2, show g (f x) ∈ s by rw [l hx.1]; exact hx.1⟩)
    (fun x hx ↦ ⟨hx.2, show f (g x) ∈ t by rw [r hx.1]; exact hx.1⟩)
    (fun _ hx ↦ l hx.1) (fun _ hx ↦ r hx.1)
  exact ⟨⟨⟨p,cf.mono inter_subset_left,cg.mono inter_subset_left⟩,
    cf.isOpen_inter_preimage os ot, cg.isOpen_inter_preimage ot os⟩,rfl,rfl,rfl,rfl⟩

structure Wheel where
  e : OpenPartialHomeomorph ℝ Circle
  base : 0 ∈ e.source
  val : turn = ⇑e

lemma wheel_ex : Nonempty Wheel := by
  obtain ⟨e,m,a⟩ := turn_cov.isLocalHomeomorph 0
  exact ⟨⟨e,m,a⟩⟩

def Wheel.angle (l : Wheel) (z w : Circle) : ℝ := l.e.symm (z⁻¹ * w)

def Wheel.arc (l : Wheel) (z : Circle) := {w | z⁻¹ * w ∈ l.e.target}

lemma Wheel.ao (l : Wheel) (z) : IsOpen (l.arc z) :=
  l.e.open_target.preimage (continuous_const.mul continuous_id)

lemma Wheel.start (l : Wheel) (z) : z ∈ l.arc z ∧ l.angle z z = 0 := by
  have a : l.e 0 = 1 := by rw [← l.val]; simp [turn]
  simp only [arc,mem_ofPred_eq,angle,inv_mul_cancel,← a]
  exact ⟨l.e.map_source l.base,l.e.left_inv l.base⟩

lemma Wheel.read (l : Wheel) (z) {t} (h : t ∈ l.e.source) :
    l.angle z (z * turn t) = t := by
  simp only [angle,inv_mul_cancel_left,l.val,l.e.left_inv h]

lemma Wheel.write (l : Wheel) (z w) (h : w ∈ l.arc z) :
    z * turn (l.angle z w) = w := by
  rw [angle,l.val,l.e.right_inv h,mul_inv_cancel_left]

lemma Wheel.ca (l : Wheel) (z w) (h : w ∈ l.arc z) : ContinuousAt (l.angle z) w :=
  (l.e.symm.continuousAt h).comp (continuousAt_const.mul continuousAt_id)

lemma Wheel.shift (l : Wheel) (z w : Circle) (t : ℝ) (h : z * turn t ∈ l.arc w) :
    ∀ᶠ s in 𝓝 t, l.angle w (z * turn s) = l.angle w (z * turn t) + (s-t) := by
  let a := l.angle w (z * turn t)
  have m : a ∈ l.e.source := l.e.map_target h
  have c : Continuous (fun s : ℝ ↦ a + (s-t)) := by fun_prop
  have j : a + (t-t) ∈ l.e.source := by simpa
  filter_upwards [c.continuousAt (l.e.open_source.mem_nhds j)] with s hs
  have e : w * turn (a + (s-t)) = z * turn s := by
    rw [turn_add,← mul_assoc,l.write _ _ h,mul_assoc,← turn_add]
    ring_nf
  exact e ▸ l.read w (t := a + (s-t)) hs

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {h : V → ℝ} {n : ℕ}

abbrev RingM (h : V → ℝ) := Level h × Circle

structure Collar (h : V → ℝ) (n : ℕ) where
  e : V ≃L[ℝ] E n
  v : V → V
  g : E n → V × ℝ
  cv : ContDiff ℝ ∞ v
  left : ∀ x, h x = 0 → ∀ᶠ z in 𝓝 (x,(0 : ℝ)), h z.1 = 0 →
    g (e (z.1 + z.2 • v z.1)) = z
  right : ∀ x, h x = 0 → ∀ᶠ y in 𝓝 (e x), h (g y).1 = 0 ∧
    e ((g y).1 + (g y).2 • v (g y).1) = y ∧ ContDiffAt ℝ ∞ g y
  l : Wheel

lemma collar_ex [FiniteDimensional ℝ V] (r : Reg h) : Nonempty (Collar h (Module.finrank ℝ V)) := by
  obtain ⟨v,g,c,b⟩ := r.inverse
  obtain ⟨l⟩ := wheel_ex
  let e := euc V
  refine ⟨⟨e,v,fun y ↦ g (e.symm y,0),c,?_,?_,l⟩⟩
  · intro x hx
    filter_upwards [(b _ hx).1] with z hz i
    simpa only [sleeve,i,ContinuousLinearEquiv.symm_apply_apply] using hz
  intro x hx
  let k := fun y ↦ (e.symm y,(0 : ℝ))
  have d : ContDiff ℝ ∞ k := e.symm.contDiff.prodMk contDiff_const
  have a : Tendsto k (𝓝 (e x)) (𝓝 (x,0)) := by
    simpa [k] using d.continuous.continuousAt (x := e x) |>.tendsto
  filter_upwards [a.eventually (b _ hx).2] with y hy
  obtain ⟨u,w⟩ := Prod.mk.inj hy.1
  refine ⟨w,?_,hy.2.comp y d.contDiffAt⟩
  exact (congrArg e u).trans (e.apply_symm_apply _)

namespace Collar

variable (d : Collar h n)

def locate (z : Circle) (p : RingM h) :=
  d.e (p.1.val + d.l.angle z p.2 • d.v p.1.val)

def valid (z : Circle) := interior {p : RingM h | p.2 ∈ d.l.arc z ∧
  d.g (d.locate z p) = (p.1.val,d.l.angle z p.2)}

def zone := interior {y : E n | h (d.g y).1 = 0 ∧
  d.e ((d.g y).1 + (d.g y).2 • d.v (d.g y).1) = y ∧ ContDiffAt ℝ ∞ d.g y ∧
  (d.g y).2 ∈ d.l.e.source}

lemma corner (x : Level h) (z) : d.locate z (x,z) = d.e x := by
  simp [locate,(d.l.start z).2]

lemma valid_at (x : Level h) (z) : (x,z) ∈ d.valid z := by
  apply mem_interior_iff_mem_nhds.mpr
  have a := d.l.start z
  have c : Tendsto (fun p : RingM h ↦ (p.1.val,d.l.angle z p.2)) (𝓝 (x,z)) (𝓝 (x.val,0)) := by
    rw [show (x.val,(0 : ℝ)) = (x.val,d.l.angle z z) by rw [a.2]]
    have b : ContinuousAt (fun p : RingM h ↦ d.l.angle z p.2) (x,z) :=
      (d.l.ca z z a.1).comp (g := d.l.angle z) (f := Prod.snd) (continuousAt_snd (p := (x,z)))
    exact (continuous_subtype_val.comp continuous_fst).continuousAt.prodMk b
  filter_upwards [c.eventually (d.left x x.property),
    continuous_snd.continuousAt ((d.l.ao z).mem_nhds a.1)] with p hp he
  exact ⟨he,hp p.1.property⟩

lemma g_center (x : Level h) : d.g (d.e x.val) = (x.val,0) := by
  simpa using (d.left _ x.property).self_of_nhds x.property

lemma zone_at (x : Level h) : d.e x ∈ d.zone := by
  apply mem_interior_iff_mem_nhds.mpr
  have c := (d.right _ x.property).self_of_nhds.2.2.continuousAt.snd
  have m : (d.g (d.e x.val)).2 ∈ d.l.e.source := by rw [d.g_center]; exact d.l.base
  filter_upwards [d.right _ x.property, c (d.l.e.open_source.mem_nhds m)] with y h1 h2
  exact ⟨h1.1,h1.2.1,h1.2.2,h2⟩

variable [Nonempty (Level h)]

open Classical in
def plot (z : Circle) (y : E n) : RingM h :=
  (if hy : h (d.g y).1 = 0 then ⟨(d.g y).1,hy⟩ else Classical.arbitrary _,
    z * turn (d.g y).2)

lemma plot_val (z) {y} (m : y ∈ d.zone) :
    (d.plot z y).1.val = (d.g y).1 := by
  simp [plot,(interior_subset m).1]

lemma pl (z) {p} (m : p ∈ d.valid z) : d.plot z (d.locate z p) = p := by
  obtain ⟨a,b⟩ := interior_subset m
  simp [plot,b,p.1.property,d.l.write z p.2 a]

lemma pr (z) {y} (m : y ∈ d.zone) : d.locate z (d.plot z y) = y := by
  obtain ⟨_,a,_,b⟩ := interior_subset m
  unfold locate
  rw [d.plot_val z m,show (d.plot z y).2 = z * turn (d.g y).2 from rfl,d.l.read _ b]
  exact a

lemma plot_c (z) : ContinuousOn (d.plot z) d.zone := by

  have c : ContinuousOn d.g d.zone :=
    fun y m ↦ (interior_subset m).2.2.1.continuousAt.continuousWithinAt
  change ContinuousOn (fun y ↦ ((d.plot z y).1,(d.plot z y).2)) _
  apply ContinuousOn.prodMk
  · apply (Topology.IsInducing.subtypeVal (t := {x | h x = 0})).continuousOn_iff.mpr
    exact c.fst.congr (fun _ m ↦ d.plot_val z m)
  · exact continuousOn_const.mul (turn_c.comp_continuousOn c.snd)

omit [Nonempty (Level h)] in
lemma locate_c (z) : ContinuousOn (d.locate z) (d.valid z) := by
  intro p m
  have a := (interior_subset m).1
  have c := (d.l.ca z p.2 a).comp (continuousAt_snd (p := p))
  have b : ContinuousAt (fun p : RingM h ↦ p.1.val) p := by fun_prop
  exact (d.e.continuous.continuousAt.comp
    (b.add (c.smul (d.cv.continuous.continuousAt.comp b)))).continuousWithinAt

def atlasMap (z : Circle) := (mutual_charts _ _ isOpen_interior isOpen_interior
  (d.locate_c z) (d.plot_c z) (fun _ m ↦ d.pl z m) (fun _ m ↦ d.pr z m)).choose

lemma atlasMap_val (z) : ⇑(d.atlasMap z) = d.locate z ∧
    ⇑(d.atlasMap z).symm = d.plot z ∧
    (d.atlasMap z).source = d.valid z ∩ d.locate z ⁻¹' d.zone ∧
    (d.atlasMap z).target = d.zone ∩ d.plot z ⁻¹' d.valid z :=
  (mutual_charts _ _ isOpen_interior isOpen_interior
    (d.locate_c z) (d.plot_c z) (fun _ m ↦ d.pl z m) (fun _ m ↦ d.pr z m)).choose_spec

lemma atlas_start (x : Level h) (z) : (x,z) ∈ (d.atlasMap z).source := by
  rw [(d.atlasMap_val z).2.2.1]
  exact ⟨d.valid_at x z,by rw [mem_preimage,d.corner]; exact d.zone_at x⟩

lemma atlas_in (z) {y} (a : y ∈ (d.atlasMap z).target) : y ∈ d.zone :=
  (show y ∈ d.zone ∩ d.plot z ⁻¹' d.valid z by rw [← (d.atlasMap_val z).2.2.2]; exact a).1

lemma atlas_out (z) {p} (a : p ∈ (d.atlasMap z).source) : p.2 ∈ d.l.arc z := by
  rw [(d.atlasMap_val z).2.2.1] at a
  exact (interior_subset a.1).1

lemma atlas_coord (x : Level h) (z) : d.atlasMap z (x,z) = d.e x := by
  rw [(d.atlasMap_val z).1,d.corner]

omit [Nonempty (Level h)] in
lemma g_s {y} (a : y ∈ d.zone) : ContDiffAt ℝ ∞ d.g y := (interior_subset a).2.2.1

variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]

lemma smooth_in {u : U} {F : U → RingM h} {T : U → ℝ} {z w : Circle}
    (m : F u ∈ (d.atlasMap w).source)
    (b : ContDiffAt ℝ ∞ (fun x ↦ (F x).1.val) u)
    (a : ContDiffAt ℝ ∞ T u) (e : ∀ᶠ x in 𝓝 u, (F x).2 = z * turn (T x)) :
    ContDiffAt ℝ ∞ (⇑(d.atlasMap w) ∘ F) u := by
  have l := d.atlas_out _ m
  rw [e.self_of_nhds] at l
  have t : ContDiffAt ℝ ∞ (fun x ↦ d.l.angle w (F x).2) u := by
    apply (contDiffAt_const (c := d.l.angle w (z * turn (T u))) |>.add
      (a.sub (contDiffAt_const (c := T u)))).congr_of_eventuallyEq
    filter_upwards [e,a.continuousAt.eventually (d.l.shift z w (T u) l)] with x h1 h2
    rw [h1]; exact h2
  rw [(d.atlasMap_val w).1]
  exact d.e.contDiff.contDiffAt.comp u (b.add (t.smul (d.cv.contDiffAt.comp u b)))

lemma change_s (z w) {y} (a : y ∈ (d.atlasMap z).target)
    (b : (d.atlasMap z).symm y ∈ (d.atlasMap w).source) :
    ContDiffAt ℝ ∞ (⇑(d.atlasMap w) ∘ ⇑(d.atlasMap z).symm) y := by
  rw [(d.atlasMap_val z).2.1] at b ⊢
  have m := d.atlas_in z a
  apply d.smooth_in (z := z) b _ (d.g_s m).snd (Eventually.of_forall (fun _ ↦ rfl))
  exact (d.g_s m).fst.congr_of_eventuallyEq
    (Eventually.mono (isOpen_interior.mem_nhds m) (fun _ hy ↦ d.plot_val z hy))

abbrev charts : ChartedSpace (E n) (RingM h) :=
  ⟨range d.atlasMap,fun p ↦ d.atlasMap p.2,fun p ↦ d.atlas_start p.1 p.2,
    fun p ↦ ⟨p.2,rfl⟩⟩

lemma manifold : letI := d.charts; IsManifold 𝓘(ℝ,E n) ∞ (RingM h) := by
  let _ := d.charts
  refine @IsManifold.mk _ _ _ _ _ _ _ _ _ _ _ _ ?_
  constructor
  rintro _ _ ⟨z,rfl⟩ ⟨w,rfl⟩
  apply mem_groupoid_of_pregroupoid.mpr
  constructor
  · intro x hx
    exact (d.change_s z w (y := x) hx.1.1 hx.1.2).contDiffWithinAt
  · intro x hx
    exact (d.change_s w z (y := x) hx.1.1 hx.1.2).contDiffWithinAt

end Collar

end Twist
end


noncomputable section
namespace Twist

open Manifold OMA.S_mo_436667
open scoped ContDiff Topology unitInterval

open Set Filter OpenPartialHomeomorph

variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {h : V → ℝ} [Nonempty (Level h)]

lemma ball_pd (x : E n) (r : ℝ) (hr : 0 < r) :
    IsLocalDiffeomorph 𝓘(ℝ,E n) 𝓘(ℝ,E n) ∞ (univBall x r) := by
  let e := univBall x r
  have c : ContMDiffOn 𝓘(ℝ,E n) 𝓘(ℝ,E n) ∞ e.symm e.target := by
    dsimp [e]
    rw [univBall_target x hr]
    exact contDiffOn_univBall_symm.contMDiffOn
  intro y
  exact ⟨⟨e.toPartialEquiv,e.open_source,e.open_target,
    contDiff_univBall.contMDiff.contMDiffOn,c⟩,show y ∈ e.source by simp [e],fun _ _ ↦ rfl⟩

namespace Collar

variable (d : Collar h n)

def back (z : Circle) (p : RingM h) : RingM h := (p.1,z⁻¹ * p.2)

lemma back_plot (z y) : back z (d.plot z y) = d.plot 1 y := by
  simp [back,plot]

lemma target_mono (z) : (d.atlasMap 1).target ⊆ (d.atlasMap z).target := by
  rw [(d.atlasMap_val 1).2.2.2,(d.atlasMap_val z).2.2.2]
  rintro y ⟨m,p⟩
  refine ⟨m,?_⟩
  change d.plot 1 y ∈ d.valid 1 at p
  change d.plot z y ∈ d.valid z
  rw [← d.back_plot z y] at p
  have c : Continuous (back (h := h) z) := by unfold back; fun_prop
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [c.continuousAt (isOpen_interior.mem_nhds p)] with x hx
  have a := interior_subset hx
  simpa [back,Wheel.arc,locate,Wheel.angle] using a

def Fits (r : ℝ) := 0 < r ∧ ∀ x : Level h,
    Metric.ball (d.e x.val) r ⊆ (d.atlasMap 1).target

lemma fits_ex [CompactSpace (Level h)] : ∃ r, d.Fits r := by
  have c : IsCompact (range (fun x : Level h ↦ d.e x.val)) :=
    isCompact_range (by fun_prop)
  have a : range (fun x : Level h ↦ d.e x.val) ⊆ (d.atlasMap 1).target := by
    rintro _ ⟨x,rfl⟩
    change d.e x.val ∈ _
    rw [← d.atlas_coord x 1]
    exact (d.atlasMap 1).map_source (d.atlas_start x 1)
  obtain ⟨r,b,i⟩ := margin c (d.atlasMap 1).open_target a
  exact ⟨r,b,fun x y hy ↦ i _ ⟨x,rfl⟩ y (Metric.mem_ball.mp hy).le⟩

def coord (r : ℝ) (p : RingM h × E n) := univBall (d.e p.1.1.val) r p.2

def disk (r : ℝ) (p : RingM h × E n) := d.plot p.1.2 (d.coord r p)

variable {d} {r : ℝ}

omit [Nonempty (Level h)] in
lemma coord_eq (d : Collar h n) (hr : 0 < r) (p : RingM h × E n) :
    d.coord r p = r • univUnitBall p.2 + d.e p.1.1.val := by
  rw [coord,univBall,dif_pos hr]
  rfl

omit [Nonempty (Level h)] in
lemma coord_c (d : Collar h n) (hr : 0 < r) : Continuous (d.coord r) := by
  simp_rw [funext (d.coord_eq hr)]
  have c : Continuous (univUnitBall : E n → E n) :=
    (contDiff_univUnitBall (n := ⊤)).continuous
  fun_prop

lemma Fits.inside (b : d.Fits r) (p : RingM h × E n) :
    d.coord r p ∈ (d.atlasMap 1).target := by
  apply b.2
  rw [← univBall_target _ b.1]
  exact (univBall (d.e p.1.1.val) r).map_source (by simp)

lemma Fits.zone (b : d.Fits r) (p : RingM h × E n) : d.coord r p ∈ d.zone :=
  d.atlas_in 1 (b.inside p)

lemma disk_zero (d : Collar h n) (r : ℝ) (p : RingM h) : d.disk r (p,0) = p := by
  unfold disk coord
  rw [univBall_apply_zero,← d.corner p.1 p.2]
  exact d.pl _ (d.valid_at p.1 p.2)

lemma Fits.disk_c (b : d.Fits r) : Continuous (d.disk r) := by
  have c := continuousOn_univ.mp ((d.plot_c 1).comp (d.coord_c b.1).continuousOn
    (show MapsTo (d.coord r) univ d.zone from fun p _ ↦ b.zone p))
  exact c.fst.prodMk (continuous_fst.snd.mul
    (turn_c.comp (show Continuous (d.g ∘ d.coord r) from continuous_iff_continuousAt.mpr
      fun p ↦ (d.g_s (b.zone p)).continuousAt.comp (d.coord_c b.1).continuousAt).snd))

lemma Fits.disk_ld (b : d.Fits r) (p : RingM h) :
    letI := d.charts
    IsLocalDiffeomorph 𝓘(ℝ,E n) 𝓘(ℝ,E n) ∞ (fun v ↦ d.disk r (p,v)) := by
  let _ := d.charts
  have _ := d.manifold
  let e := d.atlasMap p.2
  have c : ContMDiffOn 𝓘(ℝ,E n) 𝓘(ℝ,E n) ∞ e e.source :=
    contMDiffOn_chart (x := p)
  have a : ContMDiffOn 𝓘(ℝ,E n) 𝓘(ℝ,E n) ∞ e.symm e.target :=
    contMDiffOn_chart_symm (x := p)
  let l : PartialDiffeomorph 𝓘(ℝ,E n) 𝓘(ℝ,E n) (E n) (RingM h) ∞ :=
    ⟨e.symm.toPartialEquiv,e.open_target,e.open_source,a,c⟩
  intro v
  have m : d.coord r (p,v) ∈ e.target := d.target_mono _ (b.inside _)
  have i : IsLocalDiffeomorphAt 𝓘(ℝ,E n) 𝓘(ℝ,E n) ∞ (d.plot p.2) (d.coord r (p,v)) := by
    rw [← (d.atlasMap_val p.2).2.1]
    exact ⟨l,m,fun _ _ ↦ rfl⟩
  exact (ball_pd (d.e p.1.val) r b.1 v).comp 𝓘(ℝ,E n) (RingM h) i

end Collar

namespace Collar

variable {d : Collar h n} {r : ℝ}

def diskLift (d : Collar h n) (r : ℝ) (z : Circle) (u : E n × E n) :=
  d.disk r (d.plot z u.1,u.2)

lemma Fits.lift_s (b : d.Fits r) (z w : Circle) (u : E n × E n) (m : u.1 ∈ d.zone)
    (a : d.diskLift r z u ∈ (d.atlasMap w).source) :
    ContDiffAt ℝ ∞ (⇑(d.atlasMap w) ∘ d.diskLift r z) u := by
  let Y := fun t : E n × E n ↦ d.coord r (d.plot z t.1,t.2)
  have c : ContDiffAt ℝ ∞ (fun t : E n × E n ↦ d.g t.1) u :=
    (d.g_s m).comp u contDiffAt_fst
  have f : ContDiffAt ℝ ∞ Y u := by
    have g : ContDiffAt ℝ ∞ (fun t : E n × E n ↦ (d.plot z t.1).1.val) u := by
      apply c.fst.congr_of_eventuallyEq
      filter_upwards [continuous_fst.continuousAt (isOpen_interior.mem_nhds m)] with t ht
      exact d.plot_val _ ht
    have k : ContDiffAt ℝ ∞ (fun t : E n × E n ↦ univUnitBall t.2) u :=
      contDiff_univUnitBall.contDiffAt.comp u contDiffAt_snd
    exact ((k.const_smul r).add (d.e.contDiff.contDiffAt.comp u g)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ d.coord_eq b.1 _)
  have l : ContDiffAt ℝ ∞ (d.g ∘ Y) u := (d.g_s (b.zone _)).comp u f
  refine d.smooth_in (z := z) a ?_ (c.snd.add l.snd) ?_
  · exact l.fst.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ d.plot_val (d.plot z t.1).2 (b.zone (d.plot z t.1,t.2)))
  apply Eventually.of_forall
  intro t
  change z * turn (d.g t.1).2 * turn (d.g (Y t)).2 =
    z * turn ((d.g t.1).2 + (d.g (Y t)).2)
  rw [turn_add,mul_assoc]

lemma Fits.disk_s (b : d.Fits r) :
    letI := d.charts
    ContMDiff (𝓘(ℝ,E n).prod 𝓘(ℝ,E n)) 𝓘(ℝ,E n) ∞ (d.disk r) := by
  let _ := d.charts
  intro p
  apply contMDiffAt_iff.mpr
  refine ⟨b.disk_c.continuousAt,ContDiffAt.contDiffWithinAt ?_⟩
  change ContDiffAt ℝ ∞ (⇑(d.atlasMap (d.disk r p).2) ∘ d.disk r ∘
    fun t : E n × E n ↦ ((d.atlasMap p.1.2).symm t.1,t.2))
    (d.atlasMap p.1.2 p.1,p.2)
  rw [(d.atlasMap_val p.1.2).2.1]
  have m : p.1 ∈ (d.atlasMap p.1.2).source := d.atlas_start _ _
  apply b.lift_s _ _ _ (d.atlas_in _ ((d.atlasMap _).map_source m))
  unfold diskLift
  simp only [← (d.atlasMap_val p.1.2).2.1,(d.atlasMap _).left_inv m,Prod.mk.eta]
  exact d.atlas_start _ _

end Collar

namespace Collar

variable (d : Collar h n)

def spun (p : RingM h × RingM h) := back p.1.2 p.2

omit [Nonempty (Level h)] [NormedSpace ℝ V] in
lemma spun_c : Continuous (spun (h := h)) := by unfold spun back; fun_prop

def offset (p : RingM h × RingM h) :=
  d.atlasMap 1 (spun p) - d.e p.1.1.val

def window (r : ℝ) : Set (RingM h × RingM h) :=
  {p | spun p ∈ (d.atlasMap 1).source ∧ d.offset p ∈ (univBall 0 r).target}

open Classical in
def pair (r : ℝ) (p : RingM h × RingM h) : OnePoint (E n) :=
  if p ∈ d.window r then OnePoint.some ((univBall 0 r).symm (d.offset p))
  else OnePoint.infty

variable {d} {r : ℝ}

lemma Fits.offset_eq (b : d.Fits r) (x : RingM h) (v : E n) :
    d.coord r (x,v) = univBall 0 r v + d.e x.1.val := by
  rw [d.coord_eq b.1,univBall,dif_pos b.1]
  change _ = (r • univUnitBall v + (0 : E n)) + d.e x.1.val
  rw [add_zero]

lemma Fits.coords (b : d.Fits r) (x y : RingM h) (v : E n) :
    d.pair r (x,y) = OnePoint.some v ↔ d.disk r (x,v) = y := by
  have m : v ∈ (univBall (0 : E n) r).source := by simp
  have f : spun (x,d.disk r (x,v)) = (d.atlasMap 1).symm (d.coord r (x,v)) := by
    rw [(d.atlasMap_val 1).2.1]; exact d.back_plot _ _
  constructor
  · intro e
    unfold pair at e
    split_ifs at e with w
    · have a := OnePoint.coe_injective e
      have i : d.offset (x,y) = univBall 0 r v := by
        rw [← a,(univBall _ r).right_inv w.2]
      have j : d.coord r (x,v) = d.atlasMap 1 (spun (x,y)) := by
        rw [b.offset_eq,← i,offset,sub_add_cancel]
      rw [j,(d.atlasMap 1).left_inv w.1] at f
      obtain ⟨a1,a2⟩ := Prod.mk.inj f
      exact Prod.ext a1 (mul_left_cancel a2)
    · exact (OnePoint.infty_ne_coe v e).elim
  · rintro rfl
    have i : d.offset (x,d.disk r (x,v)) = univBall 0 r v := by
      rw [offset,f,(d.atlasMap 1).right_inv (b.inside _),b.offset_eq,add_sub_cancel_right]
    have w : (x,d.disk r (x,v)) ∈ d.window r := by
      constructor
      · rw [f]; exact (d.atlasMap 1).map_target (b.inside _)
      · rw [i]; exact (univBall _ r).map_source m
    rw [pair,if_pos w,i,(univBall _ r).left_inv m]

lemma Fits.pair_c [CompactSpace (Level h)] (b : d.Fits r) :
    Continuous (d.pair r) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases w : p ∈ d.window r
  · have a : ContinuousAt d.offset p := ((d.atlasMap 1).continuousAt w.1 |>.comp
      spun_c.continuousAt).sub (by fun_prop)
    have c := (univBall (0 : E n) r).symm.continuousAt w.2
    apply (OnePoint.continuous_coe.continuousAt.comp (c.comp a)).congr
    filter_upwards [spun_c.continuousAt ((d.atlasMap 1).open_source.mem_nhds w.1),
      a ((univBall (0 : E n) r).open_target.mem_nhds w.2)] with q h1 h2
    exact (if_pos (show q ∈ d.window r from ⟨h1,h2⟩)).symm
  have e : d.pair r p = OnePoint.infty := if_neg w
  apply infinity_cont e
  intro M _
  let f := fun x : RingM h × E n ↦ (x.1,d.disk r x)
  have c := (isCompact_univ (X := RingM h) |>.prod
    (isCompact_closedBall (0 : E n) M)).image (f := f) (continuous_fst.prodMk b.disk_c)
  have a : p ∉ f '' (univ ×ˢ Metric.closedBall 0 M) := by
    rintro ⟨⟨x,v⟩,_,rfl⟩
    exact OnePoint.infty_ne_coe v (e.symm.trans ((b.coords _ _ _).mpr rfl))
  filter_upwards [c.isClosed.isOpen_compl.mem_nhds a] with q hq v hv
  apply lt_of_not_ge
  intro l
  exact hq ⟨(q.1,v),⟨mem_univ _,by simpa [Metric.mem_closedBall] using l⟩,
    Prod.ext rfl ((b.coords _ _ _).mp hv)⟩

def frame [CompactSpace (Level h)] (b : d.Fits r) :
    letI := d.charts
    Framing n (RingM h) :=
  letI := d.charts
  ⟨d.disk r,b.disk_s,d.disk_zero r,b.disk_ld,⟨d.pair r,b.pair_c⟩,b.coords⟩

end Collar

end Twist
end


noncomputable section
namespace Twist

open Manifold OMA.S_mo_436667
open scoped ContDiff Topology unitInterval

variable {k n : ℕ}

lemma smash_c : Continuous (fun z : OnePoint (E k) × OnePoint (E n) ↦ smash z.1 z.2) := by
  let F (z : E k × E n) := OnePoint.some z
  have c : Continuous (fill OnePoint.infty F) := by
    apply fill_c OnePoint.continuous_coe
    intro u hu
    obtain ⟨M,_,e⟩ := inf_bound hu
    exact ⟨M,fun z y h ↦ e (z,y) (h.trans_le (le_max_right _ _))⟩
  have d : Continuous (fill OnePoint.infty (fill OnePoint.infty F ∘
      (Prod.swap : OnePoint (E n) × E k → E k × OnePoint (E n)))) := by
    apply fill_c (c.comp continuous_swap)
    intro u hu
    obtain ⟨M,_,e⟩ := inf_bound hu
    refine ⟨M,?_⟩
    intro z y h
    rcases op_cases z with rfl|⟨v,rfl⟩
    · exact mem_of_mem_nhds hu
    · exact e (y,v) (h.trans_le (le_max_left _ _))
  exact d.comp continuous_swap

lemma circle_homeo : ∃ e : Circle ≃ₜ OnePoint (E 1), e 1 = OnePoint.infty := by
  let l := Complex.orthonormalBasisOneI.repr
  let e : Circle ≃ₜ Metric.sphere (0 : E 2) 1 :=
    l.toHomeomorph.subtype (by
      intro x
      change dist x (0 : ℂ) = 1 ↔ dist (l x) 0 = 1
      simp)
  let a := onePointEquivSphereOfFinrankEq (V := E 1) (ι := Fin 2) (by simp [E])
  let b := e.trans a.symm
  let w := b.symm OnePoint.infty
  refine ⟨(Homeomorph.mulLeft w).trans b,?_⟩
  change b (w * 1) = _
  rw [mul_one,b.apply_symm_apply]

lemma suspension_loop :
    ∃ p : LP (OnePoint.infty : OnePoint (E 1)), Function.Surjective p ∧
      ∀ s t, p s = p t → s = t ∨ s = 0 ∧ t = 1 ∨ s = 1 ∧ t = 0 := by
  obtain ⟨e,h⟩ := circle_homeo
  exact ⟨push e e.continuous h lap,e.surjective.comp lap_surj,
    fun _ _ q ↦ lap_rel (e.injective q)⟩

variable {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] [T2Space Z]

lemma lp_descend [CompactSpace Z] {x : X} (p : LP (OnePoint.infty : OnePoint (E 1)))
    (s : Function.Surjective p) (d : ∀ a b, p a = p b →
      a = b ∨ a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0)
    {G : I × Z → LP x} (c : Continuous G) :
    ∃ H : C(I × OnePoint (E 1) × Z, X),
      (∀ t u z, H (t,p u,z) = G (t,z) u) ∧
      (∀ t z, H (t,OnePoint.infty,z) = x) := by
  let f (z : I × I × Z) := (z.1,p z.2.1,z.2.2)
  have cf : Continuous f := by unfold f; fun_prop
  have sf : Function.Surjective f := by
    rintro ⟨t,y,z⟩
    obtain ⟨u,rfl⟩ := s y
    exact ⟨(t,u,z),rfl⟩
  let g (z : I × I × Z) := G (z.1,z.2.2) z.2.1
  have cg : Continuous g := by unfold g; fun_prop
  have m (u v) (e : f u = f v) : g u = g v := by
    rcases u with ⟨t,a,z⟩
    rcases v with ⟨t',b,z'⟩
    obtain ⟨rfl,h,rfl⟩ : t = t' ∧ p a = p b ∧ z = z' := by simpa [f] using e
    rcases d a b h with rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [g]
  obtain ⟨H,h,l⟩ := descend f cf sf g cg m
  refine ⟨⟨H,h⟩,fun t u z ↦ l (t,u,z),?_⟩
  intro t z
  change H (t,OnePoint.infty,z) = _
  rw [← p.source]
  exact (l (t,0,z)).trans (G (t,z)).source

lemma Stable.suspension [CompactSpace Z] {f : Z → Z}
    (h : Stable f) {u : Z → OnePoint (E n)} (c : Continuous u) :
    StablyHomotopic u (fun z ↦ u (f z)) := by
  obtain ⟨p,s,d⟩ := suspension_loop
  let x : OnePoint (E 1 × E n) := OnePoint.infty
  let l (z : Z) : LP x := ⟨⟨fun t ↦ smash (p t) (u z),
    smash_c.comp (p.continuous.prodMk continuous_const)⟩,
    by dsimp; rw [p.source]; rfl,by dsimp; rw [p.target]; rfl⟩
  have cl : Continuous l := by
    apply Path.continuous_uncurry_iff.mp
    exact smash_c.comp ((p.continuous.comp continuous_snd).prodMk (c.comp continuous_fst))
  obtain ⟨G,cg,a,b⟩ := (h l cl).symm
  obtain ⟨H,e,r⟩ := lp_descend p s d cg
  refine ⟨1,H,?_,?_,r⟩
  · intro v z
    obtain ⟨t,rfl⟩ := s v
    rw [e,a]; rfl
  · intro v z
    obtain ⟨t,rfl⟩ := s v
    rw [e,b]; rfl

lemma Stable.dual [CompactSpace X] [T2Space X] [ChartedSpace (E n) X]
    (F : Framing n X) {f : C(X,X)} (a : Stable f) : UnstablyDualizable F F f :=
  ⟨ContinuousMap.id X,Stable.suspension (Stable.snd a) F.pairing.continuous⟩

end Twist
end

open Twist OMA.S_mo_436667 Manifold
open scoped ContDiff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_436667.main) := by
  intro dual
  obtain ⟨V,v,w,d,h,r,c,o⟩ := level_obs
  have : CompactSpace (Level h) := isCompact_iff_compactSpace.mp r.zero_compact
  obtain ⟨a⟩ := collar_ex r
  obtain ⟨δ,b⟩ := a.fits_ex
  let _ := a.charts
  have : IsManifold 𝓘(ℝ,E (Module.finrank ℝ V)) ∞ (RingM h) := a.manifold
  let F := Collar.frame b
  obtain ⟨f,cf,s,q⟩ := o.prod (B := Circle)
  let g : C(RingM h,RingM h) := ⟨f,cf⟩
  obtain ⟨k,l,-⟩ := dual _ _ _ F F g (Stable.dual F (f := g) s)
  exact q k k.continuous (Ht.bundle.mpr l)
