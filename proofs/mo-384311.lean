import OMAStatements.S_mo_384311

open OMA.S_mo_384311 CliffordAlgebra

namespace SpinHelp

variable {d : ℕ}

lemma sq (i : Fin d) : axis i * axis i = -1 := by
  unfold axis
  rw [ι_sq_scalar]
  simp [euclideanForm, QuadraticMap.proj_apply, Pi.single_apply]
  exact (map_neg (algebraMap ℝ (Cl d)) 1).trans (congrArg Neg.neg (map_one _))

lemma anti {i j : Fin d} (h : i ≠ j) : axis i * axis j = -(axis j * axis i) := by
  apply eq_neg_of_add_eq_zero_left
  unfold axis
  rw [ι_mul_ι_add_swap]
  simp [euclideanForm, QuadraticMap.polar,
    QuadraticMap.proj_apply, Pi.single_apply, mul_add, Finset.sum_add_distrib, h, h.symm]
  exact map_zero (algebraMap ℝ (Cl d))

lemma pin {x : Cl d} (hx : x ∈ Set.range (ι (euclideanForm d))) (hs : x * x = -1) :
    x ∈ pinGroup (euclideanForm d) := by
  let u : (Cl d)ˣ := ⟨x, -x, by simp [hs], by simp [hs]⟩
  refine ⟨⟨u, Subgroup.subset_closure hx, rfl⟩, ?_⟩
  obtain ⟨m, rfl⟩ := hx
  exact ⟨by rw [star_ι, neg_mul, hs, neg_neg], by rw [star_ι, mul_neg, hs, neg_neg]⟩

lemma pair {x y : Cl d} (hx : x ∈ Set.range (ι (euclideanForm d)))
    (hy : y ∈ Set.range (ι (euclideanForm d))) (hs : x*x = -1) (ht : y*y = -1) :
    x*y ∈ spinGroup (euclideanForm d) := by
  refine ⟨(pinGroup _).mul_mem (pin hx hs) (pin hy ht), ?_⟩
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ι_mul_ι_mem_evenOdd_zero _ a b

lemma unit {x : Cl d} (hx : x ∈ spinGroup (euclideanForm d)) : IsUnit x :=
  ⟨⟨x, star x, hx.1.2.2, hx.1.2.1⟩, rfl⟩

lemma separate {x : Cl d} (hx : x ∈ spinGroup (euclideanForm d)) : x ≠ -x := by
  intro h
  apply (unit hx).ne_zero
  exact (Module.forall_dual_apply_eq_zero_iff ℝ x).mp fun L => by
    have e := congrArg L h
    rw [map_neg] at e
    linarith

lemma closedZero (v : unitInterval → Cl d)
    (hv : ∀ L : Cl d →ₗ[ℝ] ℝ, Continuous fun t => L (v t)) :
    IsClosed {t | v t = 0} := by
  have e : {t | v t = 0} = ⋂ L : Cl d →ₗ[ℝ] ℝ, {t | L (v t) = 0} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact (Module.forall_dual_apply_eq_zero_iff ℝ _).symm
  rw [e]
  exact isClosed_iInter fun L => isClosed_eq (hv L) continuous_const

lemma same (b : Bool) (f g : FrameLoop d) (h : SameFrames f g) :
    inducedClass b f = inducedClass b g := by
  classical
  let S := {t | g.lift t - f.lift t = 0}
  have e : Sᶜ = {t | g.lift t + f.lift t = 0} := by
    ext t
    simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, sub_eq_zero, add_eq_zero_iff_eq_neg]
    exact ⟨(h t).resolve_left, fun a c => separate (f.spin t) (c.symm.trans a)⟩
  have hc : IsClopen S := by
    constructor
    · exact closedZero (fun t => g.lift t - f.lift t) fun L => by
        simp only [map_sub]
        exact (g.continuous L).sub (f.continuous L)
    · rw [← isClosed_compl_iff, e]
      exact closedZero (fun t => g.lift t + f.lift t) fun L => by
        simp only [map_add]
        exact (g.continuous L).add (f.continuous L)
  rcases isClopen_iff.mp hc with he|he
  · have a (t) : g.lift t = -f.lift t := (h t).resolve_left fun ht =>
      Set.notMem_empty t (he ▸ (show t ∈ S from sub_eq_zero.mpr ht))
    cases b <;> simp [inducedClass, a, neg_eq_iff_eq_neg]
  · have a (t) : g.lift t = f.lift t := sub_eq_zero.mp (show t ∈ S by rw [he]; trivial)
    simp [inducedClass, a]

variable {n : ℕ}

lemma flip (b r : Bool) (f : FrameLoop (n+2)) (h : Adapted r f) :
    ∃ g : FrameLoop (n+2), (∀ t, g.lift t = f.lift t * tangentReflection n) ∧
      Adapted (!r) g ∧ inducedClass b g = inducedClass b f := by
  let R := tangentReflection n
  have hr : R ∈ spinGroup (euclideanForm (n+2)) :=
    pair ⟨_,rfl⟩ ⟨_,rfl⟩ (sq 0) (sq 1)
  have he : R * axis 0 = -(axis 0 * R) := by
    unfold R tangentReflection
    rw [mul_assoc, anti (show (1 : Fin (n+2)) ≠ 0 by simp), mul_neg]
  let g : FrameLoop (n+2) := {
    lift := fun t => f.lift t * R
    spin := fun t => (spinGroup _).mul_mem (f.spin t) hr
    continuous := fun L => f.continuous (L.comp (LinearMap.mulRight ℝ R))
    closes := by rcases f.closes with a|a <;> simp [a] }
  refine ⟨g, fun _ => rfl, ?_, ?_⟩
  · intro t
    change f.lift t * R * _ = _ * (f.lift t * R)
    rw [mul_assoc, he, mul_neg, ← mul_assoc, h]
    cases r <;> simp [mul_assoc]
  · classical
    cases b <;> simp [inducedClass, g, ← neg_mul, (unit hr).mul_left_inj]

lemma form2 (x : Cl 2) (hx : x ∈ evenOdd (euclideanForm 2) 0) :
    ∃ a b : ℝ, x = a • (1 : Cl 2) + b • tangentReflection 0 := by
  let i : Fin 2 := 0
  let j : Fin 2 := 1
  have E (v : Fin 2 → ℝ) :
      ι (euclideanForm 2) v = v i • axis i + v j • axis j := by
    unfold axis
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext k
    fin_cases k <;> simp [i,j]
  have A := anti (show j ≠ i by decide)
  have B : axis i * (axis i * axis j) = -axis j := by rw [← mul_assoc, sq, neg_one_mul]
  have C : axis j * (axis i * axis j) = axis i := by
    rw [← mul_assoc, A, neg_mul, mul_assoc, sq, mul_neg_one, neg_neg]
  induction x, hx using even_induction with
  | algebraMap a => exact ⟨a,0,by simp [Algebra.smul_def]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,b,rfl⟩ := hx
    obtain ⟨c,d,rfl⟩ := hy
    exact ⟨a+c,b+d,by simp only [add_smul]; abel⟩
  | ι_mul_ι_mul u v x _ hx =>
    obtain ⟨a,b,h⟩ := hx
    change x = a • (1 : Cl 2) + b • (axis i * axis j) at h
    have H : ι (euclideanForm 2) v * x =
        (v i*a + v j*b) • axis i + (v j*a - v i*b) • axis j := by
      rw [E, h]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, B, C]
      module
    rw [mul_assoc, H, E]
    generalize v i*a + v j*b = c
    generalize v j*a - v i*b = d
    refine ⟨-u i*c-u j*d,u i*d-u j*c,?_⟩
    change _ = _ + _ • (axis i * axis j)
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, sq, A]
    module

lemma signs (x : Cl 2) (hx : x ∈ spinGroup (euclideanForm 2))
    (h : x * axis 0 = axis 0 * x) : x = 1 ∨ x = -1 := by
  obtain ⟨a,b,rfl⟩ := form2 x hx.2
  have B : axis (0 : Fin 2) * (axis 0 * axis 1) = -axis 1 := by
    rw [← mul_assoc, sq, neg_one_mul]
  have C : axis (0 : Fin 2) * axis 1 * axis 0 = axis 1 := by
    rw [mul_assoc, anti (show (1 : Fin 2) ≠ 0 by decide), mul_neg, B, neg_neg]
  unfold tangentReflection at h
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, B, C,
    smul_neg, add_right_inj] at h
  have hb : b = 0 := by
    have hz : (2*b) • axis (1 : Fin 2) = 0 := by
      rw [mul_smul, two_smul, ← neg_eq_iff_add_eq_zero, ← h]
    have hn : axis (1 : Fin 2) ≠ 0 := by
      intro he
      simpa [he] using sq (1 : Fin 2)
    exact (mul_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hn)).resolve_left (by norm_num)
  subst b
  simp only [zero_smul, add_zero] at hx ⊢
  have hu : star (a • (1 : Cl 2)) * (a • (1 : Cl 2)) = 1 := hx.1.2.1
  simp only [CliffordAlgebra.star_smul, star_one, smul_mul_assoc, one_mul, smul_smul] at hu
  have ha : a*a = 1 := by
    apply (smul_left_injective ℝ (one_ne_zero : (1 : Cl 2) ≠ 0))
    simpa only [one_smul] using hu
  rcases sq_eq_one_iff.mp (show a^2 = 1 by rw [pow_two, ha]) with h|h <;> simp [h]

lemma plane {i j : Fin d} (h : i ≠ j) (c s : ℝ) (e : c^2+s^2 = 1) :
    c • (1 : Cl d) + s • (axis i * axis j) ∈ spinGroup (euclideanForm d) := by
  let v := (-c) • axis i + s • axis j
  have hv : v ∈ Set.range (ι (euclideanForm d)) := by
    refine ⟨(-c) • Pi.single i 1 + s • Pi.single j 1, ?_⟩
    rw [map_add, map_smul, map_smul]
    rfl
  have hs : v*v = -1 := by
    unfold v
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, sq, anti h]
    calc
      _ = (c^2+s^2) • (-1 : Cl d) := by module
      _ = _ := by rw [e, one_smul]
  have he : axis i * v = c • (1 : Cl d) + s • (axis i * axis j) := by
    simp [v, mul_add, mul_smul_comm, sq]
  rw [← he]
  exact pair ⟨_,rfl⟩ hv (sq i) hs

lemma different (b : Bool) (f g : FrameLoop d)
    (h : g.lift 0 = f.lift 0) (k : g.lift 1 = -f.lift 1) :
    inducedClass b g ≠ inducedClass b f := by
  classical
  have hn := separate (f.spin 0)
  have hm := Ne.symm hn
  rcases f.closes with a|a <;> cases b <;> simp [inducedClass, h, k, a, hn, hm]

lemma twist (hn : 0 < n) (b r : Bool) (f : FrameLoop (n+2)) (h : Adapted r f) :
    ∃ g : FrameLoop (n+2), Adapted r g ∧ inducedClass b g ≠ inducedClass b f := by
  let i : Fin (n+2) := ⟨1, by omega⟩
  let j : Fin (n+2) := ⟨2, by omega⟩
  have hi : i ≠ 0 := by intro e; have := congrArg Fin.val e; simp [i] at this
  have hj : j ≠ 0 := by intro e; have := congrArg Fin.val e; simp [j] at this
  have hij : i ≠ j := by intro e; have := congrArg Fin.val e; simp [i,j] at this
  let A := axis i * axis j
  have ha : A * axis 0 = axis 0 * A := by
    unfold A
    rw [mul_assoc, anti hj, mul_neg, ← mul_assoc, anti hi, neg_mul, neg_neg, mul_assoc]
  let w (t : unitInterval) := Real.pi * (t : ℝ)
  let p (t : unitInterval) := Real.cos (w t) • (1 : Cl (n+2)) + Real.sin (w t) • A
  have hp (t) : p t * axis 0 = axis 0 * p t := by
    simp only [p, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, ha]
  have z : p 0 = 1 := by simp [p,w]
  have o : p 1 = -1 := by simp [p,w]
  let g : FrameLoop (n+2) := {
    lift := fun t => f.lift t * p t
    spin := fun t => (spinGroup _).mul_mem (f.spin t)
      (plane hij _ _ (Real.cos_sq_add_sin_sq _))
    continuous := fun L => by
      have hw : Continuous w := continuous_const.mul continuous_subtype_val
      have H : Continuous (fun t => L (f.lift t * A)) :=
        f.continuous (L.comp (LinearMap.mulRight ℝ A))
      simp only [p, mul_add, mul_smul_comm, mul_one, map_add, map_smul, smul_eq_mul]
      exact ((Real.continuous_cos.comp hw).mul (f.continuous L)).add
        ((Real.continuous_sin.comp hw).mul H)
    closes := by rcases f.closes with a|a <;> simp [o,z,a] }
  refine ⟨g, ?_, different b f g (by simp [g,z]) (by simp [g,o])⟩
  intro t
  change f.lift t * p t * _ = _ * (f.lift t * p t)
  rw [mul_assoc, hp, ← mul_assoc, h, mul_assoc]

lemma two (b : Bool) (f g : FrameLoop (0+2)) (hf : Adapted false f)
    (hg : Adapted false g) : inducedClass b f = inducedClass b g := by
  apply same
  intro t
  rcases signs _ (f.spin t) (hf t) with a|a <;>
    rcases signs _ (g.spin t) (hg t) with c|c <;> simp [a,c]

end SpinHelp

theorem OMA.solution : type_of% @OMA.S_mo_384311.main := by
  intro n b
  refine ⟨SpinHelp.same b, SpinHelp.flip b, fun hn => SpinHelp.twist hn b, ?_⟩
  intro hn r f g hf hg
  subst n
  cases r
  · exact SpinHelp.two b f g hf hg
  · obtain ⟨u, _, hu, eu⟩ := SpinHelp.flip b true f hf
    obtain ⟨v, _, hv, ev⟩ := SpinHelp.flip b true g hg
    exact eu.symm.trans ((SpinHelp.two b u v hu hv).trans ev)
