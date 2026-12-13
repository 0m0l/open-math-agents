import OMAStatements.S_mo_154427
import Mathlib

open OMA.S_mo_154427

theorem OMA.solution : type_of% @OMA.S_mo_154427.main := by
  intro X _ _ hdiam
  have mpos : ∀ n, 0 < mesh n := fun n => by unfold mesh; positivity
  have m0 : mesh 0 = 1 := by simp [mesh]
  have msucc : ∀ n, mesh n = 2 * mesh (n+1) := by
    intro n
    unfold mesh
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, pow_succ]
    field_simp
  have part1 : ∀ (n : ℕ) (s : ℕ → Finset X),
      (∀ i ≤ n, BaseCover (mesh i) (s i)) →
      FunCover (X:=X) (3 * mesh n) (8 ^ (∑ i ∈ Finset.range (n+1), (s i).card)) := by
    intro n s hs
    classical
    choose par hpar using fun (i : ℕ) (h : i ≤ n) (x : X) => hs i h x
    let q : Lip X → ℕ → X → ℤ := fun f i y => ⌊f.1 y / mesh i⌋
    let prev : Lip X → ℕ → X → ℤ := fun f i y =>
      match i with
      | 0 => 0
      | j+1 => if h : j ≤ n then q f j (par j h y) else 0
    let D : Type := (i : Fin (n+1)) → (s i.1) → Fin 8
    let code : Lip X → D := fun f i y =>
      Fin.ofNat 8 (q f i.1 y.1 - 2 * prev f i.1 y.1 + 2).toNat
    have range : ∀ (f : Lip X) (i : ℕ), i ≤ n → ∀ y : X,
        0 ≤ q f i y - 2 * prev f i y + 2 ∧ q f i y - 2 * prev f i y + 2 < 8 := by
      intro f i hi y
      cases i with
      | zero =>
        have h := f.2.2 y
        have a : (-1 : ℤ) ≤ q f 0 y := by
          apply Int.le_floor.mpr
          rw [m0, div_one]; exact_mod_cast h.1
        have b : q f 0 y < 2 := by
          apply Int.floor_lt.mpr
          rw [m0, div_one]
          have := h.2
          push_cast; linarith
        have c : prev f 0 y = 0 := rfl
        omega
      | succ j =>
        have hj : j ≤ n := by omega
        have c : prev f (j+1) y = q f j (par j hj y) := by
          show (if h : j ≤ n then q f j (par j h y) else 0) = _
          rw [dif_pos hj]
        rw [c]
        set z := par j hj y with hz
        have d : dist y z ≤ 2 * mesh (j+1) := by
          rw [← msucc]; exact (hpar j hj y).2
        have l := f.2.1.dist_le_mul y z
        rw [NNReal.coe_one, one_mul, Real.dist_eq] at l
        have l' := abs_le.mp (l.trans d)
        have mp := mpos (j+1)
        have f1 : (q f j z : ℝ) ≤ f.1 z / mesh j := Int.floor_le _
        have f2 : f.1 z / mesh j < (q f j z : ℝ) + 1 := Int.lt_floor_add_one _
        rw [le_div_iff₀ (mpos j), msucc j] at f1
        rw [div_lt_iff₀ (mpos j), msucc j] at f2
        have a : 2 * q f j z - 2 ≤ q f (j+1) y := by
          apply Int.le_floor.mpr
          rw [le_div_iff₀ mp]
          push_cast
          nlinarith [l'.1]
        have b : q f (j+1) y < 2 * q f j z + 4 := by
          apply Int.floor_lt.mpr
          rw [div_lt_iff₀ mp]
          push_cast
          nlinarith [l'.2]
        omega
    have same : ∀ f g : Lip X, code f = code g → ∀ i ≤ n, ∀ y ∈ s i, q f i y = q g i y := by
      intro f g h i
      induction i with
      | zero =>
        intro hi y hy
        have e := congrFun (congrFun h ⟨0, by omega⟩) ⟨y, hy⟩
        have e' := congrArg Fin.val e
        simp only [code, Fin.val_ofNat] at e'
        have rf := range f 0 hi y
        have rg := range g 0 hi y
        have cf : prev f 0 y = 0 := rfl
        have cg : prev g 0 y = 0 := rfl
        omega
      | succ j ih =>
        intro hi y hy
        have hj : j ≤ n := by omega
        have e := congrFun (congrFun h ⟨j+1, by omega⟩) ⟨y, hy⟩
        have e' := congrArg Fin.val e
        simp only [code, Fin.val_ofNat] at e'
        have rf := range f (j+1) hi y
        have rg := range g (j+1) hi y
        have cf : prev f (j+1) y = q f j (par j hj y) := by
          show (if h : j ≤ n then q f j (par j h y) else 0) = _
          rw [dif_pos hj]
        have cg : prev g (j+1) y = q g j (par j hj y) := by
          show (if h : j ≤ n then q g j (par j h y) else 0) = _
          rw [dif_pos hj]
        have p := ih hj (par j hj y) (hpar j hj y).1
        omega
    have close : ∀ f g : Lip X, code f = code g → ∀ x, |f.1 x - g.1 x| ≤ 3 * mesh n := by
      intro f g h x
      obtain ⟨hm, hd⟩ := hpar n le_rfl x
      set y := par n le_rfl x
      have e := same f g h n le_rfl y hm
      have mp := mpos n
      have a : |f.1 y / mesh n - g.1 y / mesh n| < 1 := Int.abs_sub_lt_one_of_floor_eq_floor e
      rw [← sub_div, abs_div, abs_of_pos mp, div_lt_one mp] at a
      have lf := f.2.1.dist_le_mul x y
      have lg := g.2.1.dist_le_mul x y
      rw [NNReal.coe_one, one_mul, Real.dist_eq] at lf lg
      have u := abs_le.mp (lf.trans hd)
      have v := abs_le.mp (lg.trans hd)
      have w := abs_lt.mp a
      rw [abs_le]
      constructor <;> linarith [u.1, u.2, v.1, v.2, w.1, w.2]
    let rep : D → Lip X := fun c =>
      if h : ∃ f, code f = c then h.choose
      else ⟨fun _ => 0, LipschitzWith.const 0 |>.weaken zero_le_one, fun _ => by simp⟩
    refine ⟨Finset.univ.image rep, ?_, ?_⟩
    · refine Finset.card_image_le.trans (le_of_eq ?_)
      rw [Finset.card_univ]
      show Fintype.card ((i : Fin (n+1)) → (s i.1) → Fin 8) = _
      rw [Fintype.card_pi]
      simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
      rw [Finset.prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range (fun i => (s i).card)]
    · intro f
      refine ⟨rep (code f), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
      have h : ∃ g, code g = code f := ⟨f, rfl⟩
      have : rep (code f) = h.choose := dif_pos h
      rw [this]
      exact close f _ h.choose_spec.symm
  refine ⟨part1, ?_, ?_⟩
  · intro K hK hdbl n
    classical
    obtain ⟨x0⟩ := (inferInstance : Nonempty X)
    choose cov hcard hcov using hdbl
    let s : ℕ → Finset X := fun i => Nat.rec {x0}
      (fun j prev => prev.biUnion (fun y => cov y (mesh j) (mpos j))) i
    have s0 : s 0 = {x0} := rfl
    have ssucc : ∀ j, s (j+1) = (s j).biUnion (fun y => cov y (mesh j) (mpos j)) := fun _ => rfl
    have bc : ∀ i, BaseCover (mesh i) (s i) := by
      intro i
      induction i with
      | zero =>
        intro x
        exact ⟨x0, by rw [s0]; exact Finset.mem_singleton_self _, by rw [m0]; exact hdiam _ _⟩
      | succ j ih =>
        intro x
        obtain ⟨y, hy, hd⟩ := ih x
        obtain ⟨z, hz, hd'⟩ := hcov y (mesh j) (mpos j) x hd
        refine ⟨z, ?_, ?_⟩
        · rw [ssucc, Finset.mem_biUnion]; exact ⟨y, hy, hz⟩
        · have := msucc j; linarith
    have sc : ∀ i, (s i).card ≤ K^i := by
      intro i
      induction i with
      | zero => simp [s0]
      | succ j ih =>
        rw [ssucc, pow_succ]
        exact Finset.card_biUnion_le.trans
          ((Finset.sum_le_card_nsmul _ _ K (fun y _ => hcard _ _ _)).trans
            (by rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ ih))
    have geo : ∀ m, ∑ i ∈ Finset.range (m+1), K^i ≤ 2 * K^m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ]
        have : 2 * K^m ≤ K^(m+1) := by
          rw [pow_succ']; exact Nat.mul_le_mul_right _ hK
        omega
    obtain ⟨t, ht, hf⟩ := part1 n s (fun i _ => bc i)
    refine ⟨t, ht.trans (Nat.pow_le_pow_right (by norm_num) ?_), hf⟩
    exact (Finset.sum_le_sum (fun i _ => sc i)).trans (geo n)
  · rintro r t hr hr1 hsep ⟨M, hM, c, hc, hcov⟩
    classical
    let F : Finset X → X → ℝ := fun A x =>
      A.fold max (-(3*r/2)) (fun a => 3*r/2 - dist x a)
    have le_iff : ∀ A x v, F A x ≤ v ↔ -(3*r/2) ≤ v ∧ ∀ a ∈ A, 3*r/2 - dist x a ≤ v :=
      fun A x v => Finset.fold_max_le v
    have lower : ∀ A x, -(3*r/2) ≤ F A x := fun A x => ((le_iff A x _).mp le_rfl).1
    have term : ∀ A x, ∀ a ∈ A, 3*r/2 - dist x a ≤ F A x :=
      fun A x => ((le_iff A x _).mp le_rfl).2
    have upper : ∀ A x, F A x ≤ 3*r/2 := by
      intro A x
      rw [le_iff]
      exact ⟨by linarith, fun a _ => by linarith [dist_nonneg (x := x) (y := a)]⟩
    have lip : ∀ A, LipschitzWith 1 (F A) := by
      intro A
      apply LipschitzWith.of_le_add
      intro x y
      rw [le_iff]
      refine ⟨by linarith [lower A y, dist_nonneg (x := x) (y := y)], fun a ha => ?_⟩
      have := term A y a ha
      have := dist_triangle y x a
      rw [dist_comm y x] at this
      linarith
    let G : Finset X → Lip X := fun A =>
      ⟨F A, lip A, fun x => ⟨by linarith [lower A x], by linarith [upper A x]⟩⟩
    have onA : ∀ A, ∀ a ∈ A, F A a = 3*r/2 := by
      intro A a ha
      refine le_antisymm (upper A a) ?_
      have := term A a a ha
      rwa [dist_self, sub_zero] at this
    have offA : ∀ A ⊆ t, ∀ b ∈ t, b ∉ A → F A b = -(3*r/2) := by
      intro A hA b hb hbA
      refine le_antisymm ?_ (lower A b)
      rw [le_iff]
      refine ⟨le_rfl, fun a ha => ?_⟩
      have := hsep b hb a (hA ha) (fun e => hbA (e ▸ ha))
      linarith
    choose g hg hgc using fun A => hcov (G A)
    have inj : Set.InjOn g (t.powerset : Set (Finset X)) := by
      intro A hA B hB h
      rw [Finset.mem_coe, Finset.mem_powerset] at hA hB
      have sub : ∀ A B : Finset X, A ⊆ t → B ⊆ t → g A = g B → A ⊆ B := by
        intro A B hA hB h a ha
        by_contra hb
        have u := abs_le.mp (hgc A a)
        have v := abs_le.mp (hgc B a)
        have p : (G A).1 a = 3*r/2 := onA A a ha
        have q : (G B).1 a = -(3*r/2) := offA B hB a (hA ha) hb
        rw [p, h] at u
        rw [q] at v
        linarith [u.1, u.2, v.1, v.2]
      exact Finset.Subset.antisymm (sub A B hA hB h) (sub B A hB hA h.symm)
    have := Finset.card_le_card_of_injOn g (t := c) (fun A _ => hg A) inj
    rw [Finset.card_powerset] at this
    omega
