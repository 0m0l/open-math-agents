import OMAStatements.S_mo_470684

namespace OMA.S_mo_470684

/-! ### Basic AbGroup and UltraScale Lemmas -/

private lemma ab_add_zero (G : AbGroup) (a : G.Carrier) : G.add a G.zero = a := by
  rw [G.add_comm, G.zero_add]

private lemma ab_neg_add (G : AbGroup) (a : G.Carrier) : G.add (G.neg a) a = G.zero := by
  rw [G.add_comm, G.add_neg]

private lemma ab_add_left_cancel (G : AbGroup) {a b c : G.Carrier} (h : G.add a b = G.add a c) :
    b = c := by
  have h1 := congrArg (G.add (G.neg a)) h
  rw [← G.add_assoc, ← G.add_assoc, ab_neg_add, G.zero_add, G.zero_add] at h1
  exact h1

private lemma ab_neg_zero (G : AbGroup) : G.neg G.zero = G.zero := by
  have h := G.add_neg G.zero
  rw [G.zero_add] at h
  exact h

private lemma ab_neg_neg (G : AbGroup) (a : G.Carrier) : G.neg (G.neg a) = a := by
  apply ab_add_left_cancel G (a := G.neg a)
  rw [G.add_neg, ab_neg_add]

private lemma ab_neg_add_dist (G : AbGroup) (a b : G.Carrier) :
    G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  apply ab_add_left_cancel G (a := G.add a b)
  rw [G.add_neg, G.add_assoc, ← G.add_assoc b, G.add_comm b (G.neg a),
      G.add_assoc (G.neg a), G.add_neg, ab_add_zero, G.add_neg]

private lemma ab_sub_eq_zero (G : AbGroup) {a b : G.Carrier} (h : G.add a (G.neg b) = G.zero) :
    a = b := by
  have h1 := congrArg (fun t => G.add t b) h
  rw [G.add_assoc, ab_neg_add, ab_add_zero, G.zero_add] at h1
  exact h1

private lemma ab_sub_add_cancel (G : AbGroup) (a b : G.Carrier) :
    G.add (G.add a (G.neg b)) b = a := by
  rw [G.add_assoc, ab_neg_add, ab_add_zero]

private lemma ab_sub_add_sub (G : AbGroup) (a b c : G.Carrier) :
    G.add (G.add a (G.neg b)) (G.add b (G.neg c)) = G.add a (G.neg c) := by
  rw [G.add_assoc, ← G.add_assoc (G.neg b), ab_neg_add, G.zero_add]

private lemma ab_sub_sub_cancel (G : AbGroup) (a b c : G.Carrier) :
    G.add (G.add a (G.neg b)) (G.neg (G.add c (G.neg b))) = G.add a (G.neg c) := by
  rw [ab_neg_add_dist, ab_neg_neg, G.add_comm (G.neg c) b, ab_sub_add_sub]

private lemma ab_neg_sub (G : AbGroup) (a b : G.Carrier) :
    G.neg (G.add a (G.neg b)) = G.add b (G.neg a) := by
  rw [ab_neg_add_dist, ab_neg_neg, G.add_comm]

private lemma iterStep_le {Rad : Type} (S : UltraScale Rad) (k : Nat) (r : Rad) :
    S.le (iterStep S k r) r := by
  induction k with
  | zero => exact S.le_refl r
  | succ m ih => exact S.le_trans (S.step_le _) ih

private lemma exists_le_both {Rad : Type} (S : UltraScale Rad) (r1 r2 : Rad) :
    ∃ ε : Rad, S.le ε r1 ∧ S.le ε r2 := by
  rcases S.shrinking r1 r2 with ⟨k, hk⟩
  exact ⟨iterStep S k r1, iterStep_le S k r1, hk⟩

/-! ### Part 1: Ultrametric Contraction Inverse Function Theorem -/

private lemma part1 {Rad : Type} (S : UltraScale Rad) (M : CompleteUltraGroup S) (R : Rad)
    (f : Ball M R → Ball M R) (hf : IsPerturbationOfId M R f) :
    (∀ (r : Rad) (x y : Ball M R),
      M.inBall r (M.grp.add (f x).1 (M.grp.neg (f y).1)) ↔
      M.inBall r (M.grp.add x.1 (M.grp.neg y.1))) ∧
    (∀ x y : Ball M R, f x = f y → x = y) ∧
    (∀ y : Ball M R, ∃ x : Ball M R, f x = y) ∧
    (∀ W : Ball M R → Prop, BallOpen M R W ↔ BallOpen M R (fun x => W (f x))) := by
  have hisom : ∀ (r : Rad) (x y : Ball M R),
      M.inBall r (M.grp.add (f x).1 (M.grp.neg (f y).1)) ↔
      M.inBall r (M.grp.add x.1 (M.grp.neg y.1)) := by
    intro r x y
    -- Δ := (f x - x) - (f y - y)
    have hdecomp : M.grp.add (f x).1 (M.grp.neg (f y).1) =
        M.grp.add (M.grp.add x.1 (M.grp.neg y.1))
          (M.grp.add (M.grp.add (f x).1 (M.grp.neg x.1))
            (M.grp.neg (M.grp.add (f y).1 (M.grp.neg y.1)))) := by
      rw [ab_neg_add_dist, ab_neg_neg]
      rw [M.grp.add_comm (M.grp.neg (f y).1) y.1]
      rw [← M.grp.add_assoc (M.grp.add (f x).1 (M.grp.neg x.1)) y.1 (M.grp.neg (f y).1)]
      rw [← M.grp.add_assoc (M.grp.add x.1 (M.grp.neg y.1))]
      congr 1
      rw [M.grp.add_assoc x.1 (M.grp.neg y.1)]
      rw [M.grp.add_comm (M.grp.neg y.1), M.grp.add_assoc]
      rw [M.grp.add_neg, ab_add_zero]
      rw [M.grp.add_comm x.1, M.grp.add_assoc, ab_neg_add, ab_add_zero]
    constructor
    · intro hfx
      have hiter : ∀ k : Nat,
          M.inBall (S.join r (iterStep S k R)) (M.grp.add x.1 (M.grp.neg y.1)) := by
        intro k
        induction k with
        | zero =>
          exact M.inBall_mono _ (S.le_join_right r R) (M.inBall_add R x.1 (M.grp.neg y.1) x.2 (M.inBall_neg R y.1 y.2))
        | succ m ih =>
          have hΔ : M.inBall (S.step (S.join r (iterStep S m R)))
              (M.grp.add (M.grp.add (f x).1 (M.grp.neg x.1))
                (M.grp.neg (M.grp.add (f y).1 (M.grp.neg y.1)))) := hf.2 _ x y ih
          have hΔ' : M.inBall (S.join r (iterStep S (m + 1) R))
              (M.grp.add (M.grp.add (f x).1 (M.grp.neg x.1))
                (M.grp.neg (M.grp.add (f y).1 (M.grp.neg y.1)))) :=
            M.inBall_mono _ (S.step_join_le r (iterStep S m R)) hΔ
          have hfx' : M.inBall (S.join r (iterStep S (m + 1) R))
              (M.grp.add (f x).1 (M.grp.neg (f y).1)) :=
            M.inBall_mono _ (S.le_join_left r _) hfx
          have hxy_eq : M.grp.add x.1 (M.grp.neg y.1) =
              M.grp.add (M.grp.add (f x).1 (M.grp.neg (f y).1))
                (M.grp.neg (M.grp.add (M.grp.add (f x).1 (M.grp.neg x.1))
                  (M.grp.neg (M.grp.add (f y).1 (M.grp.neg y.1))))) := by
            rw [hdecomp, M.grp.add_assoc, M.grp.add_neg, ab_add_zero]
          rw [hxy_eq]
          exact M.inBall_add _ _ _ hfx' (M.inBall_neg _ _ hΔ')
      rcases S.shrinking R r with ⟨k, hk⟩
      exact M.inBall_mono _ (S.join_le (S.le_refl r) hk) (hiter k)
    · intro hxy
      rw [hdecomp]
      exact M.inBall_add r _ _ hxy (M.inBall_mono _ (S.step_le r) (hf.2 r x y hxy))
  have hinj : ∀ x y : Ball M R, f x = f y → x = y := by
    intro x y hxy
    apply Subtype.ext
    apply ab_sub_eq_zero M.grp
    apply M.separated
    intro r
    rw [← hisom r x y, hxy, M.grp.add_neg]
    exact M.inBall_zero r
  have hsurj : ∀ y : Ball M R, ∃ x : Ball M R, f x = y := by
    intro y
    let seq : Nat → Ball M R := fun n =>
      Nat.rec ⟨M.grp.zero, M.inBall_zero R⟩
        (fun _ acc =>
          ⟨M.grp.add acc.1 (M.grp.add y.1 (M.grp.neg (f acc).1)),
           M.inBall_add R acc.1 _ acc.2
             (M.inBall_add R y.1 _ y.2 (M.inBall_neg R _ (f acc).2))⟩)
        n
    have hstep_diff : ∀ n : Nat,
        M.grp.add (seq (n + 1)).1 (M.grp.neg (seq n).1) =
        M.grp.add y.1 (M.grp.neg (f (seq n)).1) := by
      intro n
      change M.grp.add (M.grp.add (seq n).1 (M.grp.add y.1 (M.grp.neg (f (seq n)).1)))
        (M.grp.neg (seq n).1) = _
      rw [M.grp.add_comm (seq n).1, M.grp.add_assoc, M.grp.add_neg, ab_add_zero]
    have hcauchy : ∀ n : Nat,
        M.inBall (iterStep S n R) (M.grp.add (seq (n + 1)).1 (M.grp.neg (seq n).1)) := by
      intro n
      induction n with
      | zero =>
        rw [hstep_diff 0]
        change M.inBall R (M.grp.add y.1 (M.grp.neg (f ⟨M.grp.zero, M.inBall_zero R⟩).1))
        rw [hf.1, ab_neg_zero, ab_add_zero]
        exact y.2
      | succ m ih =>
        rw [hstep_diff (m + 1)]
        have hrel : M.grp.add y.1 (M.grp.neg (f (seq (m + 1))).1) =
            M.grp.neg (M.grp.add
              (M.grp.add (f (seq (m + 1))).1 (M.grp.neg (seq (m + 1)).1))
              (M.grp.neg (M.grp.add (f (seq m)).1 (M.grp.neg (seq m).1)))) := by
          rw [ab_neg_add_dist, ab_neg_neg, ab_neg_sub]
          rw [M.grp.add_comm (M.grp.add (seq (m + 1)).1 (M.grp.neg (f (seq (m + 1))).1))]
          have hstepm := hstep_diff m
          have hsub : M.grp.add (M.grp.add (f (seq m)).1 (M.grp.neg (seq m).1))
              (M.grp.add (seq (m + 1)).1 (M.grp.neg (f (seq (m + 1))).1)) =
              M.grp.add (M.grp.add (f (seq m)).1 (M.grp.add (seq (m + 1)).1 (M.grp.neg (seq m).1)))
                (M.grp.neg (f (seq (m + 1))).1) := by
            rw [M.grp.add_assoc (f (seq m)).1 (M.grp.neg (seq m).1)]
            rw [← M.grp.add_assoc (M.grp.neg (seq m).1) (seq (m + 1)).1]
            rw [M.grp.add_comm (M.grp.neg (seq m).1) (seq (m + 1)).1]
            rw [← M.grp.add_assoc (f (seq m)).1]
          rw [hsub, hstepm]
          rw [M.grp.add_comm y.1 (M.grp.neg (f (seq m)).1), ← M.grp.add_assoc,
              M.grp.add_neg, M.grp.zero_add]
        rw [hrel]
        exact M.inBall_neg _ _ (hf.2 (iterStep S m R) (seq (m + 1)) (seq m) ih)
    rcases M.complete R (fun n => (seq n).1) hcauchy with ⟨lim, hlim⟩
    have hlimR : M.inBall R lim := by
      have h0 := hlim 0
      change M.inBall R (M.grp.add lim (M.grp.neg M.grp.zero)) at h0
      rw [ab_neg_zero, ab_add_zero] at h0
      exact h0
    let x : Ball M R := ⟨lim, hlimR⟩
    refine ⟨x, Subtype.ext (ab_sub_eq_zero M.grp (M.separated _ (fun ε => ?_)))⟩
    rcases S.shrinking R ε with ⟨k, hk⟩
    have h1 : M.inBall (iterStep S k R) (M.grp.add (f x).1 (M.grp.neg (f (seq k)).1)) :=
      (hisom _ x (seq k)).mpr (hlim k)
    have h2 : M.inBall (iterStep S k R) (M.grp.add y.1 (M.grp.neg (f (seq k)).1)) := by
      rw [← hstep_diff k]; exact hcauchy k
    have hdiff : M.grp.add (f x).1 (M.grp.neg y.1) =
        M.grp.add (M.grp.add (f x).1 (M.grp.neg (f (seq k)).1))
          (M.grp.neg (M.grp.add y.1 (M.grp.neg (f (seq k)).1))) :=
      (ab_sub_sub_cancel M.grp (f x).1 (f (seq k)).1 y.1).symm
    rw [hdiff]
    exact M.inBall_mono _ hk (M.inBall_add _ _ _ h1 (M.inBall_neg _ _ h2))
  refine ⟨hisom, hinj, hsurj, ?_⟩
  intro W
  constructor
  · intro hW x hx
    rcases hW (f x) hx with ⟨ε, hε⟩
    exact ⟨ε, fun y hy => hε (f y) ((hisom ε y x).mpr hy)⟩
  · intro hWf y hy
    rcases hsurj y with ⟨x, rfl⟩
    rcases hWf x hy with ⟨ε, hε⟩
    refine ⟨ε, fun z hz => ?_⟩
    rcases hsurj z with ⟨w, rfl⟩
    exact hε w ((hisom ε w x).mp hz)

/-! ### Part 2: Topological Abelian Groups -/

private lemma part2a (G : TopAbGroup) (H : G.grp.Carrier → Prop) (hH : IsSubgroup G.grp H) :
    G.IsOpen H ↔ ∃ V, G.IsOpen V ∧ V G.grp.zero ∧ ∀ x, V x → H x := by
  constructor
  · intro hopen
    exact ⟨H, hopen, hH.1, fun _ hx => hx⟩
  · rintro ⟨V, hVopen, hV0, hVH⟩
    have heq : H = fun x => ∃ U, (∃ h, H h ∧ U = fun y => V (G.grp.add (G.grp.neg h) y)) ∧ U x := by
      funext x
      apply propext
      constructor
      · intro hx
        refine ⟨fun y => V (G.grp.add (G.grp.neg x) y), ⟨x, hx, rfl⟩, ?_⟩
        dsimp only
        rw [ab_neg_add]
        exact hV0
      · rintro ⟨_, ⟨h, hh, rfl⟩, hVx⟩
        have h1 : H (G.grp.add (G.grp.neg h) x) := hVH _ hVx
        have h2 : H (G.grp.add h (G.grp.add (G.grp.neg h) x)) := hH.2.1 h _ hh h1
        rw [← G.grp.add_assoc, G.grp.add_neg, G.grp.zero_add] at h2
        exact h2
    rw [heq]
    apply G.isOpen_sUnion
    rintro _ ⟨h, _, rfl⟩
    exact G.isOpen_translate (G.grp.neg h) V hVopen

private lemma part2b (G : TopAbGroup) (H : G.grp.Carrier → Prop)
    (hH : IsSubgroup G.grp H) (hopen : G.IsOpen H) : IsClosed G H := by
  have heq : (fun x => ¬ H x) =
      fun x => ∃ U, (∃ g, ¬ H g ∧ U = fun y => H (G.grp.add (G.grp.neg g) y)) ∧ U x := by
    funext x
    apply propext
    constructor
    · intro hnx
      refine ⟨fun y => H (G.grp.add (G.grp.neg x) y), ⟨x, hnx, rfl⟩, ?_⟩
      dsimp only
      rw [ab_neg_add]
      exact hH.1
    · rintro ⟨_, ⟨g, hng, rfl⟩, hHx⟩ hx
      apply hng
      have h1 : H (G.grp.neg (G.grp.add (G.grp.neg g) x)) := hH.2.2 _ hHx
      have h2 : H (G.grp.add x (G.grp.neg (G.grp.add (G.grp.neg g) x))) := hH.2.1 _ _ hx h1
      rw [ab_neg_add_dist, ab_neg_neg, G.grp.add_comm g, ← G.grp.add_assoc,
          G.grp.add_neg, G.grp.zero_add] at h2
      exact h2
  dsimp only [IsClosed]
  rw [heq]
  apply G.isOpen_sUnion
  rintro _ ⟨g, _, rfl⟩
  exact G.isOpen_translate (G.grp.neg g) H hopen

private lemma part2c (A J : TopAbGroup) (ι : A.grp.Carrier → J.grp.Carrier)
    (J0 : J.grp.Carrier → Prop) (hι : IsContinuousHom A J ι)
    (hJ0 : IsSubgroup J.grp J0) (hJ0open : J.IsOpen J0) :
    IsSubgroup A.grp (fun a => J0 (ι a)) ∧
    A.IsOpen (fun a => J0 (ι a)) ∧
    IsClosed A (fun a => J0 (ι a)) := by
  have hι0 : ι A.grp.zero = J.grp.zero := by
    apply ab_add_left_cancel J.grp (a := ι A.grp.zero)
    rw [← hι.1, A.grp.zero_add, ab_add_zero]
  have hιneg : ∀ x, ι (A.grp.neg x) = J.grp.neg (ι x) := by
    intro x
    apply ab_add_left_cancel J.grp (a := ι x)
    rw [← hι.1, A.grp.add_neg, hι0, J.grp.add_neg]
  have hsub : IsSubgroup A.grp (fun a => J0 (ι a)) :=
    ⟨by dsimp only; rw [hι0]; exact hJ0.1,
     fun x y hx hy => by dsimp only; rw [hι.1]; exact hJ0.2.1 _ _ hx hy,
     fun x hx => by dsimp only; rw [hιneg]; exact hJ0.2.2 _ hx⟩
  have hopen : A.IsOpen (fun a => J0 (ι a)) := hι.2 J0 hJ0open
  exact ⟨hsub, hopen, part2b A _ hsub hopen⟩

/-! ### Part 3: Mattuck's Open Subgroup Theorem without Local Compactness -/

private lemma part3 (G : TopAbGroup) (Rad : Type) (S : UltraScale Rad)
    (M : CompleteUltraGroup S) (R r : Rad) (hrR : S.le r R)
    (chart : LocalUltraChart G S M R)
    (hA0 : IsSubgroup G.grp (fun g => ∃ hg : chart.U g, M.inBall r (chart.toBall g hg).1)) :
    let A0 : G.grp.Carrier → Prop := fun g => ∃ hg : chart.U g, M.inBall r (chart.toBall g hg).1
    (G.IsOpen A0 ∧ IsClosed G A0) ∧
    (∀ (ψ : Ball M r → G.grp.Carrier)
      (hψ_mem : ∀ x, A0 (ψ x))
      (_hψ_hom : ∀ x y : Ball M r,
        ψ ⟨M.grp.add x.1 y.1, M.inBall_add r x.1 y.1 x.2 y.2⟩ =
        G.grp.add (ψ x) (ψ y)),
      IsPerturbationOfId M r
        (fun x => ⟨(chart.toBall (ψ x) (hψ_mem x).1).1, (hψ_mem x).2⟩) →
      (∀ x y : Ball M r, ψ x = ψ y → x = y) ∧
      (∀ g : G.grp.Carrier, A0 g → ∃ x : Ball M r, ψ x = g) ∧
      (∀ V : G.grp.Carrier → Prop, G.IsOpen V → BallOpen M r (fun x => V (ψ x))) ∧
      (∀ W : Ball M r → Prop, BallOpen M r W →
        G.IsOpen (fun g => ∃ x : Ball M r, ψ x = g ∧ W x))) := by
  intro A0
  have hBr_open : BallOpen M R (fun x => M.inBall r x.1) := by
    intro x hx
    refine ⟨r, fun y hy => ?_⟩
    dsimp only
    have hy_eq : y.1 = M.grp.add (M.grp.add y.1 (M.grp.neg x.1)) x.1 :=
      (ab_sub_add_cancel M.grp y.1 x.1).symm
    rw [hy_eq]
    exact M.inBall_add r _ _ hy hx
  have hA0_open : G.IsOpen A0 := chart.cont_toBall _ hBr_open
  have hA0_closed : IsClosed G A0 := part2b G A0 hA0 hA0_open
  refine ⟨⟨hA0_open, hA0_closed⟩, ?_⟩
  intro ψ hψ_mem _hψ_hom hf
  let f : Ball M r → Ball M r :=
    fun x => ⟨(chart.toBall (ψ x) (hψ_mem x).1).1, (hψ_mem x).2⟩
  rcases part1 S M r f hf with ⟨_, hf_inj, hf_surj, hf_homeo⟩
  have hinj : ∀ x y : Ball M r, ψ x = ψ y → x = y := by
    intro x y hxy
    apply hf_inj
    apply Subtype.ext
    change (chart.toBall (ψ x) (hψ_mem x).1).1 = (chart.toBall (ψ y) (hψ_mem y).1).1
    have hball : chart.toBall (ψ x) (hψ_mem x).1 = chart.toBall (ψ y) (hψ_mem y).1 :=
      congrArg (fun p : {g // chart.U g} => chart.toBall p.1 p.2)
        (Subtype.ext hxy : (⟨ψ x, (hψ_mem x).1⟩ : {g // chart.U g}) = ⟨ψ y, (hψ_mem y).1⟩)
    exact congrArg Subtype.val hball
  have hsurj : ∀ g : G.grp.Carrier, A0 g → ∃ x : Ball M r, ψ x = g := by
    rintro g ⟨hg, hgr⟩
    rcases hf_surj ⟨(chart.toBall g hg).1, hgr⟩ with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    have hball : chart.toBall (ψ x) (hψ_mem x).1 = chart.toBall g hg :=
      Subtype.ext (congrArg (fun z : Ball M r => z.1) hx)
    have hof := congrArg chart.ofBall hball
    rw [chart.left_inv, chart.left_inv] at hof
    exact hof
  refine ⟨hinj, hsurj, ?_, ?_⟩
  · intro V hV
    have hVballR : BallOpen M R (fun z => V (chart.ofBall z)) := chart.cont_ofBall V hV
    have hVballr : BallOpen M r (fun y => V (chart.ofBall ⟨y.1, M.inBall_mono _ hrR y.2⟩)) := by
      intro y hy
      rcases hVballR ⟨y.1, M.inBall_mono _ hrR y.2⟩ hy with ⟨ε, hε⟩
      exact ⟨ε, fun z hz => hε ⟨z.1, M.inBall_mono _ hrR z.2⟩ hz⟩
    have hVf : BallOpen M r (fun x => V (chart.ofBall ⟨(f x).1, M.inBall_mono _ hrR (f x).2⟩)) :=
      (hf_homeo _).mp hVballr
    have heq : (fun x => V (ψ x)) =
        (fun x => V (chart.ofBall ⟨(f x).1, M.inBall_mono _ hrR (f x).2⟩)) := by
      funext x
      have h1 : (⟨(f x).1, M.inBall_mono _ hrR (f x).2⟩ : Ball M R) =
          chart.toBall (ψ x) (hψ_mem x).1 := rfl
      rw [h1, chart.left_inv]
    rw [heq]
    exact hVf
  · intro W hW
    let W' : Ball M r → Prop := fun y => ∃ x : Ball M r, f x = y ∧ W x
    have hW'_open : BallOpen M r W' := by
      rw [hf_homeo W']
      have heq : (fun x => W' (f x)) = W := by
        funext x
        apply propext
        constructor
        · rintro ⟨x', hx', hWx'⟩
          rw [hf_inj _ _ hx'] at hWx'
          exact hWx'
        · intro hWx
          exact ⟨x, rfl, hWx⟩
      rw [heq]
      exact hW
    let Wext : Ball M R → Prop := fun z => ∃ hz : M.inBall r z.1, W' ⟨z.1, hz⟩
    have hWext_open : BallOpen M R Wext := by
      rintro z ⟨hz, hWz⟩
      rcases hW'_open ⟨z.1, hz⟩ hWz with ⟨ε, hε⟩
      rcases exists_le_both S r ε with ⟨δ, hδr, hδε⟩
      refine ⟨δ, fun w hw => ?_⟩
      have hwr : M.inBall r w.1 := by
        have hw_eq : w.1 = M.grp.add (M.grp.add w.1 (M.grp.neg z.1)) z.1 :=
          (ab_sub_add_cancel M.grp w.1 z.1).symm
        rw [hw_eq]
        exact M.inBall_add r _ _ (M.inBall_mono _ hδr hw) hz
      exact ⟨hwr, hε ⟨w.1, hwr⟩ (M.inBall_mono _ hδε hw)⟩
    have hopen := chart.cont_toBall Wext hWext_open
    have heq : (fun g => ∃ x : Ball M r, ψ x = g ∧ W x) =
        (fun g => ∃ hg : chart.U g, Wext (chart.toBall g hg)) := by
      funext g
      apply propext
      constructor
      · rintro ⟨x, rfl, hWx⟩
        exact ⟨(hψ_mem x).1, (hψ_mem x).2, x, rfl, hWx⟩
      · rintro ⟨hg, hgr, x, hfx, hWx⟩
        refine ⟨x, ?_, hWx⟩
        have hball : chart.toBall (ψ x) (hψ_mem x).1 = chart.toBall g hg :=
          Subtype.ext (congrArg (fun z : Ball M r => z.1) hfx)
        have hof := congrArg chart.ofBall hball
        rw [chart.left_inv, chart.left_inv] at hof
        exact hof
    rw [heq]
    exact hopen

/-! ### Part 4: Concrete Non-Locally-Compact Complete Ultrametric Witness -/

private lemma intSum_zero (m : Nat) (term : Nat → Int) (h : ∀ i, i ≤ m → term i = 0) :
    intSum term m = 0 := by
  induction m with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ k ih =>
    simp only [intSum, ih (fun i hi => h i (Nat.le_succ_of_le hi)),
      h (k + 1) (Nat.le_refl _), Int.add_zero]

private lemma intSum_congr (m : Nat) (t1 t2 : Nat → Int) (h : ∀ i, i ≤ m → t1 i = t2 i) :
    intSum t1 m = intSum t2 m := by
  induction m with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ k ih =>
    simp only [intSum, ih (fun i hi => h i (Nat.le_succ_of_le hi)), h (k + 1) (Nat.le_refl _)]

private lemma list_max_bound (L : List Int) : ∃ M : Int, ∀ a, a ∈ L → a ≤ M := by
  induction L with
  | nil => exact ⟨0, fun _ h => nomatch h⟩
  | cons hd tl ih =>
    rcases ih with ⟨M, hM⟩
    refine ⟨if hd ≤ M then M else hd, fun a ha => ?_⟩
    cases ha with
    | head =>
      by_cases h : hd ≤ M
      · simp [h]
      · simp [h]
    | tail _ hmem =>
      have h1 := hM a hmem
      by_cases h : hd ≤ M
      · simp [h, h1]
      · simp [h]; omega

private lemma part4 :
    (∀ (r : Nat),
      (∀ k : Int, BallOpen psUltraGroup r (fun x => x.1 r = k)) ∧
      (∀ k : Int, ∃ x : Ball psUltraGroup r, x.1 r = k) ∧
      (∀ k1 k2 : Int, k1 ≠ k2 → ∀ x : Ball psUltraGroup r, ¬ (x.1 r = k1 ∧ x.1 r = k2)) ∧
      (¬ ∃ L : List Int, ∀ x : Ball psUltraGroup r, ∃ k, k ∈ L ∧ x.1 r = k)) ∧
    IsPerturbationOfId psUltraGroup 1 psQuadPerturb ∧
    (∃ x y : Ball psUltraGroup 1,
      (psQuadPerturb ⟨psAbGroup.add x.1 y.1, psUltraGroup.inBall_add 1 x.1 y.1 x.2 y.2⟩).1 ≠
      psAbGroup.add (psQuadPerturb x).1 (psQuadPerturb y).1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r
    have hex : ∀ k : Int, ∃ x : Ball psUltraGroup r, x.1 r = k := fun k =>
      ⟨⟨fun m => if m = r then k else 0, fun m hm => by
        have hne : m ≠ r := Nat.ne_of_lt hm
        simp [hne]⟩, by simp⟩
    refine ⟨?_, hex, fun k1 k2 hne x ⟨h1, h2⟩ => hne (h1.symm.trans h2), ?_⟩
    · intro k x hx
      refine ⟨r + 1, fun y hy => ?_⟩
      have h0 : y.1 r + -(x.1 r) = 0 := hy r (Nat.lt_succ_self r)
      omega
    · rintro ⟨L, hL⟩
      rcases list_max_bound L with ⟨M, hM⟩
      rcases hex (M + 1) with ⟨x, hx⟩
      rcases hL x with ⟨k, hkL, hxk⟩
      have hle := hM k hkL
      omega
  · constructor
    · funext n
      change 0 + intSum (fun _ => (0 : Int) * 0) n = 0
      rw [intSum_zero n (fun _ => (0 : Int) * 0) (fun _ _ => rfl)]
      rfl
    · intro r x y hxy n hn
      change n < r + 1 at hn
      -- Simplify ((x + x^2) - x) - ((y + y^2) - y) = x^2 - y^2 at degree n < r + 1
      change (x.1 n + psMul x.1 x.1 n + -(x.1 n)) +
             -((y.1 n + psMul y.1 y.1 n + -(y.1 n))) = 0
      have hsimp : ∀ a b : Int, a + b + -a = b := fun a b => by omega
      rw [hsimp, hsimp]
      have hmul_eq : psMul x.1 x.1 n = psMul y.1 y.1 n := by
        apply intSum_congr
        intro i hi
        by_cases hi0 : i = 0
        · subst hi0
          rw [x.2 0 Nat.zero_lt_one, y.2 0 Nat.zero_lt_one]
          simp
        · by_cases hni0 : n - i = 0
          · rw [hni0, x.2 0 Nat.zero_lt_one, y.2 0 Nat.zero_lt_one]
            simp
          · have hir : i < r := by omega
            have hnir : n - i < r := by omega
            have hxi : x.1 i = y.1 i := by
              have h0 : x.1 i + -(y.1 i) = 0 := hxy i hir
              omega
            have hxni : x.1 (n - i) = y.1 (n - i) := by
              have h0 : x.1 (n - i) + -(y.1 (n - i)) = 0 := hxy (n - i) hnir
              omega
            rw [hxi, hxni]
      rw [hmul_eq, Int.add_right_neg]
  · let t : Ball psUltraGroup 1 :=
      ⟨fun k => if k = 1 then 1 else 0, fun k hk => by
        have hk0 : k = 0 := by omega
        subst hk0; rfl⟩
    refine ⟨t, t, ?_⟩
    intro heq
    have h2 := congrFun heq 2
    exact absurd h2 (by decide)

end OMA.S_mo_470684

theorem OMA.solution : type_of% @OMA.S_mo_470684.main :=
  ⟨fun _ S M R f hf => OMA.S_mo_470684.part1 S M R f hf,
   ⟨OMA.S_mo_470684.part2a, OMA.S_mo_470684.part2b, OMA.S_mo_470684.part2c⟩,
   OMA.S_mo_470684.part3,
   OMA.S_mo_470684.part4⟩
