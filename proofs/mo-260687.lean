import OMAStatements.S_mo_260687

namespace OMA_mo_260687_Proof

open OMA.S_mo_260687

/-! ### Basic Abelian Group & Ring Helpers -/

private theorem ab_add_zero (A : AbGrp) (a : A.Carrier) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

private theorem ab_add_right_neg (A : AbGrp) (a : A.Carrier) : A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private theorem ab_neg_zero (A : AbGrp) : A.neg A.zero = A.zero := by
  have h := A.add_left_neg A.zero
  rw [ab_add_zero] at h
  exact h

private theorem ab_neg_neg (A : AbGrp) (a : A.Carrier) : A.neg (A.neg a) = a := by
  have h := A.add_left_neg (A.neg a)
  have h2 := congrArg (fun t => A.add t a) h
  rw [A.add_assoc, A.add_left_neg, ab_add_zero, A.zero_add] at h2
  exact h2

private theorem ab_neg_add (A : AbGrp) (a b : A.Carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  have h : A.add (A.add (A.neg a) (A.neg b)) (A.add a b) = A.zero := by
    rw [A.add_assoc, ← A.add_assoc (A.neg b) a b, A.add_comm (A.neg b) a,
      A.add_assoc a (A.neg b) b, A.add_left_neg, ab_add_zero, A.add_left_neg]
  have h2 := congrArg (fun t => A.add t (A.neg (A.add a b))) h
  rw [A.add_assoc, ab_add_right_neg, ab_add_zero, A.zero_add] at h2
  exact h2.symm

private theorem ab_hom_zero {A B : AbGrp} (f : AbHom A B) : f.toFun A.zero = B.zero := by
  have h : B.add (f.toFun A.zero) (f.toFun A.zero) = B.add (f.toFun A.zero) B.zero := by
    rw [← f.map_add, A.zero_add, ab_add_zero]
  have h2 := congrArg (fun t => B.add (B.neg (f.toFun A.zero)) t) h
  rw [← B.add_assoc, ← B.add_assoc, B.add_left_neg, B.zero_add, B.zero_add] at h2
  exact h2

private theorem ab_hom_neg {A B : AbGrp} (f : AbHom A B) (a : A.Carrier) :
    f.toFun (A.neg a) = B.neg (f.toFun a) := by
  have h : B.add (f.toFun (A.neg a)) (f.toFun a) = B.zero := by
    rw [← f.map_add, A.add_left_neg, ab_hom_zero]
  have h2 := congrArg (fun t => B.add t (B.neg (f.toFun a))) h
  rw [B.add_assoc, ab_add_right_neg, ab_add_zero, B.zero_add] at h2
  exact h2

/-! ### Part 1 & Part 2: Abstract Cohomological Delta-Functor Vanishing -/

private theorem part1 (T : CohomTheory) (Q : DegreeOneClass T)
    (F1 : T.Obj) (hF1 : Q.IsMember F1) : IsTrivialAb (T.H 1 F1) := by
  obtain ⟨F2, F3, s, hH1⟩ := Q.embed F1 hF1
  intro x
  have h0 : (T.mapF s 1).toFun x = (T.H 1 F2).zero := hH1 _
  obtain ⟨z, hz⟩ := (T.exact_at_F1 s 0 x).mp h0
  obtain ⟨y, hy⟩ := (Q.exactSections s hF1).2.2 z
  rw [← hz, ← hy]
  exact (T.exact_at_F3 s 0 ((T.mapG s 0).toFun y)).mpr ⟨y, rfl⟩

private theorem part2 (T : CohomTheory) (Q : AcyclicResolutionClass T) :
    ∀ (i : Nat) (F1 : T.Obj), Q.IsMember F1 → IsTrivialAb (T.H (i + 1) F1)
  | 0, F1, hF1 => by
    obtain ⟨F2, F3, hF2, hF3, s, hH⟩ := Q.embed F1 hF1
    intro x
    have h0 : (T.mapF s 1).toFun x = (T.H 1 F2).zero := hH 0 _
    obtain ⟨z, hz⟩ := (T.exact_at_F1 s 0 x).mp h0
    obtain ⟨y, hy⟩ := (Q.exactSections s hF1 hF2 hF3).2.2 z
    rw [← hz, ← hy]
    exact (T.exact_at_F3 s 0 ((T.mapG s 0).toFun y)).mpr ⟨y, rfl⟩
  | k + 1, F1, hF1 => by
    obtain ⟨F2, F3, _, hF3, s, hH⟩ := Q.embed F1 hF1
    intro x
    have h0 : (T.mapF s (k + 2)).toFun x = (T.H (k + 2) F2).zero := hH (k + 1) _
    obtain ⟨z, hz⟩ := (T.exact_at_F1 s (k + 1) x).mp h0
    have hz0 : z = (T.H (k + 1) F3).zero := part2 T Q k F3 hF3 z
    rw [← hz, hz0]
    exact ab_hom_zero (T.delta s (k + 1))

/-! ### Part 3: Concrete Counterexample in `rep_{F_2}(0 -> 1 -> 2 / beta*alpha)` -/

/-- Every injective `F_2`-linear map `f : F2Vec m -> F2Vec n` has a left inverse `g : F2Vec n -> F2Vec m`. -/
private theorem f2vec_left_inv_of_inj :
    ∀ (m n : Nat) (f : AbHom (F2Vec m) (F2Vec n)),
      (∀ x, f.toFun x = (F2Vec n).zero → x = (F2Vec m).zero) →
      ∃ g : AbHom (F2Vec n) (F2Vec m), ∀ x, g.toFun (f.toFun x) = x
  | 0, n, _, _ =>
    ⟨{ toFun := fun _ i => Fin.elim0 i, map_add := fun _ _ => funext fun i => Fin.elim0 i },
     fun x => funext fun i => Fin.elim0 i⟩
  | m + 1, n, f, hinj => by
    -- Basis vector `e0 : F2Vec (m + 1)`
    let e0 : (F2Vec (m + 1)).Carrier := fun i => decide (i.val = 0)
    have he0_ne : e0 ≠ (F2Vec (m + 1)).zero := by
      intro h
      have h0 := congrFun h ⟨0, Nat.zero_lt_succ m⟩
      exact Bool.noConfusion h0
    have hfe0_ne : f.toFun e0 ≠ (F2Vec n).zero := fun h => he0_ne (hinj e0 h)
    -- Find coordinate `k : Fin n` where `f e0 k = true`
    have hex_k : ∃ k : Fin n, f.toFun e0 k = true := by
      apply Classical.byContradiction
      intro h
      apply hfe0_ne
      funext k
      cases hk : f.toFun e0 k with
      | false => rfl
      | true => exact False.elim (h ⟨k, hk⟩)
    obtain ⟨k0, hk0⟩ := hex_k
    -- Project out `e0`: define `f' : F2Vec m -> F2Vec n` by `f'(x) = f(0::x) + (f(0::x) k0) • f(e0)`
    let emb : (F2Vec m).Carrier → (F2Vec (m + 1)).Carrier := fun x i =>
      if h : i.val = 0 then false else x ⟨i.val - 1, by omega⟩
    let proj : (F2Vec n).Carrier → (F2Vec n).Carrier := fun v j =>
      if v k0 then xor (v j) (f.toFun e0 j) else v j
    have hproj_add : ∀ u v, proj ((F2Vec n).add u v) = (F2Vec n).add (proj u) (proj v) := by
      have hbool : ∀ a b c d e : Bool,
          (if xor a b then xor (xor c d) e else xor c d) =
          xor (if a then xor c e else c) (if b then xor d e else d) := by decide
      intro u v; funext j; exact hbool (u k0) (v k0) (u j) (v j) (f.toFun e0 j)
    have hproj_e0 : proj (f.toFun e0) = (F2Vec n).zero := by
      funext j; dsimp only [proj, F2Vec]; rw [hk0]; cases f.toFun e0 j <;> rfl
    have hproj_k0 : ∀ v, proj v k0 = false := by
      intro v; dsimp only [proj]; rw [hk0]; cases v k0 <;> rfl
    let f' : AbHom (F2Vec m) (F2Vec n) := {
      toFun := fun x => proj (f.toFun (emb x))
      map_add := fun x y => by
        have hemb : emb ((F2Vec m).add x y) = (F2Vec (m + 1)).add (emb x) (emb y) := by
          funext i; dsimp only [emb, F2Vec]; split <;> rfl
        rw [hemb, f.map_add, hproj_add]
    }
    have hf'_inj : ∀ x, f'.toFun x = (F2Vec n).zero → x = (F2Vec m).zero := by
      intro x hx
      have hsum : f.toFun (if f.toFun (emb x) k0 then (F2Vec (m + 1)).add (emb x) e0 else emb x) =
          (F2Vec n).zero := by
        cases hc : f.toFun (emb x) k0 with
        | false =>
          dsimp only [f', proj] at hx; rw [hc] at hx; exact hx
        | true =>
          dsimp only [f', proj] at hx; rw [hc] at hx
          rw [if_pos rfl, f.map_add]; exact hx
      have h0 := hinj _ hsum
      cases hc : f.toFun (emb x) k0 with
      | false =>
        rw [if_neg (by rw [hc]; decide)] at h0
        funext i
        have hi := congrFun h0 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
        dsimp only [emb, F2Vec] at hi ⊢
        exact hi
      | true =>
        rw [if_pos hc] at h0
        have h00 := congrFun h0 ⟨0, Nat.zero_lt_succ m⟩
        dsimp only [emb, e0, F2Vec] at h00
        exact Bool.noConfusion h00
    obtain ⟨g', hg'⟩ := f2vec_left_inv_of_inj m n f' hf'_inj
    let g : AbHom (F2Vec n) (F2Vec (m + 1)) := {
      toFun := fun v i =>
        if h : i.val = 0 then xor (v k0) (f.toFun (emb (g'.toFun (proj v))) k0)
        else g'.toFun (proj v) ⟨i.val - 1, by omega⟩
      map_add := fun u v => by
        funext i
        by_cases hi : i.val = 0
        · change (if h : i.val = 0 then xor (((F2Vec n).add u v) k0) (f.toFun (emb (g'.toFun (proj ((F2Vec n).add u v)))) k0)
            else g'.toFun (proj ((F2Vec n).add u v)) ⟨i.val - 1, by omega⟩) =
            xor (if h : i.val = 0 then xor (u k0) (f.toFun (emb (g'.toFun (proj u))) k0) else g'.toFun (proj u) ⟨i.val - 1, by omega⟩)
              (if h : i.val = 0 then xor (v k0) (f.toFun (emb (g'.toFun (proj v))) k0) else g'.toFun (proj v) ⟨i.val - 1, by omega⟩)
          rw [dif_pos hi, dif_pos hi, dif_pos hi]
          have hemb : emb ((F2Vec m).add (g'.toFun (proj u)) (g'.toFun (proj v))) =
              (F2Vec (m + 1)).add (emb (g'.toFun (proj u))) (emb (g'.toFun (proj v))) := by
            funext j; dsimp only [emb, F2Vec]; split <;> rfl
          rw [hproj_add, g'.map_add, hemb, f.map_add]
          dsimp only [F2Vec]
          cases u k0 <;> cases v k0 <;> cases f.toFun (emb (g'.toFun (proj u))) k0 <;>
            cases f.toFun (emb (g'.toFun (proj v))) k0 <;> rfl
        · change (if h : i.val = 0 then xor (((F2Vec n).add u v) k0) (f.toFun (emb (g'.toFun (proj ((F2Vec n).add u v)))) k0)
            else g'.toFun (proj ((F2Vec n).add u v)) ⟨i.val - 1, by omega⟩) =
            xor (if h : i.val = 0 then xor (u k0) (f.toFun (emb (g'.toFun (proj u))) k0) else g'.toFun (proj u) ⟨i.val - 1, by omega⟩)
              (if h : i.val = 0 then xor (v k0) (f.toFun (emb (g'.toFun (proj v))) k0) else g'.toFun (proj v) ⟨i.val - 1, by omega⟩)
          rw [dif_neg hi, dif_neg hi, dif_neg hi, hproj_add, g'.map_add]; rfl
    }
    refine ⟨g, fun x => ?_⟩
    let xt : (F2Vec m).Carrier := fun i => x ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    have hx_dec : x = if x ⟨0, Nat.zero_lt_succ m⟩ then (F2Vec (m + 1)).add e0 (emb xt) else emb xt := by
      funext i; dsimp only [e0, emb, xt, F2Vec]
      cases h0 : x ⟨0, Nat.zero_lt_succ m⟩ with
      | false =>
        rw [if_neg (by decide)]
        by_cases hi : i.val = 0
        · rw [dif_pos hi]; have : i = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hi; rw [this, h0]
        · rw [dif_neg hi]; congr 1; apply Fin.ext; dsimp only; omega
      | true =>
        rw [if_pos rfl]
        by_cases hi : i.val = 0
        · rw [dif_pos hi]; have : i = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hi; rw [this, h0]; simp
        · rw [dif_neg hi]; simp [hi]; congr 1; apply Fin.ext; dsimp only; omega
    have hproj_fx : proj (f.toFun x) = f'.toFun xt := by
      conv => lhs; rw [hx_dec]
      cases x ⟨0, Nat.zero_lt_succ m⟩ with
      | false => rw [if_neg (by decide)]
      | true => rw [if_pos rfl, f.map_add, hproj_add, hproj_e0, (F2Vec n).zero_add]
    have hfx_k0 : f.toFun x k0 = xor (x ⟨0, Nat.zero_lt_succ m⟩) (f.toFun (emb xt) k0) := by
      conv => lhs; rw [hx_dec]
      cases x ⟨0, Nat.zero_lt_succ m⟩ with
      | false => rw [if_neg (by decide)]; cases f.toFun (emb xt) k0 <;> rfl
      | true => rw [if_pos rfl, f.map_add]; dsimp only [F2Vec]; rw [hk0]
    funext i
    dsimp only [g]
    by_cases hi : i.val = 0
    · rw [dif_pos hi, hproj_fx, hg' xt, hfx_k0]
      have hi0 : i = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hi
      rw [hi0]
      cases x ⟨0, Nat.zero_lt_succ m⟩ <;> cases f.toFun (emb xt) k0 <;> rfl
    · rw [dif_neg hi, hproj_fx, hg' xt]
      dsimp only [xt]
      congr 1; apply Fin.ext; dsimp only; omega

private theorem f2vec_extend_of_inj {m n k : Nat} (i : AbHom (F2Vec m) (F2Vec n))
    (hinj : ∀ x, i.toFun x = (F2Vec n).zero → x = (F2Vec m).zero)
    (phi : AbHom (F2Vec m) (F2Vec k)) :
    ∃ ext : AbHom (F2Vec n) (F2Vec k), ∀ x, ext.toFun (i.toFun x) = phi.toFun x := by
  obtain ⟨g, hg⟩ := f2vec_left_inv_of_inj m n i hinj
  exact ⟨{ toFun := fun v => phi.toFun (g.toFun v),
           map_add := fun u v => by rw [g.map_add, phi.map_add] },
         fun x => by dsimp only; rw [hg x]⟩

private def fin_elim_zero {n : Nat} (hn : n = 0) (j : Fin n) {α : Sort _} : α :=
  False.elim (Nat.not_lt_zero j.val (hn ▸ j.isLt))

private theorem part3_Q_inj (F : RepA3) (hF : IsInQ F) : IsInjectiveInQ F := by
  refine ⟨hF, fun U V hU hV i hi phi => ?_⟩
  rcases hF with ⟨hF0, hF1⟩
  rcases hU with ⟨hU0, hU1⟩
  rcases hV with ⟨hV0, hV1⟩
  obtain ⟨ext2, hext2⟩ := f2vec_extend_of_inj i.f2 hi.2.2 phi.f2
  refine ⟨{
    f0 := { toFun := fun _ j => fin_elim_zero hF0 j, map_add := fun _ _ => funext fun j => fin_elim_zero hF0 j }
    f1 := { toFun := fun _ j => fin_elim_zero hF1 j, map_add := fun _ _ => funext fun j => fin_elim_zero hF1 j }
    f2 := ext2
    comm01 := fun _ => funext fun j => fin_elim_zero hF1 j
    comm12 := fun y => by
      have hy : y = (F2Vec V.d1).zero := funext fun j => fin_elim_zero hV1 j
      rw [hy, ab_hom_zero V.beta, ab_hom_zero ext2]
      funext j
      have h0 : F.beta.toFun (F2Vec F.d1).zero = (F2Vec F.d2).zero := ab_hom_zero F.beta
      have h1 : (fun k : Fin F.d1 => fin_elim_zero hF1 k : (F2Vec F.d1).Carrier) = (F2Vec F.d1).zero :=
        funext fun k => fin_elim_zero hF1 k
      dsimp only
      rw [h1, h0]
  }, fun x => funext fun j => fin_elim_zero hF0 j, fun y => funext fun j => fin_elim_zero hF1 j, hext2⟩

private theorem part3_gamma_exact {F1 F2 F3 : RepA3} (i : RepA3Hom F1 F2) (p : RepA3Hom F2 F3)
    (hses : RepA3SES i p) (hF1 : IsInQ F1) : IsShortExact (gammaMap i) (gammaMap p) := by
  rcases hF1 with ⟨hF0, hF1'⟩
  have hp0_inj : ∀ x, p.f0.toFun x = (F2Vec F3.d0).zero → x = (F2Vec F2.d0).zero := by
    intro x hx
    obtain ⟨u, hu⟩ := (hses.1.2.1 x).mp hx
    have hu0 : u = (F2Vec F1.d0).zero := funext fun j => fin_elim_zero hF0 j
    rw [← hu, hu0, ab_hom_zero]
  have hp1_inj : ∀ y, p.f1.toFun y = (F2Vec F3.d1).zero → y = (F2Vec F2.d1).zero := by
    intro y hy
    obtain ⟨u, hu⟩ := (hses.2.1.2.1 y).mp hy
    have hu0 : u = (F2Vec F1.d1).zero := funext fun j => fin_elim_zero hF1' j
    rw [← hu, hu0, ab_hom_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro x _
    apply Subtype.ext; funext j; exact fin_elim_zero hF0 j
  · intro y
    constructor
    · intro hy
      have hy0 : y.val = (F2Vec F2.d0).zero := hp0_inj y.val (congrArg Subtype.val hy)
      refine ⟨(gammaObj F1).zero, Subtype.ext ?_⟩
      rw [hy0]; exact ab_hom_zero i.f0
    · rintro ⟨x, rfl⟩
      have hx0 : x = (gammaObj F1).zero := Subtype.ext (funext fun j => fin_elim_zero hF0 j)
      rw [hx0, ab_hom_zero, ab_hom_zero]
  · intro z
    obtain ⟨y, hy⟩ := hses.1.2.2 z.val
    have hya : F2.alpha.toFun y = (F2Vec F2.d1).zero := by
      apply hp1_inj
      rw [p.comm01, hy, z.property]
    exact ⟨⟨y, hya⟩, Subtype.ext hy⟩

/-! ### Part 3: Concrete `I0, I1, I2` and Injective Resolutions -/

private def injI0 : RepA3 where
  d0 := 1
  d1 := 0
  d2 := 0
  alpha := { toFun := fun _ i => Fin.elim0 i, map_add := fun _ _ => funext fun i => Fin.elim0 i }
  beta := { toFun := fun _ i => Fin.elim0 i, map_add := fun _ _ => funext fun i => Fin.elim0 i }
  comp_zero _ := funext fun i => Fin.elim0 i

private def injI1 : RepA3 where
  d0 := 1
  d1 := 1
  d2 := 0
  alpha := { toFun := fun x => x, map_add := fun _ _ => rfl }
  beta := { toFun := fun _ i => Fin.elim0 i, map_add := fun _ _ => funext fun i => Fin.elim0 i }
  comp_zero _ := funext fun i => Fin.elim0 i

private def injI2 : RepA3 where
  d0 := 0
  d1 := 1
  d2 := 1
  alpha := { toFun := fun _ _ => false, map_add := fun _ _ => rfl }
  beta := { toFun := fun y => y, map_add := fun _ _ => rfl }
  comp_zero _ := rfl

private theorem injI0_inj : IsInjectiveRepA3 injI0 := by
  intro U V i hi phi
  obtain ⟨ext0, hext0⟩ := f2vec_extend_of_inj i.f0 hi.1 phi.f0
  refine ⟨{
    f0 := ext0
    f1 := { toFun := fun _ j => Fin.elim0 j, map_add := fun _ _ => funext fun j => Fin.elim0 j }
    f2 := { toFun := fun _ j => Fin.elim0 j, map_add := fun _ _ => funext fun j => Fin.elim0 j }
    comm01 := fun _ => funext fun j => Fin.elim0 j
    comm12 := fun _ => funext fun j => Fin.elim0 j
  }, hext0, fun _ => funext fun j => Fin.elim0 j, fun _ => funext fun j => Fin.elim0 j⟩

private theorem injI1_inj : IsInjectiveRepA3 injI1 := by
  intro U V i hi phi
  obtain ⟨ext1, hext1⟩ := f2vec_extend_of_inj i.f1 hi.2.1 phi.f1
  refine ⟨{
    f0 := { toFun := fun x => ext1.toFun (V.alpha.toFun x),
            map_add := fun x y => by rw [V.alpha.map_add, ext1.map_add]; rfl }
    f1 := ext1
    f2 := { toFun := fun _ j => Fin.elim0 j, map_add := fun _ _ => funext fun j => Fin.elim0 j }
    comm01 := fun _ => rfl
    comm12 := fun _ => funext fun j => Fin.elim0 j
  }, fun x => by dsimp only; rw [← i.comm01, hext1, phi.comm01]; rfl,
     hext1, fun _ => funext fun j => Fin.elim0 j⟩

private theorem injI2_inj : IsInjectiveRepA3 injI2 := by
  intro U V i hi phi
  obtain ⟨ext2, hext2⟩ := f2vec_extend_of_inj i.f2 hi.2.2 phi.f2
  refine ⟨{
    f0 := { toFun := fun _ j => Fin.elim0 j, map_add := fun _ _ => funext fun j => Fin.elim0 j }
    f1 := { toFun := fun y => ext2.toFun (V.beta.toFun y),
            map_add := fun x y => by rw [V.beta.map_add, ext2.map_add]; rfl }
    f2 := ext2
    comm01 := fun x => by dsimp only; rw [V.comp_zero, ab_hom_zero]; rfl
    comm12 := fun _ => rfl
  }, fun _ => funext fun j => Fin.elim0 j,
     fun y => by dsimp only; rw [← i.comm12, hext2, phi.comm12]; rfl, hext2⟩

private def epsMap : RepA3Hom simpleS2 injI2 where
  f0 := { toFun := fun _ j => Fin.elim0 j, map_add := fun _ _ => funext fun j => Fin.elim0 j }
  f1 := { toFun := fun _ _ => false, map_add := fun _ _ => rfl }
  f2 := { toFun := fun z => z, map_add := fun _ _ => rfl }
  comm01 _ := rfl
  comm12 _ := rfl

private def d0Map : RepA3Hom injI2 injI1 where
  f0 := { toFun := fun _ _ => false, map_add := fun _ _ => rfl }
  f1 := { toFun := fun y => y, map_add := fun _ _ => rfl }
  f2 := { toFun := fun _ j => Fin.elim0 j, map_add := fun _ _ => funext fun j => Fin.elim0 j }
  comm01 _ := rfl
  comm12 _ := funext fun j => Fin.elim0 j

private def d1Map : RepA3Hom injI1 injI0 where
  f0 := { toFun := fun x => x, map_add := fun _ _ => rfl }
  f1 := { toFun := fun _ j => Fin.elim0 j, map_add := fun _ _ => funext fun j => Fin.elim0 j }
  f2 := { toFun := fun _ j => Fin.elim0 j, map_add := fun _ _ => funext fun j => Fin.elim0 j }
  comm01 _ := funext fun j => Fin.elim0 j
  comm12 _ := funext fun j => Fin.elim0 j

private def qMap : RepA3Hom injI2 simpleS1 where
  f0 := { toFun := fun _ j => Fin.elim0 j, map_add := fun _ _ => funext fun j => Fin.elim0 j }
  f1 := { toFun := fun y => y, map_add := fun _ _ => rfl }
  f2 := { toFun := fun _ j => Fin.elim0 j, map_add := fun _ _ => funext fun j => Fin.elim0 j }
  comm01 _ := rfl
  comm12 _ := funext fun j => Fin.elim0 j

private def j1Map : RepA3Hom simpleS1 injI1 where
  f0 := { toFun := fun _ _ => false, map_add := fun _ _ => rfl }
  f1 := { toFun := fun y => y, map_add := fun _ _ => rfl }
  f2 := { toFun := fun _ j => Fin.elim0 j, map_add := fun _ _ => funext fun j => Fin.elim0 j }
  comm01 _ := rfl
  comm12 _ := funext fun j => Fin.elim0 j

private def zeroAbGrp : AbGrp where
  Carrier := Unit
  zero := ()
  add _ _ := ()
  neg _ := ()
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_left_neg _ := rfl
  add_comm _ _ := rfl

private def resComplexS2 : CochainComplex where
  obj
    | 0 => gammaObj injI2
    | 1 => gammaObj injI1
    | 2 => gammaObj injI0
    | _ + 3 => zeroAbGrp
  diff
    | 0 => gammaMap d0Map
    | 1 => gammaMap d1Map
    | 2 => { toFun := fun _ => (), map_add := fun _ _ => rfl }
    | _ + 3 => { toFun := fun _ => (), map_add := fun _ _ => rfl }
  d_comp_d
    | 0, x => by
      apply Subtype.ext; funext j; dsimp only [gammaMap, d0Map, d1Map, F2Vec]; rfl
    | 1, _ => rfl
    | _ + 2, _ => rfl

private def resComplexS1 : CochainComplex where
  obj
    | 0 => gammaObj injI1
    | 1 => gammaObj injI0
    | _ + 2 => zeroAbGrp
  diff
    | 0 => gammaMap d1Map
    | 1 => { toFun := fun _ => (), map_add := fun _ _ => rfl }
    | _ + 2 => { toFun := fun _ => (), map_add := fun _ _ => rfl }
  d_comp_d
    | 0, _ => rfl
    | _ + 1, _ => rfl

private theorem part3_witness :
    ∃ (I2 I1 I0 : RepA3)
      (eps : RepA3Hom simpleS2 I2) (d0 : RepA3Hom I2 I1) (d1 : RepA3Hom I1 I0)
      (q : RepA3Hom I2 simpleS1) (j1 : RepA3Hom simpleS1 I1),
      IsInjectiveRepA3 I2 ∧ IsInjectiveRepA3 I1 ∧ IsInjectiveRepA3 I0 ∧
      ¬ IsInQ I2 ∧
      eps.IsMono ∧ RepA3ExactAt eps d0 ∧ RepA3ExactAt d0 d1 ∧ d1.IsEpi ∧
      RepA3SES eps q ∧ j1.IsMono ∧ RepA3ExactAt j1 d1 ∧
      (∃ (C : CochainComplex)
         (h0 : C.obj 0 = gammaObj I2) (h1 : C.obj 1 = gammaObj I1) (h2 : C.obj 2 = gammaObj I0),
        (∀ x, h1 ▸ (C.diff 0).toFun (h0.symm ▸ x) = (gammaMap d0).toFun x) ∧
        (∀ y, h2 ▸ (C.diff 1).toFun (h1.symm ▸ y) = (gammaMap d1).toFun y) ∧
        (∀ k : Nat, IsTrivialAb (C.obj (k + 3))) ∧
        CohomVanishes C 0 ∧ CohomVanishes C 1 ∧ ¬ CohomVanishes C 2) ∧
      (∃ (C1 : CochainComplex)
         (h0 : C1.obj 0 = gammaObj I1) (h1 : C1.obj 1 = gammaObj I0),
        (∀ y, h1 ▸ (C1.diff 0).toFun (h0.symm ▸ y) = (gammaMap d1).toFun y) ∧
        (∀ k : Nat, IsTrivialAb (C1.obj (k + 2))) ∧
        CohomVanishes C1 0 ∧ ¬ CohomVanishes C1 1) := by
  refine ⟨injI2, injI1, injI0, epsMap, d0Map, d1Map, qMap, j1Map,
    injI2_inj, injI1_inj, injI0_inj, fun h => by have := h.2; exact Nat.noConfusion this,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- eps.IsMono
    exact ⟨fun _ _ => funext fun j => Fin.elim0 j, fun _ _ => funext fun j => Fin.elim0 j, fun _ h => h⟩
  · -- RepA3ExactAt eps d0
    refine ⟨fun _ => ⟨fun _ => ⟨fun j => Fin.elim0 j, funext fun j => Fin.elim0 j⟩, fun _ => rfl⟩,
      fun y => ⟨fun h => ⟨fun j => Fin.elim0 j, h.symm⟩, by rintro ⟨_, rfl⟩; rfl⟩,
      fun z => ⟨fun _ => ⟨z, rfl⟩, fun _ => funext fun j => Fin.elim0 j⟩⟩
  · -- RepA3ExactAt d0 d1
    refine ⟨fun x => ⟨fun h => ⟨fun j => Fin.elim0 j, h.symm⟩, by rintro ⟨_, rfl⟩; rfl⟩,
      fun y => ⟨fun _ => ⟨y, rfl⟩, fun _ => funext fun j => Fin.elim0 j⟩,
      fun _ => ⟨fun _ => ⟨fun _ => false, funext fun j => Fin.elim0 j⟩, fun _ => funext fun j => Fin.elim0 j⟩⟩
  · -- d1.IsEpi
    exact ⟨fun x => ⟨x, rfl⟩, fun y => ⟨fun _ => false, funext fun j => Fin.elim0 j⟩,
      fun z => ⟨fun j => Fin.elim0 j, funext fun j => Fin.elim0 j⟩⟩
  · -- RepA3SES eps q
    refine ⟨⟨fun _ _ => funext fun j => Fin.elim0 j,
        fun _ => ⟨fun _ => ⟨fun j => Fin.elim0 j, funext fun j => Fin.elim0 j⟩, fun _ => funext fun j => Fin.elim0 j⟩,
        fun _ => ⟨fun j => Fin.elim0 j, funext fun j => Fin.elim0 j⟩⟩,
      ⟨fun _ _ => funext fun j => Fin.elim0 j,
        fun y => ⟨fun h => ⟨fun j => Fin.elim0 j, h.symm⟩, by rintro ⟨_, rfl⟩; rfl⟩,
        fun y => ⟨y, rfl⟩⟩,
      ⟨fun _ h => h,
        fun z => ⟨fun _ => ⟨z, rfl⟩, fun _ => funext fun j => Fin.elim0 j⟩,
        fun _ => ⟨fun _ => false, funext fun j => Fin.elim0 j⟩⟩⟩
  · -- j1.IsMono
    exact ⟨fun _ _ => funext fun j => Fin.elim0 j, fun _ h => h, fun _ _ => funext fun j => Fin.elim0 j⟩
  · -- RepA3ExactAt j1 d1
    refine ⟨fun x => ⟨fun h => ⟨fun j => Fin.elim0 j, h.symm⟩, by rintro ⟨_, rfl⟩; rfl⟩,
      fun y => ⟨fun _ => ⟨y, rfl⟩, fun _ => funext fun j => Fin.elim0 j⟩,
      fun _ => ⟨fun _ => ⟨fun j => Fin.elim0 j, funext fun j => Fin.elim0 j⟩, fun _ => funext fun j => Fin.elim0 j⟩⟩
  · -- resComplexS2
    refine ⟨resComplexS2, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, ?_, ?_, ?_⟩
    · intro x _; apply Subtype.ext; funext j; exact Fin.elim0 j
    · intro x _
      refine ⟨(gammaObj injI2).zero, Subtype.ext ?_⟩
      exact x.property.symm
    · intro hvan
      obtain ⟨y, hy⟩ := hvan ⟨fun _ => true, funext fun j => Fin.elim0 j⟩ rfl
      have hy0 : y.val = (F2Vec 1).zero := y.property
      have h1 := congrFun (congrArg Subtype.val hy) ⟨0, by decide⟩
      dsimp only [resComplexS2, gammaMap, d1Map] at h1
      rw [hy0] at h1
      exact Bool.noConfusion h1
  · -- resComplexS1
    refine ⟨resComplexS1, rfl, rfl, fun _ => rfl, fun _ _ => rfl, ?_, ?_⟩
    · intro x _; exact Subtype.ext x.property
    · intro hvan
      obtain ⟨y, hy⟩ := hvan ⟨fun _ => true, funext fun j => Fin.elim0 j⟩ rfl
      have hy0 : y.val = (F2Vec 1).zero := y.property
      have h1 := congrFun (congrArg Subtype.val hy) ⟨0, by decide⟩
      dsimp only [resComplexS1, gammaMap, d1Map] at h1
      rw [hy0] at h1
      exact Bool.noConfusion h1

/-! ### Part 4: Non-Noetherian Localization & Čech Complex Exactness -/

private def quotLift2 {α β γ : Type} {r : α → α → Prop} {s : β → β → Prop}
    (f : α → β → γ)
    (hr : ∀ a b₁ b₂, s b₁ b₂ → f a b₁ = f a b₂)
    (hl : ∀ a₁ a₂ b, r a₁ a₂ → f a₁ b = f a₂ b) :
    Quot r → Quot s → γ :=
  Quot.lift (fun a => Quot.lift (f a) (hr a))
    (fun a₁ a₂ ha => funext fun q => Quot.inductionOn q (fun b => hl a₁ a₂ b ha))

private theorem cr_add_zero (R : CommRing) (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem cr_add_right_neg (R : CommRing) (a : R.Carrier) : R.add a (R.neg a) = R.zero := by
  rw [R.add_comm, R.add_left_neg]

private theorem cr_mul_one (R : CommRing) (a : R.Carrier) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

private theorem cr_right_distrib (R : CommRing) (a b c : R.Carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private theorem cr_mul_zero (R : CommRing) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  have h : R.add (R.mul a R.zero) (R.mul a R.zero) = R.add (R.mul a R.zero) R.zero := by
    rw [← R.left_distrib, R.zero_add, cr_add_zero]
  have h2 := congrArg (fun t => R.add (R.neg (R.mul a R.zero)) t) h
  rw [← R.add_assoc, ← R.add_assoc, R.add_left_neg, R.zero_add, R.zero_add] at h2
  exact h2

private theorem cr_zero_mul (R : CommRing) (a : R.Carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, cr_mul_zero]

private theorem ringPow_add (R : CommRing) (a : R.Carrier) (m : Nat) :
    ∀ n : Nat, ringPow R a (m + n) = R.mul (ringPow R a m) (ringPow R a n)
  | 0 => (cr_mul_one R _).symm
  | n + 1 => by
    change ringPow R a ((m + n) + 1) = _
    dsimp only [ringPow]
    rw [ringPow_add R a m n, R.mul_assoc]

private theorem ringPow_mul (R : CommRing) (a b : R.Carrier) :
    ∀ n : Nat, ringPow R (R.mul a b) n = R.mul (ringPow R a n) (ringPow R b n)
  | 0 => (R.one_mul R.one).symm
  | n + 1 => by
    dsimp only [ringPow]
    rw [ringPow_mul R a b n, R.mul_assoc, ← R.mul_assoc (ringPow R b n) a b,
      R.mul_comm (ringPow R b n) a, R.mul_assoc a (ringPow R b n) b, ← R.mul_assoc]

private theorem ringPow_one (R : CommRing) : ∀ n : Nat, ringPow R R.one n = R.one
  | 0 => rfl
  | n + 1 => by dsimp only [ringPow]; rw [ringPow_one R n, R.one_mul]

private theorem rmod_add_zero {R : CommRing} (M : RMod R) (x : M.Carrier) : M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

private theorem rmod_add_right_neg {R : CommRing} (M : RMod R) (x : M.Carrier) :
    M.add x (M.neg x) = M.zero := by
  rw [M.add_comm, M.add_left_neg]

private theorem rmod_neg_zero {R : CommRing} (M : RMod R) : M.neg M.zero = M.zero := by
  have h := M.add_left_neg M.zero
  rw [rmod_add_zero] at h
  exact h

private theorem rmod_neg_add {R : CommRing} (M : RMod R) (x y : M.Carrier) :
    M.neg (M.add x y) = M.add (M.neg x) (M.neg y) := by
  have h : M.add (M.add (M.neg x) (M.neg y)) (M.add x y) = M.zero := by
    rw [M.add_assoc, ← M.add_assoc (M.neg y) x y, M.add_comm (M.neg y) x,
      M.add_assoc x (M.neg y) y, M.add_left_neg, rmod_add_zero, M.add_left_neg]
  have h2 := congrArg (fun t => M.add t (M.neg (M.add x y))) h
  rw [M.add_assoc, rmod_add_right_neg, rmod_add_zero, M.zero_add] at h2
  exact h2.symm

private theorem rmod_smul_zero {R : CommRing} (M : RMod R) (a : R.Carrier) :
    M.smul a M.zero = M.zero := by
  have h : M.add (M.smul a M.zero) (M.smul a M.zero) = M.add (M.smul a M.zero) M.zero := by
    rw [← M.smul_add, M.zero_add, rmod_add_zero]
  have h2 := congrArg (fun t => M.add (M.neg (M.smul a M.zero)) t) h
  rw [← M.add_assoc, ← M.add_assoc, M.add_left_neg, M.zero_add, M.zero_add] at h2
  exact h2

private theorem rmod_zero_smul {R : CommRing} (M : RMod R) (x : M.Carrier) :
    M.smul R.zero x = M.zero := by
  have h : M.add (M.smul R.zero x) (M.smul R.zero x) = M.add (M.smul R.zero x) M.zero := by
    rw [← M.add_smul, R.zero_add, rmod_add_zero]
  have h2 := congrArg (fun t => M.add (M.neg (M.smul R.zero x)) t) h
  rw [← M.add_assoc, ← M.add_assoc, M.add_left_neg, M.zero_add, M.zero_add] at h2
  exact h2

private theorem rmod_smul_neg {R : CommRing} (M : RMod R) (a : R.Carrier) (x : M.Carrier) :
    M.smul a (M.neg x) = M.neg (M.smul a x) := by
  have h : M.add (M.smul a (M.neg x)) (M.smul a x) = M.zero := by
    rw [← M.smul_add, M.add_left_neg, rmod_smul_zero]
  have h2 := congrArg (fun t => M.add t (M.neg (M.smul a x))) h
  rw [M.add_assoc, rmod_add_right_neg, rmod_add_zero, M.zero_add] at h2
  exact h2

private theorem rmod_eq_of_sub_zero {R : CommRing} (M : RMod R) {x y : M.Carrier}
    (h : M.add x (M.neg y) = M.zero) : x = y := by
  have h2 := congrArg (fun t => M.add t y) h
  rw [M.add_assoc, M.add_left_neg, rmod_add_zero, M.zero_add] at h2
  exact h2

private theorem locRel_refl (R : CommRing) (M : RMod R) (g : R.Carrier) (p : M.Carrier × Nat) :
    LocRel R M g p p :=
  ⟨0, by rw [rmod_add_right_neg, rmod_smul_zero]⟩

private theorem locRel_symm (R : CommRing) (M : RMod R) (g : R.Carrier) {p q : M.Carrier × Nat}
    (h : LocRel R M g p q) : LocRel R M g q p := by
  rcases h with ⟨t, ht⟩
  refine ⟨t, ?_⟩
  have hneg := congrArg M.neg ht
  rw [rmod_neg_zero, ← rmod_smul_neg, rmod_neg_add] at hneg
  have hnn : M.neg (M.neg (M.smul (ringPow R g p.2) q.1)) = M.smul (ringPow R g p.2) q.1 := by
    have h1 := M.add_left_neg (M.neg (M.smul (ringPow R g p.2) q.1))
    have h2 := congrArg (fun s => M.add s (M.smul (ringPow R g p.2) q.1)) h1
    rw [M.add_assoc, M.add_left_neg, rmod_add_zero, M.zero_add] at h2
    exact h2
  rw [hnn, M.add_comm] at hneg
  exact hneg

private theorem locRel_trans (R : CommRing) (M : RMod R) (g : R.Carrier) {p q r : M.Carrier × Nat}
    (h1 : LocRel R M g p q) (h2 : LocRel R M g q r) : LocRel R M g p r := by
  rcases h1 with ⟨t1, ht1⟩
  rcases h2 with ⟨t2, ht2⟩
  refine ⟨t1 + t2 + q.2, ?_⟩
  have h1' := congrArg (M.smul (ringPow R g (t2 + r.2))) ht1
  have h2' := congrArg (M.smul (ringPow R g (t1 + p.2))) ht2
  rw [rmod_smul_zero] at h1' h2'
  have hsum : M.add
      (M.smul (ringPow R g (t2 + r.2)) (M.smul (ringPow R g t1)
        (M.add (M.smul (ringPow R g q.2) p.1) (M.neg (M.smul (ringPow R g p.2) q.1)))))
      (M.smul (ringPow R g (t1 + p.2)) (M.smul (ringPow R g t2)
        (M.add (M.smul (ringPow R g r.2) q.1) (M.neg (M.smul (ringPow R g q.2) r.1))))) = M.zero := by
    rw [h1', h2', M.zero_add]
  have hpow_eq : ∀ (a b c : Nat) (x : M.Carrier),
      M.smul (ringPow R g a) (M.smul (ringPow R g b) (M.smul (ringPow R g c) x)) =
      M.smul (ringPow R g (a + b + c)) x := by
    intro a b c x
    rw [← M.mul_smul, ← M.mul_smul, ← ringPow_add, ← ringPow_add]
  rw [M.smul_add, M.smul_add, M.smul_add, M.smul_add,
    rmod_smul_neg, rmod_smul_neg, rmod_smul_neg, rmod_smul_neg,
    hpow_eq, hpow_eq, hpow_eq, hpow_eq] at hsum
  have he1 : t2 + r.2 + t1 + q.2 = t1 + t2 + q.2 + r.2 := by omega
  have he2 : t2 + r.2 + t1 + p.2 = t1 + p.2 + t2 + r.2 := by omega
  have he3 : t1 + p.2 + t2 + q.2 = t1 + t2 + q.2 + p.2 := by omega
  rw [he1, he2, he3] at hsum
  rw [M.add_assoc, ← M.add_assoc (M.neg _), M.add_left_neg, M.zero_add] at hsum
  rw [M.smul_add, rmod_smul_neg, ← M.mul_smul, ← M.mul_smul, ← ringPow_add, ← ringPow_add]
  exact hsum

private theorem loc_quot_exact (R : CommRing) (M : RMod R) (g : R.Carrier) {p q : M.Carrier × Nat}
    (h : (Quot.mk (LocRel R M g) p : LocMod R M g) = Quot.mk (LocRel R M g) q) :
    LocRel R M g p q := by
  let P : LocMod R M g → Prop := Quot.lift (fun x => LocRel R M g p x)
    (fun x y hxy => propext ⟨fun hpx => locRel_trans R M g hpx hxy,
      fun hpy => locRel_trans R M g hpy (locRel_symm R M g hxy)⟩)
  have hP : P (Quot.mk (LocRel R M g) p) := locRel_refl R M g p
  rw [h] at hP
  exact hP

private theorem locAddRaw_respect_right (R : CommRing) (M : RMod R) (g : R.Carrier)
    (p : M.Carrier × Nat) {q1 q2 : M.Carrier × Nat} (hq : LocRel R M g q1 q2) :
    LocRel R M g (locAddRaw R M g p q1) (locAddRaw R M g p q2) := by
  rcases hq with ⟨t, ht⟩
  refine ⟨t, ?_⟩
  dsimp only [locAddRaw]
  rw [M.smul_add, M.smul_add, M.smul_add, M.smul_add, rmod_neg_add, M.smul_add,
    rmod_smul_neg, rmod_smul_neg]
  have hpow : ∀ (a b c : Nat) (x : M.Carrier),
      M.smul (ringPow R g a) (M.smul (ringPow R g b) (M.smul (ringPow R g c) x)) =
      M.smul (ringPow R g (a + b + c)) x := by
    intro a b c x; rw [← M.mul_smul, ← M.mul_smul, ← ringPow_add, ← ringPow_add]
  rw [hpow, hpow, hpow, hpow]
  have he1 : t + (p.2 + q2.2) + q1.2 = t + (p.2 + q1.2) + q2.2 := by omega
  rw [he1]
  rw [M.add_assoc, ← M.add_assoc (M.smul (ringPow R g (t + (p.2 + q2.2) + p.2)) q1.1),
    M.add_comm (M.smul (ringPow R g (t + (p.2 + q2.2) + p.2)) q1.1) (M.neg (M.smul (ringPow R g (t + (p.2 + q1.2) + q2.2)) p.1)),
    ← M.add_assoc (M.smul (ringPow R g (t + (p.2 + q1.2) + q2.2)) p.1),
    ← M.add_assoc (M.smul (ringPow R g (t + (p.2 + q1.2) + q2.2)) p.1),
    rmod_add_right_neg, M.zero_add]
  have hmul := congrArg (M.smul (ringPow R g (p.2 + p.2))) ht
  rw [rmod_smul_zero, M.smul_add, M.smul_add, rmod_smul_neg, rmod_smul_neg, hpow, hpow] at hmul
  have he2 : t + (p.2 + q2.2) + p.2 = p.2 + p.2 + t + q2.2 := by omega
  have he3 : t + (p.2 + q1.2) + p.2 = p.2 + p.2 + t + q1.2 := by omega
  rw [he2, he3]
  exact hmul

private theorem locAddRaw_comm (R : CommRing) (M : RMod R) (g : R.Carrier) (p q : M.Carrier × Nat) :
    LocRel R M g (locAddRaw R M g p q) (locAddRaw R M g q p) := by
  refine ⟨0, ?_⟩
  dsimp only [locAddRaw]
  rw [M.add_comm (M.smul (ringPow R g q.2) p.1), Nat.add_comm p.2 q.2, rmod_add_right_neg, rmod_smul_zero]

private theorem locAddRaw_respect_left (R : CommRing) (M : RMod R) (g : R.Carrier)
    {p1 p2 : M.Carrier × Nat} (q : M.Carrier × Nat) (hp : LocRel R M g p1 p2) :
    LocRel R M g (locAddRaw R M g p1 q) (locAddRaw R M g p2 q) :=
  locRel_trans R M g (locAddRaw_comm R M g p1 q)
    (locRel_trans R M g (locAddRaw_respect_right R M g q hp) (locAddRaw_comm R M g q p2))

private def locAbGrp (R : CommRing) (M : RMod R) (g : R.Carrier) : AbGrp where
  Carrier := LocMod R M g
  zero := Quot.mk (LocRel R M g) (M.zero, 0)
  add := quotLift2 (fun p q => Quot.mk (LocRel R M g) (locAddRaw R M g p q))
    (fun p _ _ h => Quot.sound (locAddRaw_respect_right R M g p h))
    (fun _ _ q h => Quot.sound (locAddRaw_respect_left R M g q h))
  neg := Quot.lift (fun p => Quot.mk (LocRel R M g) (M.neg p.1, p.2))
    (fun p q ⟨t, ht⟩ => Quot.sound ⟨t, by
      dsimp only
      rw [rmod_smul_neg, rmod_smul_neg, ← rmod_neg_add, rmod_smul_neg, ht, rmod_neg_zero]⟩)
  add_assoc a b c := Quot.inductionOn a fun p => Quot.inductionOn b fun q => Quot.inductionOn c fun r =>
    Quot.sound ⟨0, by
      dsimp only [locAddRaw]
      have h1 : M.smul (ringPow R g (p.2 + (q.2 + r.2)))
          (M.add (M.smul (ringPow R g r.2) (M.add (M.smul (ringPow R g q.2) p.1) (M.smul (ringPow R g p.2) q.1)))
            (M.smul (ringPow R g (p.2 + q.2)) r.1)) =
        M.smul (ringPow R g (p.2 + q.2 + r.2))
          (M.add (M.smul (ringPow R g (q.2 + r.2)) p.1)
            (M.smul (ringPow R g p.2) (M.add (M.smul (ringPow R g r.2) q.1) (M.smul (ringPow R g q.2) r.1)))) := by
        rw [Nat.add_assoc]
        congr 1
        rw [M.smul_add, M.smul_add, ← M.mul_smul, ← M.mul_smul, ← M.mul_smul, ← M.mul_smul,
          ← ringPow_add, ← ringPow_add, ← ringPow_add, ← ringPow_add,
          Nat.add_comm r.2 q.2, Nat.add_comm r.2 p.2, M.add_assoc]
      rw [h1, rmod_add_right_neg, rmod_smul_zero]⟩
  zero_add a := Quot.inductionOn a fun p => Quot.sound ⟨0, by
    dsimp only [locAddRaw, ringPow]
    rw [rmod_smul_zero, M.zero_add, M.one_smul, M.one_smul, Nat.zero_add, rmod_add_right_neg]⟩
  add_left_neg a := Quot.inductionOn a fun p => Quot.sound ⟨0, by
    dsimp only [locAddRaw, ringPow]
    rw [M.one_smul, rmod_smul_zero, rmod_neg_zero, rmod_add_zero, rmod_smul_neg, M.add_left_neg, rmod_smul_zero]⟩
  add_comm a b := Quot.inductionOn a fun p => Quot.inductionOn b fun q =>
    Quot.sound (locAddRaw_comm R M g p q)

private def locRes (R : CommRing) (M : RMod R) (g1 g2 h : R.Carrier) (hmul : g2 = R.mul g1 h) :
    AbHom (locAbGrp R M g1) (locAbGrp R M g2) where
  toFun := Quot.lift (fun p => Quot.mk (LocRel R M g2) (M.smul (ringPow R h p.2) p.1, p.2))
    (fun p q ⟨t, ht⟩ => Quot.sound ⟨t, by
      dsimp only
      have hA : M.smul (ringPow R g2 q.2) (M.smul (ringPow R h p.2) p.1) =
          M.smul (ringPow R h (p.2 + q.2)) (M.smul (ringPow R g1 q.2) p.1) := by
        rw [hmul, ringPow_mul, ringPow_add, ← M.mul_smul, ← M.mul_smul]
        congr 1; rw [R.mul_assoc, R.mul_comm (ringPow R h q.2), ← R.mul_assoc, R.mul_comm (ringPow R g1 q.2),
          R.mul_assoc, R.mul_comm (ringPow R g1 q.2), ← R.mul_assoc]
      have hB : M.smul (ringPow R g2 p.2) (M.smul (ringPow R h q.2) q.1) =
          M.smul (ringPow R h (p.2 + q.2)) (M.smul (ringPow R g1 p.2) q.1) := by
        rw [hmul, ringPow_mul, ringPow_add, ← M.mul_smul, ← M.mul_smul]
        congr 1; rw [R.mul_assoc, R.mul_comm (ringPow R g1 p.2)]
      rw [hA, hB, ← rmod_smul_neg, ← M.smul_add, hmul, ringPow_mul, M.mul_smul,
        ← M.mul_smul (ringPow R h t), R.mul_comm (ringPow R h t), M.mul_smul,
        ← M.mul_smul (ringPow R g1 t), R.mul_comm (ringPow R g1 t), M.mul_smul,
        ← M.mul_smul (ringPow R g1 t), R.mul_comm (ringPow R g1 t), M.mul_smul,
        ht, rmod_smul_zero, rmod_smul_zero]⟩)
  map_add a b := Quot.inductionOn a fun p => Quot.inductionOn b fun q => Quot.sound ⟨0, by
    dsimp only [locAddRaw]
    have hEq : M.smul (ringPow R h (p.2 + q.2))
        (M.add (M.smul (ringPow R g1 q.2) p.1) (M.smul (ringPow R g1 p.2) q.1)) =
      M.add (M.smul (ringPow R g2 q.2) (M.smul (ringPow R h p.2) p.1))
        (M.smul (ringPow R g2 p.2) (M.smul (ringPow R h q.2) q.1)) := by
      rw [M.smul_add, hmul, ringPow_mul, ringPow_mul, ringPow_add,
        ← M.mul_smul, ← M.mul_smul, ← M.mul_smul, ← M.mul_smul]
      congr 1
      · congr 1; rw [R.mul_assoc, R.mul_comm (ringPow R h q.2), ← R.mul_assoc, R.mul_comm (ringPow R h p.2),
          R.mul_assoc, R.mul_comm (ringPow R h p.2), ← R.mul_assoc]
      · congr 1; rw [R.mul_assoc, R.mul_comm (ringPow R h q.2), ← R.mul_assoc, R.mul_comm (ringPow R h p.2)]
    rw [hEq, rmod_add_right_neg, rmod_smul_zero]⟩

private theorem tupleProd_eq_skipFin (R : CommRing) {r : Nat} (f : Fin r → R.Carrier) :
    ∀ {p : Nat} (j : Fin (p + 2)) (tup : Fin (p + 2) → Fin r),
      tupleProd R f tup = R.mul (tupleProd R f (fun idx => tup (skipFin j idx))) (f (tup j))
  | 0, j, tup => by
    dsimp only [tupleProd, ringFinProd, skipFin]
    rcases j with ⟨jv, hjv⟩
    match jv, hjv with
    | 0, _ => dsimp only [Fin.last]; rw [R.one_mul, R.one_mul, R.mul_comm, if_neg (by decide)]; rfl
    | 1, _ => dsimp only [Fin.last]; rw [R.one_mul, R.one_mul, if_pos (by decide)]; rfl
  | p + 1, j, tup => by
    by_cases hj : j.val = p + 2
    · have hj_last : j = Fin.last (p + 2) := Fin.ext hj
      subst hj_last
      change R.mul (ringFinProd R (fun k : Fin (p + 2) => f (tup k.castSucc))) (f (tup (Fin.last (p + 2)))) =
        R.mul (ringFinProd R (fun k : Fin (p + 2) => f (tup (skipFin (Fin.last (p + 2)) k)))) (f (tup (Fin.last (p + 2))))
      congr 1; congr 1
      funext k; dsimp only [skipFin, Fin.last]
      rw [if_pos k.isLt]; rfl
    · have hjlt : j.val < p + 2 := by omega
      let j' : Fin (p + 2) := ⟨j.val, hjlt⟩
      let tup' : Fin (p + 2) → Fin r := fun k => tup k.castSucc
      have ih := tupleProd_eq_skipFin R f j' tup'
      change R.mul (tupleProd R f tup') (f (tup (Fin.last (p + 2)))) =
        R.mul (R.mul (ringFinProd R (fun k : Fin (p + 1) => f (tup (skipFin j k.castSucc))))
          (f (tup (skipFin j (Fin.last (p + 1)))))) (f (tup j))
      rw [ih, R.mul_assoc, R.mul_comm (f (tup' j')), ← R.mul_assoc]
      have hlast : tup (skipFin j (Fin.last (p + 1))) = tup (Fin.last (p + 2)) := by
        dsimp only [skipFin, Fin.last]; rw [if_neg (by omega)]
      have hpref : (fun k : Fin (p + 1) => f (tup (skipFin j k.castSucc))) =
          (fun k : Fin (p + 1) => f (tup' (skipFin j' k))) := by
        funext k; dsimp only [skipFin, tup', j']
        have hkc : k.castSucc.val = k.val := rfl
        by_cases hk : k.val < j.val
        · rw [if_pos (by omega), if_pos hk]; rfl
        · rw [if_neg (by omega), if_neg hk]; rfl
      rw [hlast, hpref]
      rfl

private def cechObj (R : CommRing) (M : RMod R) {r : Nat} (f : Fin r → R.Carrier) (p : Nat) : AbGrp where
  Carrier := CechCochain R M f p
  zero := fun tup => (locAbGrp R M (tupleProd R f tup)).zero
  add α β := fun tup => (locAbGrp R M (tupleProd R f tup)).add (α tup) (β tup)
  neg α := fun tup => (locAbGrp R M (tupleProd R f tup)).neg (α tup)
  add_assoc α β γ := funext fun tup => (locAbGrp R M (tupleProd R f tup)).add_assoc _ _ _
  zero_add α := funext fun tup => (locAbGrp R M (tupleProd R f tup)).zero_add _
  add_left_neg α := funext fun tup => (locAbGrp R M (tupleProd R f tup)).add_left_neg _
  add_comm α β := funext fun tup => (locAbGrp R M (tupleProd R f tup)).add_comm _ _

private theorem abFinSum_add (A : AbGrp) :
    ∀ {n : Nat} (f g : Fin n → A.Carrier),
      abFinSum A (fun i => A.add (f i) (g i)) = A.add (abFinSum A f) (abFinSum A g)
  | 0, _, _ => (A.zero_add A.zero).symm
  | n + 1, f, g => by
    dsimp only [abFinSum]
    rw [abFinSum_add A (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [A.add_assoc, ← A.add_assoc (abFinSum A (fun i => g i.castSucc)),
      A.add_comm (abFinSum A (fun i => g i.castSucc)) (f (Fin.last n)),
      A.add_assoc (f (Fin.last n)), ← A.add_assoc]

private theorem abFinSum_zero (A : AbGrp) :
    ∀ {n : Nat}, abFinSum A (fun _ : Fin n => A.zero) = A.zero
  | 0 => rfl
  | n + 1 => by dsimp only [abFinSum]; rw [abFinSum_zero A, A.zero_add]

private theorem abFinSum_hom {A B : AbGrp} (h : AbHom A B) :
    ∀ {n : Nat} (f : Fin n → A.Carrier),
      h.toFun (abFinSum A f) = abFinSum B (fun i => h.toFun (f i))
  | 0, _ => ab_hom_zero h
  | n + 1, f => by dsimp only [abFinSum]; rw [h.map_add, abFinSum_hom h]

private theorem abAltSign_add (A : AbGrp) (j : Nat) (x y : A.Carrier) :
    abAltSign A j (A.add x y) = A.add (abAltSign A j x) (abAltSign A j y) := by
  dsimp only [abAltSign]; split
  · rfl
  · exact ab_neg_add A x y

private theorem abAltSign_hom {A B : AbGrp} (h : AbHom A B) (j : Nat) (x : A.Carrier) :
    h.toFun (abAltSign A j x) = abAltSign B j (h.toFun x) := by
  dsimp only [abAltSign]; split
  · rfl
  · exact ab_hom_neg h x

private theorem abAltSign_neg (A : AbGrp) (j : Nat) (x : A.Carrier) :
    abAltSign A (j + 1) x = A.neg (abAltSign A j x) := by
  dsimp only [abAltSign]
  by_cases h : j % 2 = 0
  · rw [if_pos h, if_neg (by omega)]
  · rw [if_neg h, if_pos (by omega), ab_neg_neg]

private theorem abFinSum_double_cancel (A : AbGrp) :
    ∀ {n : Nat} (F : Fin (n + 1) → Fin n → A.Carrier),
      (∀ (j : Fin (n + 1)) (k : Fin n) (_hkj : k.val < j.val),
        F j k = A.neg (F ⟨k.val, Nat.lt_trans k.isLt (Nat.lt_succ_self n)⟩ ⟨j.val - 1, by omega⟩)) →
      abFinSum A (fun j : Fin (n + 1) => abFinSum A (fun k : Fin n => F j k)) = A.zero
  | 0, _, _ => by dsimp only [abFinSum]; rw [A.zero_add]
  | n + 1, F, hanti => by
    change A.add (abFinSum A (fun j : Fin (n + 1) =>
        A.add (abFinSum A (fun k : Fin n => F j.castSucc k.castSucc)) (F j.castSucc (Fin.last n))))
      (abFinSum A (fun k : Fin (n + 1) => F (Fin.last (n + 1)) k)) = A.zero
    have hsplit : abFinSum A (fun j : Fin (n + 1) =>
        A.add (abFinSum A (fun k : Fin n => F j.castSucc k.castSucc)) (F j.castSucc (Fin.last n))) =
      A.add (abFinSum A (fun j : Fin (n + 1) => abFinSum A (fun k : Fin n => F j.castSucc k.castSucc)))
        (abFinSum A (fun j : Fin (n + 1) => F j.castSucc (Fin.last n))) :=
      abFinSum_add A _ _
    rw [hsplit]
    have hih : abFinSum A (fun j : Fin (n + 1) => abFinSum A (fun k : Fin n => F j.castSucc k.castSucc)) = A.zero := by
      apply abFinSum_double_cancel A (fun j k => F j.castSucc k.castSucc)
      intro j k hkj
      exact hanti j.castSucc k.castSucc hkj
    rw [hih, A.zero_add]
    have hpair : ∀ k : Fin (n + 1), F (Fin.last (n + 1)) k = A.neg (F k.castSucc (Fin.last n)) := by
      intro k
      have hk := hanti (Fin.last (n + 1)) k k.isLt
      exact hk
    have hsum_neg : ∀ {m : Nat} (g : Fin m → A.Carrier),
        A.add (abFinSum A g) (abFinSum A (fun i => A.neg (g i))) = A.zero := by
      intro m; induction m with
      | zero => intro _; exact A.zero_add A.zero
      | succ m ihm =>
        intro g; dsimp only [abFinSum]
        rw [A.add_assoc, ← A.add_assoc (g (Fin.last m)),
          A.add_comm (g (Fin.last m)) (abFinSum A (fun i => A.neg (g i.castSucc))),
          A.add_assoc (abFinSum A (fun i => A.neg (g i.castSucc))),
          ab_add_right_neg, ab_add_zero]
        exact ihm (fun i => g i.castSucc)
    have hfn : (fun k : Fin (n + 1) => F (Fin.last (n + 1)) k) =
        (fun k : Fin (n + 1) => A.neg (F k.castSucc (Fin.last n))) := funext hpair
    rw [hfn]
    exact hsum_neg (fun k : Fin (n + 1) => F k.castSucc (Fin.last n))

private def cechDiff (R : CommRing) (M : RMod R) {r : Nat} (f : Fin r → R.Carrier) (p : Nat) :
    AbHom (cechObj R M f p) (cechObj R M f (p + 1)) where
  toFun α tup :=
    abFinSum (locAbGrp R M (tupleProd R f tup)) fun j : Fin (p + 2) =>
      abAltSign (locAbGrp R M (tupleProd R f tup)) j.val
        ((locRes R M _ _ (f (tup j)) (tupleProd_eq_skipFin R f j tup)).toFun
          (α (fun idx => tup (skipFin j idx))))
  map_add α β := by
    funext tup
    dsimp only [cechObj]
    rw [← abFinSum_add]
    congr 1; funext j
    have h := (locRes R M (tupleProd R f (fun idx => tup (skipFin j idx))) (tupleProd R f tup)
      (f (tup j)) (tupleProd_eq_skipFin R f j tup)).map_add
      (α (fun idx => tup (skipFin j idx))) (β (fun idx => tup (skipFin j idx)))
    exact (congrArg (abAltSign (locAbGrp R M (tupleProd R f tup)) j.val) h).trans
      (abAltSign_add (locAbGrp R M (tupleProd R f tup)) j.val _ _)

private theorem skipFin_comm {p : Nat} (j : Fin (p + 3)) (k : Fin (p + 2)) (hkj : k.val < j.val)
    (idx : Fin (p + 1)) :
    skipFin j (skipFin k idx) =
      skipFin ⟨k.val, by omega⟩ (skipFin ⟨j.val - 1, by omega⟩ idx) := by
  dsimp only [skipFin]
  apply Fin.ext
  by_cases h1 : idx.val < k.val
  · have h2 : idx.val < j.val - 1 := by omega
    rw [if_pos h1, if_pos h2]
    dsimp only
    rw [if_pos (by omega), if_pos h1]
  · rw [if_neg h1]
    by_cases h2 : idx.val < j.val - 1
    · rw [if_pos h2]
      dsimp only
      rw [if_pos (by omega), if_neg h1]
    · rw [if_neg h2]
      dsimp only
      rw [if_neg (by omega), if_neg (by omega)]

private theorem cech_d_comp_d (R : CommRing) (M : RMod R) {r : Nat} (f : Fin r → R.Carrier)
    (p : Nat) (α : CechCochain R M f p) :
    (cechDiff R M f (p + 1)).toFun ((cechDiff R M f p).toFun α) = (cechObj R M f (p + 2)).zero := by
  funext tup
  dsimp only [cechDiff, cechObj]
  have hexp : ∀ j : Fin (p + 3),
      abAltSign (locAbGrp R M (tupleProd R f tup)) j.val
        ((locRes R M _ _ (f (tup j)) (tupleProd_eq_skipFin R f j tup)).toFun
          (abFinSum (locAbGrp R M (tupleProd R f (fun idx => tup (skipFin j idx)))) fun k : Fin (p + 2) =>
            abAltSign (locAbGrp R M (tupleProd R f (fun idx => tup (skipFin j idx)))) k.val
              ((locRes R M _ _ (f (tup (skipFin j k))) (tupleProd_eq_skipFin R f k (fun idx => tup (skipFin j idx)))).toFun
                (α (fun idx => tup (skipFin j (skipFin k idx))))))) =
      abFinSum (locAbGrp R M (tupleProd R f tup)) fun k : Fin (p + 2) =>
        abAltSign (locAbGrp R M (tupleProd R f tup)) (j.val + k.val)
          ((locRes R M _ _ (f (tup j)) (tupleProd_eq_skipFin R f j tup)).toFun
            ((locRes R M _ _ (f (tup (skipFin j k))) (tupleProd_eq_skipFin R f k (fun idx => tup (skipFin j idx)))).toFun
              (α (fun idx => tup (skipFin j (skipFin k idx)))))) := by
    intro j
    rw [abFinSum_hom]
    have hsign_sum : ∀ {m : Nat} (g : Fin m → (locAbGrp R M (tupleProd R f tup)).Carrier),
        abAltSign (locAbGrp R M (tupleProd R f tup)) j.val (abFinSum (locAbGrp R M (tupleProd R f tup)) g) =
        abFinSum (locAbGrp R M (tupleProd R f tup)) (fun i => abAltSign (locAbGrp R M (tupleProd R f tup)) j.val (g i)) := by
      intro m; induction m with
      | zero =>
        intro _; dsimp only [abFinSum, abAltSign]
        split
        · rfl
        · exact ab_neg_zero _
      | succ m ihm => intro g; dsimp only [abFinSum]; rw [abAltSign_add, ihm]
    rw [hsign_sum]
    congr 1; funext k
    rw [abAltSign_hom]
    dsimp only [abAltSign]
    by_cases hj : j.val % 2 = 0 <;> by_cases hk : k.val % 2 = 0
    · rw [if_pos hj, if_pos hk, if_pos (by omega)]
    · rw [if_pos hj, if_neg hk, if_neg (by omega)]
    · rw [if_neg hj, if_pos hk, if_neg (by omega)]
    · rw [if_neg hj, if_neg hk, if_pos (by omega), ab_neg_neg]
  have hfn : (fun j : Fin (p + 3) => abAltSign (locAbGrp R M (tupleProd R f tup)) j.val
      ((locRes R M _ _ (f (tup j)) (tupleProd_eq_skipFin R f j tup)).toFun
        (abFinSum (locAbGrp R M (tupleProd R f (fun idx => tup (skipFin j idx)))) fun k : Fin (p + 2) =>
          abAltSign (locAbGrp R M (tupleProd R f (fun idx => tup (skipFin j idx)))) k.val
            ((locRes R M _ _ (f (tup (skipFin j k))) (tupleProd_eq_skipFin R f k (fun idx => tup (skipFin j idx)))).toFun
              (α (fun idx => tup (skipFin j (skipFin k idx)))))))) =
    (fun j : Fin (p + 3) => abFinSum (locAbGrp R M (tupleProd R f tup)) fun k : Fin (p + 2) =>
      abAltSign (locAbGrp R M (tupleProd R f tup)) (j.val + k.val)
        ((locRes R M _ _ (f (tup j)) (tupleProd_eq_skipFin R f j tup)).toFun
          ((locRes R M _ _ (f (tup (skipFin j k))) (tupleProd_eq_skipFin R f k (fun idx => tup (skipFin j idx)))).toFun
            (α (fun idx => tup (skipFin j (skipFin k idx))))))) := funext hexp
  refine (congrArg (abFinSum (locAbGrp R M (tupleProd R f tup))) hfn).trans ?_
  apply abFinSum_double_cancel
  intro j k hkj
  have hpar : (j.val + k.val) % 2 ≠ (k.val + (j.val - 1)) % 2 := by omega
  have hterm : (locRes R M _ _ (f (tup j)) (tupleProd_eq_skipFin R f j tup)).toFun
      ((locRes R M _ _ (f (tup (skipFin j k))) (tupleProd_eq_skipFin R f k (fun idx => tup (skipFin j idx)))).toFun
        (α (fun idx => tup (skipFin j (skipFin k idx))))) =
    (locRes R M _ _ (f (tup ⟨k.val, by omega⟩)) (tupleProd_eq_skipFin R f ⟨k.val, by omega⟩ tup)).toFun
      ((locRes R M _ _ (f (tup (skipFin ⟨k.val, by omega⟩ ⟨j.val - 1, by omega⟩)))
        (tupleProd_eq_skipFin R f ⟨j.val - 1, by omega⟩ (fun idx => tup (skipFin ⟨k.val, by omega⟩ idx)))).toFun
        (α (fun idx => tup (skipFin ⟨k.val, by omega⟩ (skipFin ⟨j.val - 1, by omega⟩ idx))))) := by
    have htup_eq : (fun idx : Fin (p + 1) => tup (skipFin j (skipFin k idx))) =
        (fun idx : Fin (p + 1) => tup (skipFin ⟨k.val, by omega⟩ (skipFin ⟨j.val - 1, by omega⟩ idx))) :=
      funext fun idx => congrArg tup (skipFin_comm j k hkj idx)
    have h1 : skipFin j k = ⟨k.val, by omega⟩ := by
      dsimp only [skipFin]; rw [if_pos hkj]
    have h2 : skipFin ⟨k.val, by omega⟩ ⟨j.val - 1, by omega⟩ = j := by
      dsimp only [skipFin]; rw [if_neg (by omega)]; apply Fin.ext; dsimp only; omega
    obtain ⟨⟨m, d⟩, hrep⟩ := Quot.exists_rep (α (fun idx => tup (skipFin j (skipFin k idx))))
    have hrep2 : Quot.mk (LocRel R M (tupleProd R f (fun idx => tup (skipFin ⟨k.val, by omega⟩ (skipFin ⟨j.val - 1, by omega⟩ idx))))) (m, d) =
        α (fun idx => tup (skipFin ⟨k.val, by omega⟩ (skipFin ⟨j.val - 1, by omega⟩ idx))) := by
      rw [← htup_eq]; exact hrep
    rw [← hrep, ← hrep2]
    dsimp only [locRes]
    rw [h1, h2]
    congr 1
    exact Prod.ext (by rw [← M.mul_smul, ← M.mul_smul, R.mul_comm]) rfl
  rw [hterm]
  dsimp only [abAltSign]
  by_cases h1 : (j.val + k.val) % 2 = 0
  · rw [if_pos h1, if_neg (by omega), ab_neg_neg]
  · rw [if_neg h1, if_pos (by omega)]

private def cechComplex (R : CommRing) (M : RMod R) {r : Nat} (f : Fin r → R.Carrier) : CochainComplex where
  obj p := cechObj R M f p
  diff p := cechDiff R M f p
  d_comp_d p α := cech_d_comp_d R M f p α

/-! ### Unit-Ideal Power Lemma & Contracting Homotopy for Exactness -/

private theorem ring_add_pow_split (R : CommRing) (a b : R.Carrier) :
    ∀ (K M N : Nat), M + N ≤ K + 1 →
      ∃ x y : R.Carrier, ringPow R (R.add a b) K = R.add (R.mul x (ringPow R a M)) (R.mul y (ringPow R b N))
  | K, 0, _, _ => ⟨ringPow R (R.add a b) K, R.zero, by rw [ringPow, cr_mul_one, cr_zero_mul, cr_add_zero]⟩
  | K, _, 0, _ => ⟨R.zero, ringPow R (R.add a b) K, by rw [ringPow, cr_zero_mul, cr_mul_one, R.zero_add]⟩
  | 0, M + 1, N + 1, h => by omega
  | K + 1, M + 1, N + 1, h => by
    obtain ⟨x1, y1, h1⟩ := ring_add_pow_split R a b K M (N + 1) (by omega)
    obtain ⟨x2, y2, h2⟩ := ring_add_pow_split R a b K (M + 1) N (by omega)
    refine ⟨R.add x1 (R.mul x2 b), R.add (R.mul y1 a) y2, ?_⟩
    dsimp only [ringPow]
    rw [R.left_distrib]
    conv => lhs; lhs; rw [h1]
    conv => lhs; rhs; rw [h2]
    rw [cr_right_distrib, cr_right_distrib, cr_right_distrib, cr_right_distrib]
    have t1 : R.mul (R.mul x1 (ringPow R a M)) a = R.mul x1 (R.mul (ringPow R a M) a) := R.mul_assoc _ _ _
    have t2 : R.mul (R.mul x2 (R.mul (ringPow R a M) a)) b = R.mul (R.mul x2 b) (R.mul (ringPow R a M) a) := by
      rw [R.mul_assoc, R.mul_comm (R.mul (ringPow R a M) a) b, ← R.mul_assoc]
    have t3 : R.mul (R.mul y1 (R.mul (ringPow R b N) b)) a = R.mul (R.mul y1 a) (R.mul (ringPow R b N) b) := by
      rw [R.mul_assoc, R.mul_comm (R.mul (ringPow R b N) b) a, ← R.mul_assoc]
    have t4 : R.mul (R.mul y2 (ringPow R b N)) b = R.mul y2 (R.mul (ringPow R b N) b) := R.mul_assoc _ _ _
    dsimp only [ringPow]
    rw [t1, t2, t3, t4, R.add_assoc, ← R.add_assoc (R.mul (R.mul y1 a) _),
      R.add_comm (R.mul (R.mul y1 a) _) (R.mul (R.mul x2 b) _),
      R.add_assoc (R.mul (R.mul x2 b) _), ← R.add_assoc]

private theorem ringFinSum_mul_left (R : CommRing) (a : R.Carrier) :
    ∀ {n : Nat} (g : Fin n → R.Carrier),
      R.mul a (ringFinSum R g) = ringFinSum R (fun i => R.mul a (g i))
  | 0, _ => cr_mul_zero R a
  | n + 1, g => by dsimp only [ringFinSum]; rw [R.left_distrib, ringFinSum_mul_left R a]

private theorem unitCover_pow_gen (R : CommRing) :
    ∀ {r : Nat} (f c : Fin r → R.Carrier) (N : Nat),
      ∃ (K : Nat) (d : Fin r → R.Carrier),
        ringFinSum R (fun i => R.mul (d i) (ringPow R (f i) N)) =
        ringPow R (ringFinSum R (fun i => R.mul (c i) (f i))) K
  | 0, _, _, _ => ⟨1, fun i => Fin.elim0 i, by dsimp only [ringFinSum, ringPow]; exact (R.one_mul R.zero).symm⟩
  | r + 1, f, c, N => by
    obtain ⟨K1, d1, h1⟩ := unitCover_pow_gen R (fun i : Fin r => f i.castSucc) (fun i : Fin r => c i.castSucc) N
    obtain ⟨x, y, hxy⟩ := ring_add_pow_split R
      (ringFinSum R (fun i : Fin r => R.mul (c i.castSucc) (f i.castSucc)))
      (R.mul (c (Fin.last r)) (f (Fin.last r))) (K1 + N) K1 N (by omega)
    refine ⟨K1 + N, fun i => if h : i.val < r then R.mul x (d1 ⟨i.val, h⟩) else R.mul y (ringPow R (c (Fin.last r)) N), ?_⟩
    dsimp only [ringFinSum]
    rw [hxy, ← h1, ringFinSum_mul_left, ringPow_mul]
    have hpref : (fun i : Fin r => R.mul (if h : i.castSucc.val < r then R.mul x (d1 ⟨i.castSucc.val, h⟩)
          else R.mul y (ringPow R (c (Fin.last r)) N)) (ringPow R (f i.castSucc) N)) =
        (fun i : Fin r => R.mul x (R.mul (d1 i) (ringPow R (f i.castSucc) N))) := by
      funext i
      have hi : i.castSucc.val < r := i.isLt
      rw [dif_pos hi, R.mul_assoc]; rfl
    have hlast : ¬ (Fin.last r).val < r := by dsimp only [Fin.last]; omega
    rw [hpref, dif_neg hlast, R.mul_assoc]

private theorem unitCover_pow (R : CommRing) {r : Nat} (f : Fin r → R.Carrier)
    (hcov : IsUnitCover R f) (N : Nat) :
    ∃ d : Fin r → R.Carrier, ringFinSum R (fun i => R.mul (d i) (ringPow R (f i) N)) = R.one := by
  rcases hcov with ⟨c, hc⟩
  obtain ⟨K, d, hd⟩ := unitCover_pow_gen R f c N
  rw [hc, ringPow_one] at hd
  exact ⟨d, hd⟩

private theorem fin_tuple_max :
    ∀ (n r : Nat) (g : (Fin n → Fin r) → Nat), ∃ N : Nat, ∀ tup : Fin n → Fin r, g tup ≤ N
  | 0, r, g => ⟨g (fun i => Fin.elim0 i), fun tup => by
      have : tup = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
      rw [this]; omega⟩
  | n + 1, r, g => by
    have hrec : ∀ (k : Nat) (hk : k ≤ r),
        ∃ N : Nat, ∀ (tup : Fin (n + 1) → Fin r), (tup ⟨0, Nat.zero_lt_succ n⟩).val < k → g tup ≤ N := by
      intro k; induction k with
      | zero => intro _; exact ⟨0, fun _ h => by omega⟩
      | succ k ihk =>
        intro hk
        obtain ⟨N1, hN1⟩ := ihk (by omega)
        let f0 : Fin r := ⟨k, hk⟩
        obtain ⟨N2, hN2⟩ := fin_tuple_max n r (fun t => g (fun i => if h : i.val = 0 then f0 else t ⟨i.val - 1, by omega⟩))
        refine ⟨max N1 N2, fun tup htup => ?_⟩
        by_cases hlt : (tup ⟨0, Nat.zero_lt_succ n⟩).val < k
        · have := hN1 tup hlt; omega
        · have heq : tup ⟨0, Nat.zero_lt_succ n⟩ = f0 := Fin.ext (by dsimp only [f0]; omega)
          let t : Fin n → Fin r := fun i => tup ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
          have htup_eq : tup = (fun i => if h : i.val = 0 then f0 else t ⟨i.val - 1, by omega⟩) := by
            funext i; by_cases hi : i.val = 0
            · rw [dif_pos hi]; have : i = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hi; rw [this, heq]
            · rw [dif_neg hi]; dsimp only [t]; congr 1; apply Fin.ext; dsimp only; omega
          have := hN2 t
          rw [← htup_eq] at this
          omega
    obtain ⟨N, hN⟩ := hrec r (Nat.le_refl r)
    exact ⟨N, fun tup => hN tup (tup ⟨0, Nat.zero_lt_succ n⟩).isLt⟩

private def rmodFinSum {R : CommRing} (M : RMod R) : {n : Nat} → (Fin n → M.Carrier) → M.Carrier
  | 0, _ => M.zero
  | n + 1, f => M.add (rmodFinSum M (fun i : Fin n => f i.castSucc)) (f (Fin.last n))

private theorem rmodFinSum_smul {R : CommRing} (M : RMod R) (a : R.Carrier) :
    ∀ {n : Nat} (g : Fin n → M.Carrier),
      M.smul a (rmodFinSum M g) = rmodFinSum M (fun i => M.smul a (g i))
  | 0, _ => rmod_smul_zero M a
  | n + 1, g => by dsimp only [rmodFinSum]; rw [M.smul_add, rmodFinSum_smul M a]

private theorem rmodFinSum_smul_right {R : CommRing} (M : RMod R) (m : M.Carrier) :
    ∀ {n : Nat} (g : Fin n → R.Carrier),
      M.smul (ringFinSum R g) m = rmodFinSum M (fun i => M.smul (g i) m)
  | 0, _ => rmod_zero_smul M m
  | n + 1, g => by dsimp only [ringFinSum, rmodFinSum]; rw [M.add_smul, rmodFinSum_smul_right M m]

private theorem rmodFinSum_zero {R : CommRing} (M : RMod R) :
    ∀ {n : Nat}, rmodFinSum M (fun _ : Fin n => M.zero) = M.zero
  | 0 => rfl
  | n + 1 => by dsimp only [rmodFinSum]; rw [rmodFinSum_zero M, M.zero_add]

private theorem rmodFinSum_add {R : CommRing} (M : RMod R) :
    ∀ {n : Nat} (f g : Fin n → M.Carrier),
      rmodFinSum M (fun i => M.add (f i) (g i)) = M.add (rmodFinSum M f) (rmodFinSum M g)
  | 0, _, _ => (M.zero_add M.zero).symm
  | n + 1, f, g => by
    dsimp only [rmodFinSum]
    rw [rmodFinSum_add M (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [M.add_assoc, ← M.add_assoc (rmodFinSum M (fun i => g i.castSucc)),
      M.add_comm (rmodFinSum M (fun i => g i.castSucc)) (f (Fin.last n)),
      M.add_assoc (f (Fin.last n)), ← M.add_assoc]

private theorem rmodFinSum_swap {R : CommRing} (M : RMod R) :
    ∀ {m n : Nat} (F : Fin m → Fin n → M.Carrier),
      rmodFinSum M (fun i => rmodFinSum M (fun j => F i j)) =
      rmodFinSum M (fun j => rmodFinSum M (fun i => F i j))
  | 0, _, _ => (rmodFinSum_zero M).symm
  | m + 1, _, F => by
    dsimp only [rmodFinSum]
    rw [rmodFinSum_swap M (fun i j => F i.castSucc j), ← rmodFinSum_add]

private theorem loc_abFinSum_common_den (R : CommRing) (M : RMod R) (g : R.Carrier) (N : Nat) :
    ∀ {n : Nat} (num : Fin n → M.Carrier),
      abFinSum (locAbGrp R M g) (fun i => Quot.mk (LocRel R M g) (num i, N)) =
      Quot.mk (LocRel R M g) (rmodFinSum M num, N)
  | 0, _ => Quot.sound ⟨0, by
      dsimp only [rmodFinSum]
      rw [rmod_smul_zero, rmod_smul_zero, rmod_neg_zero, M.zero_add, rmod_smul_zero]⟩
  | n + 1, num => by
    dsimp only [abFinSum, rmodFinSum]
    rw [loc_abFinSum_common_den R M g N (fun i => num i.castSucc)]
    apply Quot.sound
    refine ⟨0, ?_⟩
    dsimp only [locAddRaw]
    rw [← M.smul_add, ← M.mul_smul, ← ringPow_add, rmod_add_right_neg, rmod_smul_zero]

private def rmodAltSign {R : CommRing} (M : RMod R) (j : Nat) (x : M.Carrier) : M.Carrier :=
  if j % 2 = 0 then x else M.neg x

private theorem loc_abAltSign (R : CommRing) (M : RMod R) (g : R.Carrier) (j : Nat)
    (m : M.Carrier) (k : Nat) :
    abAltSign (locAbGrp R M g) j (Quot.mk (LocRel R M g) (m, k)) =
    Quot.mk (LocRel R M g) (rmodAltSign M j m, k) := by
  by_cases h : j % 2 = 0 <;> (simp [abAltSign, rmodAltSign, h, locAbGrp]; rfl)

private theorem rmodAltSign_smul {R : CommRing} (M : RMod R) (j : Nat) (a : R.Carrier) (x : M.Carrier) :
    M.smul a (rmodAltSign M j x) = rmodAltSign M j (M.smul a x) := by
  dsimp only [rmodAltSign]; split
  · rfl
  · exact rmod_smul_neg M a x

private theorem part4_exact (R : CommRing) (M : RMod R) (r : Nat) (f : Fin r → R.Carrier)
    (hcov : IsUnitCover R f) :
    (∀ (m1 m2 : M.Carrier), cechAug R M f m1 = cechAug R M f m2 → m1 = m2) ∧
    (∀ (alpha : CechCochain R M f 0),
      (cechDiff R M f 0).toFun alpha = (cechObj R M f 1).zero ↔
      ∃ m : M.Carrier, cechAug R M f m = alpha) ∧
    (∀ p : Nat, CohomVanishes (cechComplex R M f) (p + 1)) := by
  have haug_inj : ∀ (m1 m2 : M.Carrier), cechAug R M f m1 = cechAug R M f m2 → m1 = m2 := by
    intro m1 m2 h
    have hex : ∀ i : Fin r, ∃ t : Nat, M.smul (ringPow R (f i) t) (M.add m1 (M.neg m2)) = M.zero := by
      intro i
      have hi := loc_quot_exact R M (tupleProd R f (fun _ => i)) (congrFun h (fun _ => i))
      rcases hi with ⟨t, ht⟩
      dsimp only [tupleProd, ringFinProd, ringPow] at ht
      rw [R.one_mul, M.one_smul, M.one_smul] at ht
      exact ⟨t, ht⟩
    let tf : (Fin 1 → Fin r) → Nat := fun tup => Classical.choose (hex (tup ⟨0, by decide⟩))
    obtain ⟨N, hN⟩ := fin_tuple_max 1 r tf
    obtain ⟨d, hd⟩ := unitCover_pow R f hcov N
    apply rmod_eq_of_sub_zero M
    rw [← M.one_smul (M.add m1 (M.neg m2)), ← hd, rmodFinSum_smul_right]
    have hzero : (fun i : Fin r => M.smul (R.mul (d i) (ringPow R (f i) N)) (M.add m1 (M.neg m2))) =
        fun _ => M.zero := by
      funext i
      have hle : tf (fun _ => i) ≤ N := hN (fun _ => i)
      have hspec := Classical.choose_spec (hex i)
      have hN_eq : N = (N - tf (fun _ => i)) + tf (fun _ => i) := by omega
      rw [hN_eq, ringPow_add, M.mul_smul, M.mul_smul, hspec, rmod_smul_zero, rmod_smul_zero]
    rw [hzero, rmodFinSum_zero]
  refine ⟨haug_inj, ?_, ?_⟩
  · -- ker(d^0) = im(cechAug)
    intro α
    constructor
    · intro hd0
      have hrep : ∀ tup : Fin 1 → Fin r, ∃ p : M.Carrier × Nat, α tup = Quot.mk (LocRel R M (tupleProd R f tup)) p :=
        fun tup => let ⟨p, hp⟩ := Quot.exists_rep (α tup); ⟨p, hp.symm⟩
      obtain ⟨N0, hN0⟩ := fin_tuple_max 1 r (fun tup => (Classical.choose (hrep tup)).2)
      let num0 : (Fin 1 → Fin r) → M.Carrier := fun tup =>
        M.smul (ringPow R (tupleProd R f tup) (N0 - (Classical.choose (hrep tup)).2))
          (Classical.choose (hrep tup)).1
      have hα_eq0 : ∀ tup : Fin 1 → Fin r, α tup = Quot.mk (LocRel R M (tupleProd R f tup)) (num0 tup, N0) := by
        intro tup
        rw [Classical.choose_spec (hrep tup)]
        apply Quot.sound
        refine ⟨0, ?_⟩
        dsimp only [num0]
        have hle := hN0 tup
        rw [← M.mul_smul, ← ringPow_add, show (Classical.choose (hrep tup)).2 + (N0 - (Classical.choose (hrep tup)).2) = N0 by omega,
          rmod_add_right_neg, rmod_smul_zero]
      -- Now use `d^0 α = 0` to get common annihilator power `T`
      have hkill : ∀ tup : Fin 2 → Fin r, ∃ t : Nat,
          M.smul (ringPow R (tupleProd R f tup) t)
            (M.add (M.smul (ringPow R (f (tup ⟨0, by decide⟩)) N0) (num0 (fun _ => tup ⟨1, by decide⟩)))
              (M.neg (M.smul (ringPow R (f (tup ⟨1, by decide⟩)) N0) (num0 (fun _ => tup ⟨0, by decide⟩))))) = M.zero := by
        intro tup
        have h0 := congrFun hd0 tup
        dsimp only [cechDiff, cechObj] at h0
        have hfn : (fun j : Fin 2 =>
            abAltSign (locAbGrp R M (tupleProd R f tup)) j.val
              ((locRes R M _ _ (f (tup j)) (tupleProd_eq_skipFin R f j tup)).toFun
                (α (fun idx => tup (skipFin j idx))))) =
          (fun j : Fin 2 =>
            Quot.mk (LocRel R M (tupleProd R f tup))
              (rmodAltSign M j.val (M.smul (ringPow R (f (tup j)) N0)
                (num0 (fun idx => tup (skipFin j idx)))), N0)) := by
          funext j; rw [hα_eq0]; dsimp only [locRes]; exact loc_abAltSign R M _ j.val _ N0
        rw [hfn, loc_abFinSum_common_den] at h0
        obtain ⟨t, ht⟩ := loc_quot_exact R M (tupleProd R f tup) h0
        dsimp only [ringPow, rmodFinSum, rmodAltSign, Fin.last, Fin.castSucc, Fin.castAdd, Fin.castLE] at ht
        rw [M.one_smul, rmod_smul_zero, rmod_neg_zero, rmod_add_zero, M.zero_add] at ht
        have hs0 : (fun idx : Fin 1 => tup (skipFin ⟨0, by decide⟩ idx)) = (fun _ => tup ⟨1, by decide⟩) := by
          funext idx; rcases idx with ⟨iv, hiv⟩; match iv, hiv with | 0, _ => rfl
        have hs1 : (fun idx : Fin 1 => tup (skipFin ⟨1, by decide⟩ idx)) = (fun _ => tup ⟨0, by decide⟩) := by
          funext idx; rcases idx with ⟨iv, hiv⟩; match iv, hiv with | 0, _ => rfl
        rw [if_pos (by decide), if_neg (by decide), hs0, hs1] at ht
        exact ⟨t, ht⟩
      obtain ⟨T, hT⟩ := fin_tuple_max 2 r (fun tup => Classical.choose (hkill tup))
      let N := N0 + T
      let num : Fin r → M.Carrier := fun i => M.smul (ringPow R (f i) T) (num0 (fun _ => i))
      have hα_eq : ∀ i : Fin r, α (fun _ => i) = Quot.mk (LocRel R M (tupleProd R f (fun _ => i))) (num i, N) := by
        intro i
        rw [hα_eq0]
        apply Quot.sound
        refine ⟨0, ?_⟩
        dsimp only [num, N, tupleProd, ringFinProd]
        rw [R.one_mul, ← M.mul_smul (ringPow R (f i) N0), ← ringPow_add, rmod_add_right_neg, rmod_smul_zero]
      have hcompat : ∀ i j : Fin r, M.smul (ringPow R (f i) N) (num j) = M.smul (ringPow R (f j) N) (num i) := by
        intro i j
        let tup : Fin 2 → Fin r := fun k => if k.val = 0 then i else j
        have hle : Classical.choose (hkill tup) ≤ T := hT tup
        have hspec := Classical.choose_spec (hkill tup)
        have hT_eq : T = (T - Classical.choose (hkill tup)) + Classical.choose (hkill tup) := by omega
        have h0 := congrArg (M.smul (ringPow R (tupleProd R f tup) (T - Classical.choose (hkill tup)))) hspec
        rw [rmod_smul_zero, ← M.mul_smul, ← ringPow_add, ← hT_eq] at h0
        have htp : tupleProd R f tup = R.mul (f i) (f j) := by
          dsimp only [tupleProd, ringFinProd, tup, Fin.last, Fin.castSucc, Fin.castAdd, Fin.castLE]
          rw [R.one_mul]; rfl
        rw [htp, ringPow_mul, M.smul_add, rmod_smul_neg] at h0
        have he1 : M.smul (R.mul (ringPow R (f i) T) (ringPow R (f j) T))
            (M.smul (ringPow R (f i) N0) (num0 (fun _ => j))) = M.smul (ringPow R (f i) N) (num j) := by
          dsimp only [num, N]
          rw [← M.mul_smul (R.mul (ringPow R (f i) T) (ringPow R (f j) T)),
            R.mul_assoc, R.mul_comm (ringPow R (f j) T), ← R.mul_assoc,
            ← ringPow_add, Nat.add_comm T N0, M.mul_smul]
        have he2 : M.smul (R.mul (ringPow R (f i) T) (ringPow R (f j) T))
            (M.smul (ringPow R (f j) N0) (num0 (fun _ => i))) = M.smul (ringPow R (f j) N) (num i) := by
          dsimp only [num, N]
          rw [← M.mul_smul (R.mul (ringPow R (f i) T) (ringPow R (f j) T)),
            R.mul_assoc, ← ringPow_add, Nat.add_comm T N0,
            R.mul_comm (ringPow R (f i) T), M.mul_smul]
        dsimp only [tup] at h0
        simp only [ite_true, Nat.one_ne_zero, ite_false] at h0
        rw [he1, he2] at h0
        exact rmod_eq_of_sub_zero M h0
      obtain ⟨d, hd⟩ := unitCover_pow R f hcov N
      let m : M.Carrier := rmodFinSum M (fun j : Fin r => M.smul (d j) (num j))
      refine ⟨m, funext fun tup => ?_⟩
      have htup_eq : tup = fun _ => tup ⟨0, by decide⟩ := funext fun k => by
        rcases k with ⟨kv, hkv⟩; match kv, hkv with | 0, _ => rfl
      rw [htup_eq, hα_eq]
      dsimp only [cechAug]
      apply Quot.sound
      refine ⟨0, ?_⟩
      dsimp only [tupleProd, ringFinProd, ringPow]
      rw [R.one_mul, M.one_smul, rmodFinSum_smul]
      have hsum : rmodFinSum M (fun j : Fin r => M.smul (ringPow R (f (tup ⟨0, by decide⟩)) N) (M.smul (d j) (num j))) =
          num (tup ⟨0, by decide⟩) := by
        have hfn : (fun j : Fin r => M.smul (ringPow R (f (tup ⟨0, by decide⟩)) N) (M.smul (d j) (num j))) =
            (fun j : Fin r => M.smul (R.mul (d j) (ringPow R (f j) N)) (num (tup ⟨0, by decide⟩))) := by
          funext j
          rw [← M.mul_smul, R.mul_comm _ (d j), M.mul_smul, hcompat (tup ⟨0, by decide⟩) j, ← M.mul_smul]
        rw [hfn, ← rmodFinSum_smul_right, hd, M.one_smul]
      rw [hsum, M.one_smul, rmod_add_right_neg]
    · rintro ⟨m, rfl⟩
      funext tup
      let q : (locAbGrp R M (tupleProd R f tup)).Carrier :=
        Quot.mk (LocRel R M (tupleProd R f tup)) (M.smul R.one m, 0)
      change (locAbGrp R M (tupleProd R f tup)).add
          ((locAbGrp R M (tupleProd R f tup)).add (locAbGrp R M (tupleProd R f tup)).zero q)
          ((locAbGrp R M (tupleProd R f tup)).neg q) =
        (locAbGrp R M (tupleProd R f tup)).zero
      rw [(locAbGrp R M _).zero_add, (locAbGrp R M _).add_comm, (locAbGrp R M _).add_left_neg]
  · -- CohomVanishes (cechComplex R M f) (p + 1)
    intro p α hd
    have hrep : ∀ tup : Fin (p + 2) → Fin r,
        ∃ q : M.Carrier × Nat, α tup = Quot.mk (LocRel R M (tupleProd R f tup)) q :=
      fun tup => let ⟨q, hq⟩ := Quot.exists_rep (α tup); ⟨q, hq.symm⟩
    obtain ⟨N0, hN0⟩ := fin_tuple_max (p + 2) r (fun tup => (Classical.choose (hrep tup)).2)
    let num0 : (Fin (p + 2) → Fin r) → M.Carrier := fun tup =>
      M.smul (ringPow R (tupleProd R f tup) (N0 - (Classical.choose (hrep tup)).2))
        (Classical.choose (hrep tup)).1
    have hα_eq0 : ∀ tup : Fin (p + 2) → Fin r,
        α tup = Quot.mk (LocRel R M (tupleProd R f tup)) (num0 tup, N0) := by
      intro tup
      rw [Classical.choose_spec (hrep tup)]
      apply Quot.sound
      refine ⟨0, ?_⟩
      dsimp only [num0]
      have hle := hN0 tup
      rw [← M.mul_smul, ← ringPow_add,
        show (Classical.choose (hrep tup)).2 + (N0 - (Classical.choose (hrep tup)).2) = N0 by omega,
        rmod_add_right_neg, rmod_smul_zero]
    have hkill : ∀ tup : Fin (p + 3) → Fin r, ∃ t : Nat,
        M.smul (ringPow R (tupleProd R f tup) t)
          (rmodFinSum M fun j : Fin (p + 3) =>
            rmodAltSign M j.val (M.smul (ringPow R (f (tup j)) N0)
              (num0 (fun idx => tup (skipFin j idx))))) = M.zero := by
      intro tup
      have h0 := congrFun hd tup
      dsimp only [cechComplex, cechDiff, cechObj] at h0
      have hfn : (fun j : Fin (p + 3) =>
          abAltSign (locAbGrp R M (tupleProd R f tup)) j.val
            ((locRes R M _ _ (f (tup j)) (tupleProd_eq_skipFin R f j tup)).toFun
              (α (fun idx => tup (skipFin j idx))))) =
        (fun j : Fin (p + 3) =>
          Quot.mk (LocRel R M (tupleProd R f tup))
            (rmodAltSign M j.val (M.smul (ringPow R (f (tup j)) N0)
              (num0 (fun idx => tup (skipFin j idx)))), N0)) := by
        funext j
        rw [hα_eq0]
        dsimp only [locRes]
        exact loc_abAltSign R M _ j.val _ N0
      rw [hfn, loc_abFinSum_common_den] at h0
      obtain ⟨t, ht⟩ := loc_quot_exact R M (tupleProd R f tup) h0
      dsimp only [ringPow] at ht
      rw [M.one_smul, rmod_smul_zero, rmod_neg_zero, rmod_add_zero] at ht
      exact ⟨t, ht⟩
    obtain ⟨T, hT⟩ := fin_tuple_max (p + 3) r (fun tup => Classical.choose (hkill tup))
    let N := N0 + T
    let num : (Fin (p + 2) → Fin r) → M.Carrier := fun tup =>
      M.smul (ringPow R (tupleProd R f tup) T) (num0 tup)
    have hα_eq : ∀ tup : Fin (p + 2) → Fin r,
        α tup = Quot.mk (LocRel R M (tupleProd R f tup)) (num tup, N) := by
      intro tup
      rw [hα_eq0]
      apply Quot.sound
      refine ⟨0, ?_⟩
      dsimp only [num, N]
      rw [← M.mul_smul (ringPow R (tupleProd R f tup) N0), ← ringPow_add, rmod_add_right_neg, rmod_smul_zero]
    have hcoc_num : ∀ tup : Fin (p + 3) → Fin r,
        rmodFinSum M (fun j : Fin (p + 3) =>
          rmodAltSign M j.val (M.smul (ringPow R (f (tup j)) N)
            (num (fun idx => tup (skipFin j idx))))) = M.zero := by
      intro tup
      have hle : Classical.choose (hkill tup) ≤ T := hT tup
      have hspec := Classical.choose_spec (hkill tup)
      have hT_eq : T = (T - Classical.choose (hkill tup)) + Classical.choose (hkill tup) := by omega
      have h0 := congrArg (M.smul (ringPow R (tupleProd R f tup) (T - Classical.choose (hkill tup)))) hspec
      rw [rmod_smul_zero, ← M.mul_smul, ← ringPow_add, ← hT_eq, rmodFinSum_smul] at h0
      rw [← h0]
      congr 1; funext j
      rw [rmodAltSign_smul]
      congr 1
      dsimp only [num, N]
      rw [tupleProd_eq_skipFin R f j tup, ringPow_mul, ringPow_add,
        ← M.mul_smul, ← M.mul_smul, ← M.mul_smul, ← M.mul_smul]
      congr 1
      congr 1
      rw [R.mul_comm (R.mul (ringPow R (f (tup j)) N0) (ringPow R (f (tup j)) T)),
        R.mul_comm (ringPow R (f (tup j)) N0), ← R.mul_assoc]
    obtain ⟨d, hd_cov⟩ := unitCover_pow R f hcov N
    let consTup : ∀ {m : Nat}, Fin r → (Fin m → Fin r) → (Fin (m + 1) → Fin r) :=
      fun i tup k => if h : k.val = 0 then i else tup ⟨k.val - 1, by omega⟩
    let β : CechCochain R M f p := fun tup =>
      Quot.mk (LocRel R M (tupleProd R f tup))
        (rmodFinSum M (fun i : Fin r => M.smul (d i) (num (consTup i tup))), N)
    refine ⟨β, funext fun tup => ?_⟩
    rw [hα_eq]
    dsimp only [cechComplex, cechDiff]
    have hfn : (fun j : Fin (p + 2) =>
        abAltSign (locAbGrp R M (tupleProd R f tup)) j.val
          ((locRes R M _ _ (f (tup j)) (tupleProd_eq_skipFin R f j tup)).toFun
            (β (fun idx => tup (skipFin j idx))))) =
      (fun j : Fin (p + 2) =>
        Quot.mk (LocRel R M (tupleProd R f tup))
          (rmodAltSign M j.val (M.smul (ringPow R (f (tup j)) N)
            (rmodFinSum M (fun i : Fin r => M.smul (d i) (num (consTup i (fun idx => tup (skipFin j idx))))))), N)) := by
      funext j
      dsimp only [β, locRes]
      exact loc_abAltSign R M _ j.val _ N
    rw [hfn, loc_abFinSum_common_den]
    congr 1
    refine Prod.ext ?_ rfl
    -- Show `∑_j (-1)^j f_{tup j}^N ∑_i d_i num(cons i (tup ∘ skipFin j)) = num tup`
    have hcoc_i : ∀ i : Fin r,
        M.smul (ringPow R (f i) N) (num tup) =
        rmodFinSum M (fun j : Fin (p + 2) =>
          rmodAltSign M j.val (M.smul (ringPow R (f (tup j)) N)
            (num (consTup i (fun idx => tup (skipFin j idx)))))) := by
      intro i
      have hc := hcoc_num (consTup i tup)
      -- Peel off `j = 0` from `rmodFinSum` over `Fin (p + 3)`!
      have hpeel : ∀ {m : Nat} (g : Fin (m + 1) → M.Carrier),
          rmodFinSum M g = M.add (g ⟨0, Nat.zero_lt_succ m⟩) (rmodFinSum M (fun k : Fin m => g k.succ)) := by
        intro m; induction m with
        | zero => intro g; dsimp only [rmodFinSum, Fin.last]; rw [M.zero_add, rmod_add_zero]
        | succ m ihm =>
          intro g
          change M.add (rmodFinSum M (fun k : Fin (m + 1) => g k.castSucc)) (g (Fin.last (m + 1))) =
            M.add (g ⟨0, Nat.zero_lt_succ (m + 1)⟩)
              (M.add (rmodFinSum M (fun k : Fin m => g k.castSucc.succ)) (g (Fin.last m).succ))
          rw [ihm (fun k => g k.castSucc), M.add_assoc]; rfl
      rw [hpeel] at hc
      have hj0 : consTup i tup ⟨0, Nat.zero_lt_succ (p + 2)⟩ = i := rfl
      have hskip0 : (fun idx : Fin (p + 2) => consTup i tup (skipFin ⟨0, Nat.zero_lt_succ (p + 2)⟩ idx)) = tup := by
        funext idx; dsimp only [consTup, skipFin]
        have h1 : ¬ idx.val < 0 := by omega
        have h2 : ¬ idx.val + 1 = 0 := by omega
        rw [if_neg h1, dif_neg h2]; rfl
      have hskipS : ∀ j : Fin (p + 2),
          (fun idx : Fin (p + 2) => consTup i tup (skipFin j.succ idx)) =
          consTup i (fun idx => tup (skipFin j idx)) := by
        intro j; funext idx; dsimp only [consTup, skipFin, Fin.succ]
        by_cases h0 : idx.val = 0
        · rw [if_pos (by omega), dif_pos h0, dif_pos h0]
        · rw [dif_neg h0]
          by_cases h1 : idx.val < j.val + 1
          · rw [if_pos h1, dif_neg h0, if_pos (by omega)]
          · have h2 : ¬ idx.val + 1 = 0 := by omega
            have h3 : ¬ idx.val - 1 < j.val := by omega
            rw [if_neg h1, dif_neg h2, if_neg h3]
            congr 1; apply Fin.ext; dsimp only; omega
      rw [hj0, hskip0] at hc
      dsimp only [rmodAltSign] at hc
      rw [if_pos (by decide)] at hc
      have hneg_sum : ∀ {m : Nat} (g : Fin m → M.Carrier),
          rmodFinSum M (fun j => M.neg (g j)) = M.neg (rmodFinSum M g) := by
        intro m; induction m with
        | zero => intro _; exact (rmod_neg_zero M).symm
        | succ m ihm => intro g; dsimp only [rmodFinSum]; rw [ihm, rmod_neg_add]
      have htail : (fun j : Fin (p + 2) =>
          (if j.succ.val % 2 = 0 then M.smul (ringPow R (f (consTup i tup j.succ)) N)
              (num (fun idx => consTup i tup (skipFin j.succ idx)))
            else M.neg (M.smul (ringPow R (f (consTup i tup j.succ)) N)
              (num (fun idx => consTup i tup (skipFin j.succ idx)))))) =
        (fun j : Fin (p + 2) =>
          M.neg (rmodAltSign M j.val (M.smul (ringPow R (f (tup j)) N)
            (num (consTup i (fun idx => tup (skipFin j idx))))))) := by
        funext j
        rw [hskipS j]
        have hct : consTup i tup j.succ = tup j := by dsimp only [consTup, Fin.succ]; rw [dif_neg (by omega)]; rfl
        rw [hct]
        dsimp only [rmodAltSign, Fin.succ]
        by_cases hj : j.val % 2 = 0
        · rw [if_pos hj, if_neg (by omega)]
        · rw [if_neg hj, if_pos (by omega)]
          have hnn : ∀ x : M.Carrier, M.neg (M.neg x) = x := by
            intro x; have h := M.add_left_neg (M.neg x)
            have h2 := congrArg (fun t => M.add t x) h
            rw [M.add_assoc, M.add_left_neg, rmod_add_zero, M.zero_add] at h2; exact h2
          exact (hnn _).symm
      rw [htail, hneg_sum] at hc
      exact rmod_eq_of_sub_zero M hc
    calc
      rmodFinSum M (fun j : Fin (p + 2) =>
        rmodAltSign M j.val (M.smul (ringPow R (f (tup j)) N)
          (rmodFinSum M (fun i : Fin r => M.smul (d i) (num (consTup i (fun idx => tup (skipFin j idx))))))))
      _ = rmodFinSum M (fun j : Fin (p + 2) =>
            rmodFinSum M (fun i : Fin r =>
              M.smul (d i) (rmodAltSign M j.val (M.smul (ringPow R (f (tup j)) N)
                (num (consTup i (fun idx => tup (skipFin j idx)))))))) := by
        congr 1; funext j
        rw [rmodFinSum_smul]
        have hsign_sum : ∀ {m : Nat} (g : Fin m → M.Carrier),
            rmodAltSign M j.val (rmodFinSum M g) = rmodFinSum M (fun i => rmodAltSign M j.val (g i)) := by
          intro m; induction m with
          | zero =>
            intro _; dsimp only [rmodFinSum, rmodAltSign]
            by_cases h : j.val % 2 = 0
            · rw [if_pos h]
            · rw [if_neg h]; exact rmod_neg_zero M
          | succ m ihm =>
            intro g; dsimp only [rmodFinSum]
            by_cases h : j.val % 2 = 0
            · dsimp only [rmodAltSign]; rw [if_pos h, if_pos h]
              have := ihm (fun i => g i.castSucc); dsimp only [rmodAltSign] at this; rw [if_pos h] at this
              rw [this]
            · dsimp only [rmodAltSign]; rw [if_neg h, if_neg h]
              have := ihm (fun i => g i.castSucc); dsimp only [rmodAltSign] at this; rw [if_neg h] at this
              rw [rmod_neg_add, this]
        refine (hsign_sum _).trans ?_
        congr 1; funext i
        rw [rmodAltSign_smul]
        congr 1
        rw [← M.mul_smul, R.mul_comm (ringPow R (f (tup j)) N) (d i), M.mul_smul]
      _ = rmodFinSum M (fun i : Fin r =>
            M.smul (d i) (rmodFinSum M (fun j : Fin (p + 2) =>
              rmodAltSign M j.val (M.smul (ringPow R (f (tup j)) N)
                (num (consTup i (fun idx => tup (skipFin j idx)))))))) := by
        rw [rmodFinSum_swap]
        congr 1; funext i
        rw [rmodFinSum_smul]
      _ = rmodFinSum M (fun i : Fin r => M.smul (R.mul (d i) (ringPow R (f i) N)) (num tup)) := by
        congr 1; funext i
        rw [← hcoc_i i, M.mul_smul]
      _ = (num tup, N).1 := by
        rw [← rmodFinSum_smul_right, hd_cov, M.one_smul]

private theorem part4 (R : CommRing) (M : RMod R) (r : Nat) (f : Fin r → R.Carrier)
    (hcov : IsUnitCover R f) :
    ∃ (C : CochainComplex) (locGrp : ∀ (g : R.Carrier), AbGrp),
      (∀ (g : R.Carrier), (locGrp g).Carrier = LocMod R M g) ∧
      (∀ (g : R.Carrier) (eqg : (locGrp g).Carrier = LocMod R M g),
        (eqg ▸ (locGrp g).zero : LocMod R M g) = Quot.mk (LocRel R M g) (M.zero, 0)) ∧
      (∀ (g : R.Carrier) (eqg : (locGrp g).Carrier = LocMod R M g) (m1 m2 : M.Carrier) (k1 k2 : Nat),
        (eqg ▸ (locGrp g).add (eqg.symm ▸ (Quot.mk (LocRel R M g) (m1, k1) : LocMod R M g))
                              (eqg.symm ▸ (Quot.mk (LocRel R M g) (m2, k2) : LocMod R M g)) : LocMod R M g) =
        Quot.mk (LocRel R M g) (locAddRaw R M g (m1, k1) (m2, k2))) ∧
      (∀ p : Nat, (C.obj p).Carrier = CechCochain R M f p) ∧
      (∀ (p : Nat) (eqp : (C.obj p).Carrier = CechCochain R M f p)
         (eqp1 : (C.obj (p + 1)).Carrier = CechCochain R M f (p + 1))
         (alpha : CechCochain R M f p) (tup : Fin (p + 2) → Fin r)
         (eqt : (locGrp (tupleProd R f tup)).Carrier = LocMod R M (tupleProd R f tup))
         (reps : Fin (p + 2) → M.Carrier × Nat),
        (∀ j : Fin (p + 2),
          alpha (fun idx => tup (skipFin j idx)) =
          Quot.mk (LocRel R M (tupleProd R f (fun idx => tup (skipFin j idx)))) (reps j)) →
        (eqp1 ▸ (C.diff p).toFun (eqp.symm ▸ alpha) : CechCochain R M f (p + 1)) tup =
        (eqt ▸ abFinSum (locGrp (tupleProd R f tup))
          (fun j : Fin (p + 2) =>
            abAltSign (locGrp (tupleProd R f tup)) j.val
              (eqt.symm ▸ (Quot.mk (LocRel R M (tupleProd R f tup))
                (M.smul (ringPow R (f (tup j)) (reps j).2) (reps j).1, (reps j).2) :
                  LocMod R M (tupleProd R f tup)))) : LocMod R M (tupleProd R f tup))) ∧
      (∀ (m1 m2 : M.Carrier),
        cechAug R M f m1 = cechAug R M f m2 → m1 = m2) ∧
      (∀ (alpha : CechCochain R M f 0) (eq0 : (C.obj 0).Carrier = CechCochain R M f 0),
        (C.diff 0).toFun (eq0.symm ▸ alpha) = (C.obj 1).zero ↔
        ∃ m : M.Carrier, cechAug R M f m = alpha) ∧
      (∀ p : Nat, CohomVanishes C (p + 1)) := by
  have hex := part4_exact R M r f hcov
  refine ⟨cechComplex R M f, locAbGrp R M, fun _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ _ => rfl,
    fun _ => rfl, ?_, hex.1, fun α _ => hex.2.1 α, hex.2.2⟩
  intro p _ _ alpha tup _ reps hreps
  dsimp only [cechComplex, cechDiff]
  congr 1; funext j
  rw [hreps j]
  rfl

end OMA_mo_260687_Proof

theorem OMA.solution : type_of% @OMA.S_mo_260687.main :=
  ⟨OMA_mo_260687_Proof.part1,
   OMA_mo_260687_Proof.part2,
   ⟨OMA_mo_260687_Proof.part3_Q_inj,
    fun i p hses hF1 => OMA_mo_260687_Proof.part3_gamma_exact i p hses hF1,
    ⟨⟨rfl, rfl⟩, fun h => Nat.noConfusion h.2⟩,
    OMA_mo_260687_Proof.part3_witness⟩,
   OMA_mo_260687_Proof.part4⟩
