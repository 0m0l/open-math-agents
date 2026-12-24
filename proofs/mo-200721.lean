import OMAStatements.S_mo_200721

namespace OMA.P_mo_200721

open OMA.S_mo_200721

/-!
# Purely Constructive Proof of MO 200721: Goldie's Theorem for Semigroups

Axioms used: `['propext', 'Quot.sound']` (zero `Classical.choice`).
-/

section GroupHelpers

private theorem g_mul_inv_cancel_left (G : Group) (a b : G.Carrier) :
    G.mul (G.inv a) (G.mul a b) = b := by
  rw [← G.mul_assoc, G.inv_mul, G.one_mul]

private theorem g_inv_mul_cancel_left (G : Group) (a b : G.Carrier) :
    G.mul a (G.mul (G.inv a) b) = b := by
  rw [← G.mul_assoc, G.mul_inv, G.one_mul]

private theorem g_mul_inv_cancel_right (G : Group) (a b : G.Carrier) :
    G.mul (G.mul a b) (G.inv b) = a := by
  rw [G.mul_assoc, G.mul_inv, G.mul_one]

private theorem g_inv_mul_cancel_right (G : Group) (a b : G.Carrier) :
    G.mul (G.mul a (G.inv b)) b = a := by
  rw [G.mul_assoc, G.inv_mul, G.mul_one]

private theorem g_mul_cancel_left (G : Group) {a b c : G.Carrier}
    (h : G.mul a b = G.mul a c) : b = c := by
  have h1 := congrArg (G.mul (G.inv a)) h
  rw [g_mul_inv_cancel_left, g_mul_inv_cancel_left] at h1
  exact h1

private theorem g_mul_cancel_right (G : Group) {a b c : G.Carrier}
    (h : G.mul b a = G.mul c a) : b = c := by
  have h1 := congrArg (fun x => G.mul x (G.inv a)) h
  rw [g_mul_inv_cancel_right, g_mul_inv_cancel_right] at h1
  exact h1

private theorem g_eq_inv_of_mul_eq_one (G : Group) {a b : G.Carrier}
    (h : G.mul a b = G.one) : a = G.inv b := by
  have h1 := congrArg (fun x => G.mul x (G.inv b)) h
  rw [g_mul_inv_cancel_right, G.one_mul] at h1
  exact h1

private theorem g_inv_mul_eq (G : Group) (a b : G.Carrier) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  symm
  apply g_eq_inv_of_mul_eq_one
  rw [G.mul_assoc, ← G.mul_assoc (G.inv a), G.inv_mul, G.one_mul, G.inv_mul]

end GroupHelpers

section Part1

private theorem groupInv_unique (S : Semigroup) (a b c : S.Carrier)
    (hb : IsGroupInv S a b) (hc : IsGroupInv S a c) : b = c := by
  rcases hb with ⟨hab, hba, hcomm_b⟩
  rcases hc with ⟨hac, hca, hcomm_c⟩
  have heq : S.mul a b = S.mul a c := by
    calc
      S.mul a b = S.mul (S.mul (S.mul a c) a) b := by rw [hac]
      _ = S.mul (S.mul (S.mul c a) a) b := by rw [hcomm_c]
      _ = S.mul c (S.mul a (S.mul a b)) := by rw [S.mul_assoc, S.mul_assoc]
      _ = S.mul c (S.mul a (S.mul b a)) := by rw [hcomm_b]
      _ = S.mul c (S.mul (S.mul a b) a) := by rw [S.mul_assoc]
      _ = S.mul c a := by rw [hab]
      _ = S.mul a c := by rw [hcomm_c]
  calc
    b = S.mul (S.mul b a) b := hba.symm
    _ = S.mul (S.mul a b) b := by rw [hcomm_b]
    _ = S.mul (S.mul a c) b := by rw [heq]
    _ = S.mul (S.mul c a) b := by rw [hcomm_c]
    _ = S.mul c (S.mul a b) := by rw [S.mul_assoc]
    _ = S.mul c (S.mul a c) := by rw [heq]
    _ = S.mul (S.mul c a) c := by rw [S.mul_assoc]
    _ = c := hca

private theorem isGroupElem_imp_isSquareCancellable (S : Semigroup) (a : S.Carrier)
    (h : IsGroupElem S a) : IsSquareCancellable S a := by
  rcases h with ⟨b, hab, _, hcomm⟩
  have hba2 : S.mul b (S.mul a a) = a := by
    rw [← S.mul_assoc, ← hcomm, hab]
  have ha2b : S.mul (S.mul a a) b = a := by
    rw [S.mul_assoc, hcomm, ← S.mul_assoc, hab]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y hxy
    have h1 := congrArg (S.mul b) hxy
    rw [← S.mul_assoc b (S.mul a a) x, ← S.mul_assoc b (S.mul a a) y, hba2] at h1
    exact h1
  · intro x y hxy
    have h1 := congrArg (fun z => S.mul z b) hxy
    rw [S.mul_assoc x (S.mul a a) b, S.mul_assoc y (S.mul a a) b, ha2b] at h1
    exact h1
  · intro x hx
    have h1 := congrArg (S.mul b) hx
    rw [← S.mul_assoc b (S.mul a a) x, hba2] at h1
    exact h1
  · intro x hx
    have h1 := congrArg (fun z => S.mul z b) hx
    rw [S.mul_assoc x (S.mul a a) b, ha2b] at h1
    exact h1

private theorem isSquareCancellable_of_injective_hom {S T : Semigroup} (f : SemigroupHom S T)
    (hInj : ∀ x y, f.toFun x = f.toFun y → x = y) {a : S.Carrier}
    (h : IsSquareCancellable T (f.toFun a)) : IsSquareCancellable S a := by
  rcases h with ⟨h1, h2, h3, h4⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y hxy
    apply hInj
    rw [f.map_mul, f.map_mul]
    apply h1
    simp only [← f.map_mul]
    exact congrArg f.toFun hxy
  · intro x y hxy
    apply hInj
    rw [f.map_mul, f.map_mul]
    apply h2
    simp only [← f.map_mul]
    exact congrArg f.toFun hxy
  · intro x hx
    apply hInj
    rw [f.map_mul]
    apply h3
    simp only [← f.map_mul]
    exact congrArg f.toFun hx
  · intro x hx
    apply hInj
    rw [f.map_mul]
    apply h4
    simp only [← f.map_mul]
    exact congrArg f.toFun hx

private theorem rees_isGroupInv (G : Group) (I Λ : Type) (P : Λ → I → Option G.Carrier)
    (i : I) (g p : G.Carrier) (l : Λ) (hp : P l i = some p) :
    IsGroupInv (reesMatrixSemigroup G.toSemigroup I Λ P).toSemigroup
      (some (i, g, l))
      (some (i, G.mul (G.mul (G.inv p) (G.inv g)) (G.inv p), l)) := by
  have hab : reesMul G.toSemigroup P (some (i, g, l))
      (some (i, G.mul (G.mul (G.inv p) (G.inv g)) (G.inv p), l)) = some (i, G.inv p, l) := by
    simp only [reesMul, hp]
    congr 1
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    calc
      G.mul (G.mul g p) (G.mul (G.mul (G.inv p) (G.inv g)) (G.inv p))
        = G.mul (G.mul g (G.mul p (G.inv p))) (G.mul (G.inv g) (G.inv p)) := by
            simp only [G.mul_assoc]
      _ = G.mul g (G.mul (G.inv g) (G.inv p)) := by rw [G.mul_inv, G.mul_one]
      _ = G.inv p := g_inv_mul_cancel_left G g (G.inv p)
  have hba : reesMul G.toSemigroup P
      (some (i, G.mul (G.mul (G.inv p) (G.inv g)) (G.inv p), l)) (some (i, g, l)) =
      some (i, G.inv p, l) := by
    simp only [reesMul, hp]
    congr 1
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    calc
      G.mul (G.mul (G.mul (G.mul (G.inv p) (G.inv g)) (G.inv p)) p) g
        = G.mul (G.mul (G.inv p) (G.inv g)) g := by rw [g_inv_mul_cancel_right]
      _ = G.inv p := g_inv_mul_cancel_right G (G.inv p) g
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [reesMatrixSemigroup]
    rw [hab]
    simp only [reesMul, hp]
    congr 1
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    rw [G.inv_mul, G.one_mul]
  · dsimp only [reesMatrixSemigroup]
    rw [hba]
    simp only [reesMul, hp]
    congr 1
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    rw [G.inv_mul, G.one_mul]
  · dsimp only [reesMatrixSemigroup]
    rw [hab, hba]

private theorem rees_isGroupElem_iff (G : Group) (I Λ : Type) (P : Λ → I → Option G.Carrier)
    (i : I) (g : G.Carrier) (l : Λ) :
    IsGroupElem (reesMatrixSemigroup G.toSemigroup I Λ P).toSemigroup (some (i, g, l)) ↔
      ∃ p : G.Carrier, P l i = some p := by
  constructor
  · rintro ⟨b, hab, _, hcomm⟩
    cases b with
    | none =>
        have h : (none : Option (I × G.Carrier × Λ)) = some (i, g, l) := hab
        cases h
    | some b =>
        rcases b with ⟨j, h, m⟩
        dsimp only [reesMatrixSemigroup, reesMul] at hab hcomm
        cases hlj : P l j with
        | none =>
            rw [hlj] at hab
            cases hab
        | some p1 =>
            rw [hlj] at hab hcomm
            cases hmi : P m i with
            | none =>
                rw [hmi] at hcomm
                cases hcomm
            | some p2 =>
                rw [hmi] at hcomm
                have hpair := Option.some.inj hcomm
                have hij : i = j := congrArg Prod.fst hpair
                subst hij
                exact ⟨p1, hlj⟩
  · rintro ⟨p, hp⟩
    exact ⟨some (i, G.mul (G.mul (G.inv p) (G.inv g)) (G.inv p), l),
      rees_isGroupInv G I Λ P i g p l hp⟩

private theorem rees_isRegular (G : Group) (I Λ : Type) (P : Λ → I → Option G.Carrier)
    (hP : IsRegularMatrix P) :
    IsRegular (reesMatrixSemigroup G.toSemigroup I Λ P).toSemigroup := by
  intro a
  cases a with
  | none => exact ⟨none, rfl⟩
  | some a =>
      rcases a with ⟨i, g, l⟩
      rcases hP.1 l with ⟨j, p, hp⟩
      rcases hP.2 i with ⟨m, q, hq⟩
      refine ⟨some (j, G.mul (G.mul (G.inv p) (G.inv g)) (G.inv q), m), ?_⟩
      dsimp only [reesMatrixSemigroup, reesMul]
      simp only [hp, hq]
      congr 1
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      calc
        G.mul (G.mul (G.mul (G.mul g p) (G.mul (G.mul (G.inv p) (G.inv g)) (G.inv q))) q) g
          = G.mul (G.mul (G.mul g (G.mul p (G.inv p))) (G.mul (G.inv g) (G.mul (G.inv q) q))) g := by
              simp only [G.mul_assoc]
        _ = G.mul (G.mul g (G.inv g)) g := by rw [G.mul_inv, G.inv_mul, G.mul_one, G.mul_one]
        _ = g := by rw [G.mul_inv, G.one_mul]

private theorem rees_isZeroSimple (G : Group) (I Λ : Type) (i0 : I) (l0 : Λ)
    (P : Λ → I → Option G.Carrier) (hP : IsRegularMatrix P) :
    IsZeroSimple (reesMatrixSemigroup G.toSemigroup I Λ P) := by
  constructor
  · rcases hP.1 l0 with ⟨i, p, hp⟩
    refine ⟨some (i0, G.one, l0), some (i, G.one, l0), ?_⟩
    dsimp only [reesMatrixSemigroup, reesMul]
    simp only [hp]
    intro h
    cases h
  · intro a b ha
    cases a with
    | none => exact False.elim (ha rfl)
    | some a =>
        rcases a with ⟨i, g, l⟩
        cases b with
        | none => exact ⟨none, none, rfl⟩
        | some b =>
            rcases b with ⟨j, h, m⟩
            rcases hP.2 i with ⟨l1, p1, hp1⟩
            rcases hP.1 l with ⟨i2, p2, hp2⟩
            refine ⟨some (j, G.mul (G.mul (G.mul h (G.inv p2)) (G.inv g)) (G.inv p1), l1),
              some (i2, G.one, m), ?_⟩
            dsimp only [reesMatrixSemigroup, reesMul]
            simp only [hp1, hp2]
            congr 1
            refine Prod.ext rfl (Prod.ext ?_ rfl)
            rw [G.mul_one]
            calc
              G.mul (G.mul (G.mul (G.mul (G.mul (G.mul h (G.inv p2)) (G.inv g)) (G.inv p1)) p1) g) p2
                = G.mul (G.mul (G.mul h (G.inv p2)) (G.inv g)) (G.mul g p2) := by
                    rw [g_inv_mul_cancel_right, G.mul_assoc]
              _ = G.mul (G.mul h (G.inv p2)) p2 := by
                    rw [G.mul_assoc (G.mul h (G.inv p2)), g_mul_inv_cancel_left]
              _ = h := g_inv_mul_cancel_right G h p2

private theorem rees_hasPrimitiveIdempotents (G : Group) (I Λ : Type)
    (P : Λ → I → Option G.Carrier) :
    HasPrimitiveIdempotents (reesMatrixSemigroup G.toSemigroup I Λ P) := by
  intro e f he hf hee hff hef hfe
  cases e with
  | none => exact False.elim (he rfl)
  | some e =>
      rcases e with ⟨i, g, l⟩
      cases f with
      | none => exact False.elim (hf rfl)
      | some f =>
          rcases f with ⟨j, h, m⟩
          dsimp only [reesMatrixSemigroup, reesMul] at hef hfe hee hff
          cases hlj : P l j with
          | none => rw [hlj] at hef; cases hef
          | some r =>
              rw [hlj] at hef
              have hm : m = l := congrArg (fun x => x.2.2) (Option.some.inj hef)
              rcases hm.symm with rfl
              cases hli : P l i with
              | none => rw [hli] at hee; cases hee
              | some p =>
                  rw [hli] at hee hfe
                  have hj : j = i := congrArg Prod.fst (Option.some.inj hfe)
                  subst hj
                  rw [hli] at hff
                  have hg : G.mul (G.mul g p) g = g :=
                    congrArg (fun x => x.2.1) (Option.some.inj hee)
                  have hh : G.mul (G.mul h p) h = h :=
                    congrArg (fun x => x.2.1) (Option.some.inj hff)
                  have hgp : G.mul g p = G.one := by
                    apply g_mul_cancel_right G (a := g)
                    rw [G.one_mul]
                    exact hg
                  have hhp : G.mul h p = G.one := by
                    apply g_mul_cancel_right G (a := h)
                    rw [G.one_mul]
                    exact hh
                  have hgh : g = h := by
                    rw [g_eq_inv_of_mul_eq_one G hgp, g_eq_inv_of_mul_eq_one G hhp]
                  rw [hgh]

end Part1

section Part2_Ore

private inductive WordEq (S : Semigroup) :
    List (S.Carrier × Bool) → List (S.Carrier × Bool) → Prop
  | refl (w : List (S.Carrier × Bool)) : WordEq S w w
  | symm {u v} : WordEq S u v → WordEq S v u
  | trans {u v w} : WordEq S u v → WordEq S v w → WordEq S u w
  | append {u1 u2 v1 v2} : WordEq S u1 u2 → WordEq S v1 v2 → WordEq S (u1 ++ v1) (u2 ++ v2)
  | mul (a b : S.Carrier) : WordEq S [(a, true), (b, true)] [(S.mul a b, true)]
  | mul_inv (a : S.Carrier) : WordEq S [(a, true), (a, false)] []
  | inv_mul (a : S.Carrier) : WordEq S [(a, false), (a, true)] []

private def wordInv {S : Semigroup} : List (S.Carrier × Bool) → List (S.Carrier × Bool)
  | [] => []
  | (a, b) :: t => wordInv t ++ [(a, !b)]

private theorem wordInv_append {S : Semigroup} (u v : List (S.Carrier × Bool)) :
    wordInv (S := S) (u ++ v) = wordInv (S := S) v ++ wordInv (S := S) u := by
  induction u with
  | nil => simp [wordInv]
  | cons x t ih =>
      rcases x with ⟨a, b⟩
      simp [wordInv, ih, List.append_assoc]

private theorem wordEq_inv_mul_pair (S : Semigroup) (a b : S.Carrier) :
    WordEq S [(b, false), (a, false)] [(S.mul a b, false)] := by
  have h1 : WordEq S [(b, false), (a, false)]
      ([(b, false), (a, false)] ++ [(S.mul a b, true), (S.mul a b, false)]) := by
    simpa using WordEq.append (WordEq.refl [(b, false), (a, false)])
      (WordEq.symm (WordEq.mul_inv (S.mul a b)))
  have h2 : WordEq S ([(b, false), (a, false)] ++ [(S.mul a b, true), (S.mul a b, false)])
      ([(b, false), (a, false)] ++ ([(a, true), (b, true)] ++ [(S.mul a b, false)])) := by
    apply WordEq.append (WordEq.refl _)
    exact WordEq.append (WordEq.symm (WordEq.mul a b)) (WordEq.refl _)
  have h3 : WordEq S ([(b, false)] ++ ([(a, false), (a, true)] ++ ([(b, true), (S.mul a b, false)])))
      ([(b, false)] ++ ([] ++ [(b, true), (S.mul a b, false)])) := by
    apply WordEq.append (WordEq.refl _)
    exact WordEq.append (WordEq.inv_mul a) (WordEq.refl _)
  have h4 : WordEq S ([(b, false), (b, true)] ++ [(S.mul a b, false)])
      ([] ++ [(S.mul a b, false)]) :=
    WordEq.append (WordEq.inv_mul b) (WordEq.refl _)
  exact WordEq.trans h1 (WordEq.trans h2 (WordEq.trans h3 h4))

private theorem wordInv_respects {S : Semigroup} {u v : List (S.Carrier × Bool)}
    (h : WordEq S u v) : WordEq S (wordInv (S := S) u) (wordInv (S := S) v) := by
  induction h with
  | refl w => exact WordEq.refl _
  | symm _ ih => exact WordEq.symm ih
  | trans _ _ ih1 ih2 => exact WordEq.trans ih1 ih2
  | append _ _ ih1 ih2 =>
      rw [wordInv_append, wordInv_append]
      exact WordEq.append ih2 ih1
  | mul a b =>
      simpa [wordInv] using wordEq_inv_mul_pair S a b
  | mul_inv a =>
      simpa [wordInv] using WordEq.mul_inv (S := S) a
  | inv_mul a =>
      simpa [wordInv] using WordEq.inv_mul (S := S) a

private theorem wordEq_mul_wordInv (S : Semigroup) (w : List (S.Carrier × Bool)) :
    WordEq S (w ++ wordInv (S := S) w) [] := by
  induction w with
  | nil => exact WordEq.refl []
  | cons x t ih =>
      rcases x with ⟨a, b⟩
      change WordEq S ([(a, b)] ++ (t ++ (wordInv (S := S) t ++ [(a, !b)]))) []
      have h1 : WordEq S ([(a, b)] ++ ((t ++ wordInv (S := S) t) ++ [(a, !b)]))
          ([(a, b)] ++ ([] ++ [(a, !b)])) := by
        apply WordEq.append (WordEq.refl _)
        exact WordEq.append ih (WordEq.refl _)
      have h2 : WordEq S [(a, b), (a, !b)] [] := by
        cases b
        · exact WordEq.inv_mul a
        · exact WordEq.mul_inv a
      have hassoc : [(a, b)] ++ (t ++ (wordInv (S := S) t ++ [(a, !b)])) =
          [(a, b)] ++ ((t ++ wordInv (S := S) t) ++ [(a, !b)]) := by
        simp [List.append_assoc]
      rw [hassoc]
      exact WordEq.trans h1 (by simpa using h2)

private theorem wordEq_wordInv_mul (S : Semigroup) (w : List (S.Carrier × Bool)) :
    WordEq S (wordInv (S := S) w ++ w) [] := by
  induction w with
  | nil => exact WordEq.refl []
  | cons x t ih =>
      rcases x with ⟨a, b⟩
      change WordEq S ((wordInv (S := S) t ++ [(a, !b)]) ++ ([(a, b)] ++ t)) []
      have hassoc : (wordInv (S := S) t ++ [(a, !b)]) ++ ([(a, b)] ++ t) =
          wordInv (S := S) t ++ ([(a, !b), (a, b)] ++ t) := by
        simp [List.append_assoc]
      rw [hassoc]
      have hstep : WordEq S [(a, !b), (a, b)] [] := by
        cases b
        · exact WordEq.mul_inv a
        · exact WordEq.inv_mul a
      have h1 : WordEq S (wordInv (S := S) t ++ ([(a, !b), (a, b)] ++ t))
          (wordInv (S := S) t ++ ([] ++ t)) := by
        apply WordEq.append (WordEq.refl _)
        exact WordEq.append hstep (WordEq.refl _)
      exact WordEq.trans h1 (by simpa using ih)

private def oreGroup (S : Semigroup) : Group where
  Carrier := Quot (WordEq S)
  mul := Quot.lift₂ (fun u v => Quot.mk (WordEq S) (u ++ v))
    (fun _ _ _ h => Quot.sound (WordEq.append (WordEq.refl _) h))
    (fun _ _ _ h => Quot.sound (WordEq.append h (WordEq.refl _)))
  mul_assoc := fun a b c => by
    induction a using Quot.ind with
    | _ u =>
        induction b using Quot.ind with
        | _ v =>
            induction c using Quot.ind with
            | _ w =>
                exact congrArg (Quot.mk (WordEq S)) (List.append_assoc u v w)
  one := Quot.mk (WordEq S) []
  inv := Quot.lift (fun u => Quot.mk (WordEq S) (wordInv (S := S) u))
    (fun _ _ h => Quot.sound (wordInv_respects h))
  one_mul := fun a => by
    induction a using Quot.ind with
    | _ u => exact congrArg (Quot.mk (WordEq S)) (List.nil_append u)
  mul_one := fun a => by
    induction a using Quot.ind with
    | _ u => exact congrArg (Quot.mk (WordEq S)) (List.append_nil u)
  inv_mul := fun a => by
    induction a using Quot.ind with
    | _ u => exact Quot.sound (wordEq_wordInv_mul S u)
  mul_inv := fun a => by
    induction a using Quot.ind with
    | _ u => exact Quot.sound (wordEq_mul_wordInv S u)

private def oreEmbed (S : Semigroup) : SemigroupHom S (oreGroup S).toSemigroup where
  toFun a := Quot.mk (WordEq S) [(a, true)]
  map_mul a b := (Quot.sound (WordEq.mul a b)).symm

private theorem ore_normal_form (S : Semigroup) (s0 : S.Carrier) (hOre : IsLeftOre S)
    (g : (oreGroup S).Carrier) :
    ∃ a b : S.Carrier,
      g = (oreGroup S).mul ((oreGroup S).inv ((oreEmbed S).toFun a)) ((oreEmbed S).toFun b) := by
  induction g using Quot.ind with
  | _ w =>
      induction w with
      | nil =>
          refine ⟨s0, s0, ?_⟩
          exact ((oreGroup S).inv_mul ((oreEmbed S).toFun s0)).symm
      | cons x tl ih =>
          rcases ih with ⟨a, b, htl⟩
          rcases x with ⟨c, sign⟩
          have hsplit : Quot.mk (WordEq S) ((c, sign) :: tl) =
              (oreGroup S).mul (Quot.mk (WordEq S) [(c, sign)]) (Quot.mk (WordEq S) tl) := rfl
          rw [hsplit, htl]
          cases sign with
          | true =>
              rcases hOre c a with ⟨u, v, huv⟩
              have huvG : (oreGroup S).mul ((oreEmbed S).toFun u) ((oreEmbed S).toFun c) =
                  (oreGroup S).mul ((oreEmbed S).toFun v) ((oreEmbed S).toFun a) := by
                rw [← (oreEmbed S).map_mul, ← (oreEmbed S).map_mul, huv]
              have hca : (oreGroup S).mul ((oreEmbed S).toFun c)
                  ((oreGroup S).inv ((oreEmbed S).toFun a)) =
                  (oreGroup S).mul ((oreGroup S).inv ((oreEmbed S).toFun u))
                    ((oreEmbed S).toFun v) := by
                apply g_mul_cancel_left (oreGroup S) (a := (oreEmbed S).toFun u)
                rw [g_inv_mul_cancel_left, ← (oreGroup S).mul_assoc, huvG, g_mul_inv_cancel_right]
              refine ⟨u, S.mul v b, ?_⟩
              have hc : Quot.mk (WordEq S) [(c, true)] = (oreEmbed S).toFun c := rfl
              rw [hc, ← (oreGroup S).mul_assoc, hca, (oreGroup S).mul_assoc, ← (oreEmbed S).map_mul]
          | false =>
              refine ⟨S.mul a c, b, ?_⟩
              have hcInv : Quot.mk (WordEq S) [(c, false)] =
                  (oreGroup S).inv ((oreEmbed S).toFun c) := rfl
              rw [hcInv, ← (oreGroup S).mul_assoc, ← g_inv_mul_eq (oreGroup S),
                ← (oreEmbed S).map_mul]

private def orePairRel (S : Semigroup) (p q : S.Carrier × S.Carrier) : Prop :=
  ∃ u v : S.Carrier, S.mul u p.1 = S.mul v q.1 ∧ S.mul u p.2 = S.mul v q.2

private theorem orePairRel_refl (S : Semigroup) (s0 : S.Carrier) (p : S.Carrier × S.Carrier) :
    orePairRel S p p :=
  ⟨s0, s0, rfl, rfl⟩

private theorem orePairRel_symm {S : Semigroup} {p q : S.Carrier × S.Carrier}
    (h : orePairRel S p q) : orePairRel S q p := by
  rcases h with ⟨u, v, h1, h2⟩
  exact ⟨v, u, h1.symm, h2.symm⟩

private theorem orePairRel_trans {S : Semigroup} (hOre : IsLeftOre S)
    {p q r : S.Carrier × S.Carrier}
    (hpq : orePairRel S p q) (hqr : orePairRel S q r) : orePairRel S p r := by
  rcases hpq with ⟨u1, v1, h1a, h1b⟩
  rcases hqr with ⟨u2, v2, h2a, h2b⟩
  rcases hOre v1 u2 with ⟨w1, w2, hw⟩
  refine ⟨S.mul w1 u1, S.mul w2 v2, ?_, ?_⟩
  · rw [S.mul_assoc, h1a, ← S.mul_assoc, hw, S.mul_assoc, h2a, ← S.mul_assoc]
  · rw [S.mul_assoc, h1b, ← S.mul_assoc, hw, S.mul_assoc, h2b, ← S.mul_assoc]

private theorem orePairRel_scale_left (S : Semigroup) (s0 u : S.Carrier)
    (a b : S.Carrier) : orePairRel S (a, b) (S.mul u a, S.mul u b) := by
  refine ⟨S.mul s0 u, s0, ?_, ?_⟩
  · rw [S.mul_assoc]
  · rw [S.mul_assoc]

private def oreEval (S : Semigroup) :
    List (S.Carrier × Bool) → (S.Carrier × S.Carrier) → (S.Carrier × S.Carrier) → Prop
  | [], p, q => orePairRel S p q
  | (s, true) :: tl, (a, b), q => oreEval S tl (a, S.mul b s) q
  | (s, false) :: tl, (a, b), q =>
      ∃ u v : S.Carrier, S.mul u b = S.mul v s ∧ oreEval S tl (S.mul u a, v) q

private theorem oreEval_respects_left {S : Semigroup} (s0 : S.Carrier) (hOre : IsLeftOre S)
    (w : List (S.Carrier × Bool)) :
    ∀ {p1 p2 q : S.Carrier × S.Carrier},
      orePairRel S p1 p2 → oreEval S w p1 q → oreEval S w p2 q := by
  induction w with
  | nil =>
      intro p1 p2 q hp h1
      exact orePairRel_trans hOre (orePairRel_symm hp) h1
  | cons x tl ih =>
      rcases x with ⟨s, sign⟩
      intro p1 p2 q hp h1
      rcases p1 with ⟨a1, b1⟩
      rcases p2 with ⟨a2, b2⟩
      cases sign with
      | true =>
          apply ih _ h1
          rcases hp with ⟨u, v, ha, hb⟩
          exact ⟨u, v, ha, by dsimp only; rw [← S.mul_assoc, hb, S.mul_assoc]⟩
      | false =>
          rcases h1 with ⟨u, v, hub, htl⟩
          rcases hp with ⟨u0, v0, ha0, hb0⟩
          dsimp only at ha0 hb0
          rcases hOre u u0 with ⟨w1, w2, hw⟩
          refine ⟨S.mul w2 v0, S.mul w1 v, ?_, ?_⟩
          · rw [S.mul_assoc, ← hb0, ← S.mul_assoc, ← hw, S.mul_assoc, hub, ← S.mul_assoc]
          · apply ih _ htl
            refine ⟨S.mul s0 w1, s0, ?_, ?_⟩
            · dsimp only
              rw [S.mul_assoc, ← S.mul_assoc w1, hw, S.mul_assoc w2, ha0, ← S.mul_assoc w2]
            · dsimp only
              rw [S.mul_assoc]

private theorem oreEval_append {S : Semigroup} (s0 : S.Carrier) (hOre : IsLeftOre S)
    (w1 w2 : List (S.Carrier × Bool)) :
    ∀ p q : S.Carrier × S.Carrier,
      oreEval S (w1 ++ w2) p q ↔ ∃ r, oreEval S w1 p r ∧ oreEval S w2 r q := by
  induction w1 with
  | nil =>
      intro p q
      constructor
      · intro h
        exact ⟨p, orePairRel_refl S s0 p, h⟩
      · rintro ⟨r, hpr, hrq⟩
        exact oreEval_respects_left s0 hOre w2 (orePairRel_symm hpr) hrq
  | cons x tl ih =>
      rcases x with ⟨s, sign⟩
      intro p q
      rcases p with ⟨a, b⟩
      cases sign with
      | true =>
          exact ih (a, S.mul b s) q
      | false =>
          constructor
          · rintro ⟨u, v, hub, htl⟩
            rcases (ih (S.mul u a, v) q).1 htl with ⟨r, hr1, hr2⟩
            exact ⟨r, ⟨u, v, hub, hr1⟩, hr2⟩
          · rintro ⟨r, ⟨u, v, hub, hr1⟩, hr2⟩
            exact ⟨u, v, hub, (ih (S.mul u a, v) q).2 ⟨r, hr1, hr2⟩⟩

private theorem oreEval_wordEq {S : Semigroup} (s0 : S.Carrier)
    (hCanc : IsCancellative S) (hOre : IsLeftOre S)
    {w1 w2 : List (S.Carrier × Bool)} (h : WordEq S w1 w2) :
    ∀ p q : S.Carrier × S.Carrier, oreEval S w1 p q ↔ oreEval S w2 p q := by
  induction h with
  | refl _ => intro p q; exact Iff.rfl
  | symm _ ih => intro p q; exact (ih p q).symm
  | trans _ _ ih1 ih2 => intro p q; exact (ih1 p q).trans (ih2 p q)
  | append _ _ ih1 ih2 =>
      intro p q
      rw [oreEval_append s0 hOre, oreEval_append s0 hOre]
      constructor
      · rintro ⟨r, h1, h2⟩; exact ⟨r, (ih1 p r).1 h1, (ih2 r q).1 h2⟩
      · rintro ⟨r, h1, h2⟩; exact ⟨r, (ih1 p r).2 h1, (ih2 r q).2 h2⟩
  | mul a b =>
      intro p q
      rcases p with ⟨x, y⟩
      simp only [oreEval, S.mul_assoc]
  | mul_inv a =>
      intro p q
      rcases p with ⟨x, y⟩
      dsimp only [oreEval]
      constructor
      · rintro ⟨u, v, huv, hrel⟩
        have huv' : S.mul u y = v := by
          apply hCanc.2 a
          rw [S.mul_assoc]
          exact huv
        rw [← huv'] at hrel
        exact orePairRel_trans hOre (orePairRel_scale_left S s0 u x y) hrel
      · intro hrel
        refine ⟨s0, S.mul s0 y, (S.mul_assoc s0 y a).symm, ?_⟩
        exact orePairRel_trans hOre (orePairRel_symm (orePairRel_scale_left S s0 s0 x y)) hrel
  | inv_mul a =>
      intro p q
      rcases p with ⟨x, y⟩
      dsimp only [oreEval]
      constructor
      · rintro ⟨u, v, huv, hrel⟩
        rw [← huv] at hrel
        exact orePairRel_trans hOre (orePairRel_scale_left S s0 u x y) hrel
      · intro hrel
        rcases hOre y a with ⟨u, v, huv⟩
        refine ⟨u, v, huv, ?_⟩
        rw [← huv]
        exact orePairRel_trans hOre (orePairRel_symm (orePairRel_scale_left S s0 u x y)) hrel

private theorem oreEmbed_injective (S : Semigroup) (s0 : S.Carrier)
    (hCanc : IsCancellative S) (hOre : IsLeftOre S) :
    ∀ x y : S.Carrier, (oreEmbed S).toFun x = (oreEmbed S).toFun y → x = y := by
  let evalQ : (oreGroup S).Carrier → (S.Carrier × S.Carrier) → (S.Carrier × S.Carrier) → Prop :=
    Quot.lift (oreEval S) (fun _ _ h =>
      funext (fun p => funext (fun q => propext (oreEval_wordEq s0 hCanc hOre h p q))))
  intro x y hxy
  have h1 : evalQ ((oreEmbed S).toFun x) (s0, s0) (s0, S.mul s0 x) :=
    orePairRel_refl S s0 (s0, S.mul s0 x)
  rw [hxy] at h1
  rcases h1 with ⟨u, v, h1a, h1b⟩
  dsimp only at h1a h1b
  have huv : u = v := hCanc.2 s0 u v h1a
  subst huv
  rw [← S.mul_assoc, ← S.mul_assoc] at h1b
  exact (hCanc.1 (S.mul u s0) y x h1b).symm

end Part2_Ore

section Part3

private theorem zero_isSquareCancellable (S : Semigroup0) :
    IsSquareCancellable S.toSemigroup S.zero := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y _; rw [S.zero_mul, S.zero_mul]
  · intro x y _; rw [S.mul_zero, S.mul_zero]
  · intro x _; rw [S.zero_mul]
  · intro x _; rw [S.mul_zero]

private theorem groupInv_zero_eq_zero (Q : Semigroup0) {aInv : Q.Carrier}
    (h : IsGroupInv Q.toSemigroup Q.zero aInv) : aInv = Q.zero := by
  have h1 := h.2.1
  rw [Q.mul_zero, Q.zero_mul] at h1
  exact h1.symm

private theorem rees_groupInv_coords (G : Group) (I Λ : Type) (P : Λ → I → Option G.Carrier)
    {i : I} {g : G.Carrier} {l : Λ} {aInv : Option (I × G.Carrier × Λ)}
    (hInv : IsGroupInv (reesMatrixSemigroup G.toSemigroup I Λ P).toSemigroup
      (some (i, g, l)) aInv) :
    ∃ p : G.Carrier, P l i = some p ∧
      aInv = some (i, G.mul (G.mul (G.inv p) (G.inv g)) (G.inv p), l) := by
  rcases (rees_isGroupElem_iff G I Λ P i g l).1 ⟨aInv, hInv⟩ with ⟨p, hp⟩
  refine ⟨p, hp, ?_⟩
  exact groupInv_unique (reesMatrixSemigroup G.toSemigroup I Λ P).toSemigroup
    (some (i, g, l)) aInv
    (some (i, G.mul (G.mul (G.inv p) (G.inv g)) (G.inv p), l))
    hInv (rees_isGroupInv G I Λ P i g p l hp)

private theorem rees_mul_groupInv_eq (G : Group) (I Λ : Type) (P : Λ → I → Option G.Carrier)
    {i : I} {g p : G.Carrier} {l : Λ} (hp : P l i = some p) :
    (reesMatrixSemigroup G.toSemigroup I Λ P).mul (some (i, g, l))
      (some (i, G.mul (G.mul (G.inv p) (G.inv g)) (G.inv p), l)) = some (i, G.inv p, l) := by
  dsimp only [reesMatrixSemigroup, reesMul]
  simp only [hp]
  congr 1
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  calc
    G.mul (G.mul g p) (G.mul (G.mul (G.inv p) (G.inv g)) (G.inv p))
      = G.mul (G.mul g (G.mul p (G.inv p))) (G.mul (G.inv g) (G.inv p)) := by
          simp only [G.mul_assoc]
    _ = G.mul g (G.mul (G.inv g) (G.inv p)) := by rw [G.mul_inv, G.mul_one]
    _ = G.inv p := g_inv_mul_cancel_left G g (G.inv p)

private theorem groupInv_sq (S : Semigroup) {a b : S.Carrier}
    (h : IsGroupInv S a b) :
    IsGroupInv S (S.mul a a) (S.mul b b) ∧
    S.mul (S.mul (S.mul a a) (S.mul b b)) a = a ∧
    S.mul (S.mul b b) (S.mul a a) = S.mul b a := by
  rcases h with ⟨h1, h2, hcomm⟩
  have haabb : S.mul (S.mul a a) (S.mul b b) = S.mul a b := by
    calc
      S.mul (S.mul a a) (S.mul b b)
        = S.mul a (S.mul (S.mul a b) b) := by rw [S.mul_assoc, S.mul_assoc]
      _ = S.mul a (S.mul (S.mul b a) b) := by rw [hcomm]
      _ = S.mul a b := by rw [h2]
  have hbbaa : S.mul (S.mul b b) (S.mul a a) = S.mul b a := by
    calc
      S.mul (S.mul b b) (S.mul a a)
        = S.mul b (S.mul (S.mul b a) a) := by rw [S.mul_assoc, S.mul_assoc]
      _ = S.mul b (S.mul (S.mul a b) a) := by rw [← hcomm]
      _ = S.mul b a := by rw [h1]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, hbbaa⟩
  · rw [haabb, ← S.mul_assoc, h1]
  · rw [hbbaa, ← S.mul_assoc, h2]
  · rw [haabb, hbbaa, hcomm]
  · rw [haabb, h1]

private theorem part3a_structure (S : Semigroup0) (G : Group) (I Λ : Type)
    (P : Λ → I → Option G.Carrier)
    (ι : Semigroup0Hom S (reesMatrixSemigroup G.toSemigroup I Λ P))
    (hP : IsRegularMatrix P)
    (hOrd : IsLeftOrder S (reesMatrixSemigroup G.toSemigroup I Λ P) ι) :
    let Q := reesMatrixSemigroup G.toSemigroup I Λ P
    IsStraightLeftOrder S Q ι ∧
    IsZeroPrime S ∧
    (∀ (i : I) (l : Λ), ∃ (s : S.Carrier) (g : G.Carrier), ι.toFun s = some (i, g, l)) ∧
    (∀ (i : I) (l : Λ) (p : G.Carrier), P l i = some p →
      ∀ (a b : S.Carrier) (ga gb : G.Carrier),
        ι.toFun a = some (i, ga, l) → ι.toFun b = some (i, gb, l) →
        ∃ (u v : S.Carrier) (gu gv : G.Carrier),
          ι.toFun u = some (i, gu, l) ∧ ι.toFun v = some (i, gv, l) ∧
          S.mul u a = S.mul v b) ∧
    (∀ x : S.Carrier, x ≠ S.zero →
      (S.mul x x ≠ S.zero ↔ IsSquareCancellable S.toSemigroup x)) := by
  intro Q
  rcases hOrd with ⟨hInj, hScToGrp, hQuot⟩
  let ιSemi : SemigroupHom S.toSemigroup Q.toSemigroup := ⟨ι.toFun, ι.map_mul⟩
  have hStraight : IsStraightLeftOrder S Q ι := by
    refine ⟨hInj, hScToGrp, ?_⟩
    intro q
    rcases hQuot q with ⟨a, b, aInv, _, hInv_a, hq⟩
    have hsq := groupInv_sq Q.toSemigroup hInv_a
    have hInv_aa : IsGroupInv Q.toSemigroup (ι.toFun (S.mul a a)) (Q.mul aInv aInv) := by
      rw [ι.map_mul]; exact hsq.1
    have hSc_aa : IsSquareCancellable S.toSemigroup (S.mul a a) :=
      isSquareCancellable_of_injective_hom ιSemi hInj
        (isGroupElem_imp_isSquareCancellable Q.toSemigroup _ ⟨Q.mul aInv aInv, hInv_aa⟩)
    refine ⟨S.mul a a, S.mul a b, Q.mul aInv aInv, hSc_aa, hInv_aa, ?_, ?_⟩
    · rw [ι.map_mul, ι.map_mul, ← Q.mul_assoc, hsq.2.1]
    · rw [ι.map_mul, hq]
      rcases hInv_a with ⟨_, h2, hcomm⟩
      calc
        Q.mul aInv (ι.toFun b)
          = Q.mul (Q.mul (Q.mul aInv (ι.toFun a)) aInv) (ι.toFun b) := by rw [h2]
        _ = Q.mul (Q.mul aInv (Q.mul (ι.toFun a) aInv)) (ι.toFun b) := by rw [Q.mul_assoc aInv (ι.toFun a) aInv]
        _ = Q.mul (Q.mul aInv (Q.mul aInv (ι.toFun a))) (ι.toFun b) := by rw [hcomm]
        _ = Q.mul (Q.mul (Q.mul aInv aInv) (ι.toFun a)) (ι.toFun b) := by rw [← Q.mul_assoc aInv aInv (ι.toFun a)]
        _ = Q.mul (Q.mul aInv aInv) (Q.mul (ι.toFun a) (ι.toFun b)) := by rw [Q.mul_assoc]
  have hMeet : ∀ (i : I) (l : Λ), ∃ (s : S.Carrier) (g : G.Carrier), ι.toFun s = some (i, g, l) := by
    intro i l
    rcases hStraight.2.2 (some (i, G.one, l)) with ⟨a, b, aInv, _, hInv_a, hStr, hq⟩
    cases ha : ι.toFun a with
    | none =>
        rw [ha] at hInv_a
        have haInv0 : aInv = Q.zero := groupInv_zero_eq_zero Q hInv_a
        rw [haInv0, Q.zero_mul] at hq
        cases hq
    | some aVal =>
        rcases aVal with ⟨ia, ga, la⟩
        rw [ha] at hInv_a hStr
        rcases rees_groupInv_coords G I Λ P hInv_a with ⟨p, hp, haInv⟩
        rw [haInv] at hStr hq
        cases hb : ι.toFun b with
        | none =>
            rw [hb] at hq
            have h0 : Q.mul (some (ia, G.mul (G.mul (G.inv p) (G.inv ga)) (G.inv p), la)) Q.zero =
                Q.zero := Q.mul_zero _
            change some (i, G.one, l) =
              Q.mul (some (ia, G.mul (G.mul (G.inv p) (G.inv ga)) (G.inv p), la)) Q.zero at hq
            rw [h0] at hq
            cases hq
        | some bVal =>
            rcases bVal with ⟨ib, gb, lb⟩
            rw [hb] at hStr hq
            have hpa : Q.mul (some (ia, ga, la))
                (some (ia, G.mul (G.mul (G.inv p) (G.inv ga)) (G.inv p), la)) =
                some (ia, G.inv p, la) := rees_mul_groupInv_eq G I Λ P hp
            rw [hpa] at hStr
            dsimp only [Q, reesMatrixSemigroup, reesMul] at hStr hq
            cases hlab : P la ib with
            | none => rw [hlab] at hStr; cases hStr
            | some r =>
                rw [hlab] at hStr hq
                have h1 : ia = ib := congrArg Prod.fst (Option.some.inj hStr)
                have h2 : i = ia := congrArg Prod.fst (Option.some.inj hq)
                have h3 : l = lb := congrArg (fun x => x.2.2) (Option.some.inj hq)
                subst h2; subst h1; subst h3
                exact ⟨b, gb, hb⟩
  have hPrime : IsZeroPrime S := by
    intro x y hx hy
    cases hx' : ι.toFun x with
    | none =>
        exact False.elim (hx (hInj x S.zero (by rw [hx', ι.map_zero]; rfl)))
    | some xVal =>
        rcases xVal with ⟨i, g, l⟩
        cases hy' : ι.toFun y with
        | none =>
            exact False.elim (hy (hInj y S.zero (by rw [hy', ι.map_zero]; rfl)))
        | some yVal =>
            rcases yVal with ⟨j, h, m⟩
            rcases hP.1 l with ⟨r, p1, hp1⟩
            rcases hP.2 j with ⟨ν, p2, hp2⟩
            rcases hMeet r ν with ⟨s, gs, hs⟩
            refine ⟨s, ?_⟩
            intro hzero
            have h0 := congrArg ι.toFun hzero
            rw [ι.map_zero, ι.map_mul, ι.map_mul, hx', hs, hy'] at h0
            dsimp only [reesMatrixSemigroup, reesMul] at h0
            simp only [hp1, hp2] at h0
            cases h0
  have hOreH : ∀ (i : I) (l : Λ) (p : G.Carrier), P l i = some p →
      ∀ (a b : S.Carrier) (ga gb : G.Carrier),
        ι.toFun a = some (i, ga, l) → ι.toFun b = some (i, gb, l) →
        ∃ (u v : S.Carrier) (gu gv : G.Carrier),
          ι.toFun u = some (i, gu, l) ∧ ι.toFun v = some (i, gv, l) ∧
          S.mul u a = S.mul v b := by
    intro i l p hp a b ga gb ha hb
    let bInv : Q.Carrier := some (i, G.mul (G.mul (G.inv p) (G.inv gb)) (G.inv p), l)
    let q : Q.Carrier := Q.mul (Q.mul (ι.toFun a) (ι.toFun a)) bInv
    have hqVal : q = some (i, G.mul (G.mul (G.mul (G.mul ga p) ga) p)
        (G.mul (G.mul (G.inv p) (G.inv gb)) (G.inv p)), l) := by
      dsimp only [q, Q, reesMatrixSemigroup, reesMul, bInv]
      rw [ha]
      simp only [hp]
    rcases hStraight.2.2 q with ⟨c, d, cInv, _, hInv_c, hStr_cd, hq_cd⟩
    have hcq : Q.mul (ι.toFun c) q = ι.toFun d := by
      rw [hq_cd, ← Q.mul_assoc, hStr_cd]
    cases hc : ι.toFun c with
    | none =>
        rw [hc] at hInv_c
        have hcInv0 : cInv = Q.zero := groupInv_zero_eq_zero Q hInv_c
        rw [hcInv0, Q.zero_mul, hqVal] at hq_cd
        cases hq_cd
    | some cVal =>
        rcases cVal with ⟨ic, gc, μ⟩
        rw [hc] at hInv_c hStr_cd
        rcases rees_groupInv_coords G I Λ P hInv_c with ⟨r, hr, hcInv⟩
        rw [hcInv] at hStr_cd hq_cd
        cases hd : ι.toFun d with
        | none =>
            rw [hd, hqVal] at hq_cd
            have h0 : Q.mul (some (ic, G.mul (G.mul (G.inv r) (G.inv gc)) (G.inv r), μ)) Q.zero =
                Q.zero := Q.mul_zero _
            change some (i, _, l) =
              Q.mul (some (ic, G.mul (G.mul (G.inv r) (G.inv gc)) (G.inv r), μ)) Q.zero at hq_cd
            rw [h0] at hq_cd
            cases hq_cd
        | some dVal =>
            rcases dVal with ⟨id_, gd, ld⟩
            rw [hd] at hStr_cd hq_cd
            have hpc : Q.mul (some (ic, gc, μ))
                (some (ic, G.mul (G.mul (G.inv r) (G.inv gc)) (G.inv r), μ)) =
                some (ic, G.inv r, μ) := rees_mul_groupInv_eq G I Λ P hr
            rw [hpc] at hStr_cd
            rw [hqVal] at hq_cd
            dsimp only [Q, reesMatrixSemigroup, reesMul] at hStr_cd hq_cd
            cases hμd : P μ id_ with
            | none => rw [hμd] at hStr_cd; cases hStr_cd
            | some s =>
                rw [hμd] at hStr_cd hq_cd
                have h1 : ic = id_ := congrArg Prod.fst (Option.some.inj hStr_cd)
                have h2 : i = ic := congrArg Prod.fst (Option.some.inj hq_cd)
                have h3 : l = ld := congrArg (fun x => x.2.2) (Option.some.inj hq_cd)
                subst h2; subst h1; subst h3
                have hmul : Q.mul (Q.mul (ι.toFun c) q) (ι.toFun b) =
                    Q.mul (ι.toFun d) (ι.toFun b) := congrArg (fun z => Q.mul z (ι.toFun b)) hcq
                have hqb : Q.mul q (ι.toFun b) = Q.mul (ι.toFun a) (ι.toFun a) := by
                  show Q.mul (Q.mul (Q.mul (ι.toFun a) (ι.toFun a)) bInv) (ι.toFun b) = _
                  rw [Q.mul_assoc, ha, hb]
                  have hbinvb : Q.mul bInv (some (i, gb, l)) = some (i, G.inv p, l) := by
                    have hinv := rees_isGroupInv G I Λ P i gb p l hp
                    rw [← hinv.2.2]
                    exact rees_mul_groupInv_eq G I Λ P hp
                  rw [hbinvb]
                  dsimp only [Q, reesMatrixSemigroup, reesMul]
                  simp only [hp]
                  congr 1
                  refine Prod.ext rfl (Prod.ext ?_ rfl)
                  rw [g_mul_inv_cancel_right]
                rw [Q.mul_assoc, hqb, ← Q.mul_assoc, ← ι.map_mul, ← ι.map_mul, ← ι.map_mul] at hmul
                refine ⟨S.mul c a, d, G.mul (G.mul gc r) ga, gd, ?_, hd, hInj _ _ hmul⟩
                rw [ι.map_mul, hc, ha]
                dsimp only [reesMatrixSemigroup, reesMul]
                simp only [hr]
  have hSqCanc : ∀ x : S.Carrier, x ≠ S.zero →
      (S.mul x x ≠ S.zero ↔ IsSquareCancellable S.toSemigroup x) := by
    intro x hx
    cases hx' : ι.toFun x with
    | none =>
        exact False.elim (hx (hInj x S.zero (by rw [hx', ι.map_zero]; rfl)))
    | some xVal =>
        rcases xVal with ⟨i, g, l⟩
        constructor
        · intro hxx
          have hxxQ : Q.mul (some (i, g, l)) (some (i, g, l)) ≠ none := by
            intro h0
            apply hxx
            apply hInj
            rw [ι.map_mul, hx', ι.map_zero]
            exact h0
          cases hli : P l i with
          | none =>
              exfalso
              apply hxxQ
              dsimp only [Q, reesMatrixSemigroup, reesMul]
              simp only [hli]
          | some p =>
              have hGrp : IsGroupElem Q.toSemigroup (ι.toFun x) := by
                rw [hx']
                exact (rees_isGroupElem_iff G I Λ P i g l).2 ⟨p, hli⟩
              exact isSquareCancellable_of_injective_hom ιSemi hInj
                (isGroupElem_imp_isSquareCancellable Q.toSemigroup _ hGrp)
        · intro hSc hxx
          have hGrp : IsGroupElem Q.toSemigroup (some (i, g, l)) := by
            rw [← hx']
            exact hScToGrp x hSc
          rcases (rees_isGroupElem_iff G I Λ P i g l).1 hGrp with ⟨p, hp⟩
          have h0 := congrArg ι.toFun hxx
          rw [ι.map_mul, hx', ι.map_zero] at h0
          dsimp only [reesMatrixSemigroup, reesMul] at h0
          simp only [hp] at h0
          cases h0
  exact ⟨hStraight, hPrime, hMeet, hOreH, hSqCanc⟩

private theorem part3b_lifting (T : Semigroup) (t0 : T.Carrier) (I Λ : Type)
    (P : Λ → I → Option T.Carrier)
    (hCanc : IsCancellative T) (hOre : IsLeftOre T) (hP : IsRegularMatrix P) :
    ∃ (G : Group) (ιT : SemigroupHom T G.toSemigroup)
      (ι : Semigroup0Hom (reesMatrixSemigroup T I Λ P)
        (reesMatrixSemigroup G.toSemigroup I Λ (fun l i => (P l i).map ιT.toFun))),
      (∀ x y : T.Carrier, ιT.toFun x = ιT.toFun y → x = y) ∧
      IsRegularMatrix (fun l i => (P l i).map ιT.toFun) ∧
      IsStraightLeftOrder (reesMatrixSemigroup T I Λ P)
        (reesMatrixSemigroup G.toSemigroup I Λ (fun l i => (P l i).map ιT.toFun)) ι := by
  let G := oreGroup T
  let ιT := oreEmbed T
  have hInjT : ∀ x y : T.Carrier, ιT.toFun x = ιT.toFun y → x = y :=
    oreEmbed_injective T t0 hCanc hOre
  let PG : Λ → I → Option G.Carrier := fun l i => (P l i).map ιT.toFun
  let ST := reesMatrixSemigroup T I Λ P
  let QG := reesMatrixSemigroup G.toSemigroup I Λ PG
  let ι : Semigroup0Hom ST QG :=
    { toFun := fun x =>
        match x with
        | none => none
        | some (i, t, l) => some (i, ιT.toFun t, l)
      map_zero := rfl
      map_mul := fun a b => by
        cases a with
        | none => rfl
        | some a =>
            rcases a with ⟨i, t1, l⟩
            cases b with
            | none => rfl
            | some b =>
                rcases b with ⟨j, t2, m⟩
                dsimp only [ST, QG, reesMatrixSemigroup, reesMul, PG]
                cases hlj : P l j with
                | none => rfl
                | some p =>
                    simp only [Option.map, ιT.map_mul]; rfl }
  have hInj : ∀ x y : ST.Carrier, ι.toFun x = ι.toFun y → x = y := by
    intro x y hxy
    cases x with
    | none =>
        cases y with
        | none => rfl
        | some y => rcases y with ⟨j, t2, m⟩; cases hxy
    | some x =>
        rcases x with ⟨i, t1, l⟩
        cases y with
        | none => cases hxy
        | some y =>
            rcases y with ⟨j, t2, m⟩
            have hp := Option.some.inj hxy
            have h1 : i = j := congrArg Prod.fst hp
            have h2 : ιT.toFun t1 = ιT.toFun t2 := congrArg (fun z => z.2.1) hp
            have h3 : l = m := congrArg (fun z => z.2.2) hp
            subst h1; subst h3
            rw [hInjT t1 t2 h2]
  have hPG : IsRegularMatrix PG := by
    constructor
    · intro l
      rcases hP.1 l with ⟨i, t, ht⟩
      exact ⟨i, ιT.toFun t, by simp [PG, ht]⟩
    · intro i
      rcases hP.2 i with ⟨l, t, ht⟩
      exact ⟨l, ιT.toFun t, by simp [PG, ht]⟩
  let ιSemi : SemigroupHom ST.toSemigroup QG.toSemigroup := ⟨ι.toFun, ι.map_mul⟩
  refine ⟨G, ιT, ι, hInjT, hPG, hInj, ?_, ?_⟩
  · intro a hSc
    cases a with
    | none => exact ⟨none, rfl, rfl, rfl⟩
    | some a =>
        rcases a with ⟨i, t, l⟩
        cases hli : P l i with
        | none =>
            exfalso
            have haa : ST.mul (some (i, t, l)) (some (i, t, l)) = none := by
              dsimp only [ST, reesMatrixSemigroup, reesMul]
              simp only [hli]
            have h3 := hSc.2.2.1 none (by rw [haa]; rfl)
            have h0 : ST.mul (some (i, t, l)) ST.zero = ST.zero := ST.mul_zero _
            change ST.mul (some (i, t, l)) ST.zero = some (i, t, l) at h3
            rw [h0] at h3
            cases h3
        | some p =>
            exact (rees_isGroupElem_iff G I Λ PG i (ιT.toFun t) l).2
              ⟨ιT.toFun p, by simp [PG, hli]⟩
  · intro q
    cases q with
    | none =>
        refine ⟨none, none, none, zero_isSquareCancellable ST, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩
    | some q =>
        rcases q with ⟨i, g, l⟩
        rcases hP.2 i with ⟨μ, p, hp⟩
        have hpG : PG μ i = some (ιT.toFun p) := by simp [PG, hp]
        rcases ore_normal_form T t0 hOre (G.mul (ιT.toFun p) g) with ⟨u, v, huv⟩
        let a : ST.Carrier := some (i, u, μ)
        let b : ST.Carrier := some (i, v, l)
        let aInv : QG.Carrier :=
          some (i, G.mul (G.mul (G.inv (ιT.toFun p)) (G.inv (ιT.toFun u))) (G.inv (ιT.toFun p)), μ)
        have hInv : IsGroupInv QG.toSemigroup (ι.toFun a) aInv :=
          rees_isGroupInv G I Λ PG i (ιT.toFun u) (ιT.toFun p) μ hpG
        have hSc_a : IsSquareCancellable ST.toSemigroup a :=
          isSquareCancellable_of_injective_hom ιSemi hInj
            (isGroupElem_imp_isSquareCancellable QG.toSemigroup (ι.toFun a) ⟨aInv, hInv⟩)
        refine ⟨a, b, aInv, hSc_a, hInv, ?_, ?_⟩
        · have hpa : QG.mul (ι.toFun a) aInv = some (i, G.inv (ιT.toFun p), μ) :=
            rees_mul_groupInv_eq G I Λ PG hpG
          rw [hpa]
          change reesMul G.toSemigroup PG (some (i, G.inv (ιT.toFun p), μ)) (some (i, ιT.toFun v, l)) = some (i, ιT.toFun v, l)
          simp only [reesMul, hpG]
          congr 1
          refine Prod.ext rfl (Prod.ext ?_ rfl)
          rw [G.inv_mul, G.one_mul]
        · change some (i, g, l) = reesMul G.toSemigroup PG aInv (some (i, ιT.toFun v, l))
          simp only [reesMul, hpG, aInv]
          congr 1
          refine Prod.ext rfl (Prod.ext ?_ rfl)
          calc
            g = G.mul (G.inv (ιT.toFun p)) (G.mul (ιT.toFun p) g) :=
                  (g_mul_inv_cancel_left G (ιT.toFun p) g).symm
            _ = G.mul (G.inv (ιT.toFun p)) (G.mul (G.inv (ιT.toFun u)) (ιT.toFun v)) := by
                  rw [huv]
            _ = G.mul (G.mul (G.mul (G.mul (G.inv (ιT.toFun p)) (G.inv (ιT.toFun u)))
                  (G.inv (ιT.toFun p))) (ιT.toFun p)) (ιT.toFun v) := by
                  rw [g_inv_mul_cancel_right, G.mul_assoc]

end Part3

section Part4_Witnesses

/-- Witness 4a: the free monoid on two generators with an adjoined zero `(List Bool)^0`. -/
private def freeBoolZero : Semigroup0 where
  Carrier := Option (List Bool)
  zero := none
  mul
    | none, _ => none
    | _, none => none
    | some u, some v => some (u ++ v)
  zero_mul := fun _ => rfl
  mul_zero := fun x => by cases x <;> rfl
  mul_assoc := fun a b c => by
    cases a with
    | none => rfl
    | some u =>
        cases b with
        | none => rfl
        | some v =>
            cases c with
            | none => rfl
            | some w => exact congrArg some (List.append_assoc u v w)

private theorem list_append_false_ne_true (u v : List Bool) :
    u ++ [false] ≠ v ++ [true] := by
  intro h
  have hrev := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append] at hrev
  cases hrev

private theorem part4a_witness :
    ∃ S : Semigroup0,
      IsZeroPrime S ∧
      (∀ a x y : S.Carrier, a ≠ S.zero → S.mul a x = S.mul a y → x = y) ∧
      (∀ a x y : S.Carrier, a ≠ S.zero → S.mul x a = S.mul y a → x = y) ∧
      (∃ a b : S.Carrier, a ≠ S.zero ∧ b ≠ S.zero ∧
        ∀ u v : S.Carrier, u ≠ S.zero → v ≠ S.zero → S.mul u a ≠ S.mul v b) ∧
      (∀ (G : Group) (I Λ : Type) (P : Λ → I → Option G.Carrier)
         (ι : Semigroup0Hom S (reesMatrixSemigroup G.toSemigroup I Λ P)),
        IsRegularMatrix P →
        ¬ IsLeftOrder S (reesMatrixSemigroup G.toSemigroup I Λ P) ι) := by
  refine ⟨freeBoolZero, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hx hy
    cases x with
    | none => exact False.elim (hx rfl)
    | some u =>
        cases y with
        | none => exact False.elim (hy rfl)
        | some v =>
            refine ⟨some [], ?_⟩
            intro h
            cases h
  · intro a x y ha hxy
    cases a with
    | none => exact False.elim (ha rfl)
    | some u =>
        cases x with
        | none =>
            cases y with
            | none => rfl
            | some w => cases hxy
        | some v =>
            cases y with
            | none => cases hxy
            | some w =>
                exact congrArg some (List.append_cancel_left (Option.some.inj hxy))
  · intro a x y ha hxy
    cases a with
    | none => exact False.elim (ha rfl)
    | some u =>
        cases x with
        | none =>
            cases y with
            | none => rfl
            | some w => cases hxy
        | some v =>
            cases y with
            | none => cases hxy
            | some w =>
                exact congrArg some (List.append_cancel_right (Option.some.inj hxy))
  · refine ⟨some [false], some [true], ?_, ?_, ?_⟩
    · intro h; cases h
    · intro h; cases h
    · intro u v hu hv hEq
      cases u with
      | none => exact False.elim (hu rfl)
      | some lu =>
          cases v with
          | none => exact False.elim (hv rfl)
          | some lv =>
              exact list_append_false_ne_true lu lv (Option.some.inj hEq)
  · intro G I Λ P ι hP hOrd
    have hInj := hOrd.1
    have hStr := part3a_structure freeBoolZero G I Λ P ι hP hOrd
    have hOreH := hStr.2.2.2.1
    let e0 : freeBoolZero.Carrier := some []
    cases he : ι.toFun e0 with
    | none =>
        have h0 : some ([] : List Bool) = none := hInj e0 freeBoolZero.zero (by rw [he, ι.map_zero]; rfl)
        cases h0
    | some eVal =>
        rcases eVal with ⟨i, g0, l⟩
        have hee : freeBoolZero.mul e0 e0 = e0 := rfl
        have heeQ := congrArg ι.toFun hee
        rw [ι.map_mul, he] at heeQ
        dsimp only [reesMatrixSemigroup, reesMul] at heeQ
        cases hli : P l i with
        | none => rw [hli] at heeQ; cases heeQ
        | some p =>
            have hInH : ∀ w : List Bool,
                ∃ g : G.Carrier, ι.toFun (some w : freeBoolZero.Carrier) = some (i, g, l) := by
              intro w
              let xw : freeBoolZero.Carrier := some w
              cases hx : ι.toFun xw with
              | none =>
                  have h0 : some w = none := hInj xw freeBoolZero.zero (by rw [hx, ι.map_zero]; rfl)
                  cases h0
              | some xVal =>
                  rcases xVal with ⟨jx, gx, mx⟩
                  have hexe : freeBoolZero.mul (freeBoolZero.mul e0 xw) e0 = xw := by
                    change some ([] ++ w ++ []) = some w
                    simp
                  have hEq := congrArg ι.toFun hexe
                  rw [ι.map_mul, ι.map_mul, he, hx] at hEq
                  dsimp only [reesMatrixSemigroup, reesMul] at hEq
                  cases hlj : P l jx with
                  | none => rw [hlj] at hEq; cases hEq
                  | some r1 =>
                      rw [hlj] at hEq
                      dsimp only at hEq
                      cases hmi : P mx i with
                      | none => rw [hmi] at hEq; cases hEq
                      | some r2 =>
                          rw [hmi] at hEq
                          have hp := Option.some.inj hEq
                          have hj : i = jx := congrArg Prod.fst hp
                          have hm : l = mx := congrArg (fun z => z.2.2) hp
                          subst hj; subst hm
                          exact ⟨gx, rfl⟩
            rcases hInH [false] with ⟨ga, ha⟩
            rcases hInH [true] with ⟨gb, hb⟩
            rcases hOreH i l p hli (some [false]) (some [true]) ga gb ha hb with
              ⟨u, v, gu, gv, hu, hv, huv⟩
            cases u with
            | none =>
                have h0 : ι.toFun freeBoolZero.zero = none := ι.map_zero
                change ι.toFun freeBoolZero.zero = some (i, gu, l) at hu
                rw [h0] at hu; cases hu
            | some lu =>
                cases v with
                | none =>
                    have h0 : ι.toFun freeBoolZero.zero = none := ι.map_zero
                    change ι.toFun freeBoolZero.zero = some (i, gv, l) at hv
                    rw [h0] at hv; cases hv
                | some lv =>
                    exact list_append_false_ne_true lu lv (Option.some.inj huv)

/-- Witness 4b base: `(Nat, +)` as a cancellative left-Ore semigroup. -/
private def natAddSemigroup : Semigroup where
  Carrier := Nat
  mul := Nat.add
  mul_assoc := Nat.add_assoc

private def P_4b : Bool → Bool → Option Nat
  | false, false => some 0
  | false, true => none
  | true, false => some 0
  | true, true => some 0

private theorem part4b_witness :
    ∃ (S : Semigroup0) (G : Group) (P : Bool → Bool → Option G.Carrier)
       (ι : Semigroup0Hom S (reesMatrixSemigroup G.toSemigroup Bool Bool P)),
      IsRegularMatrix P ∧
      IsStraightLeftOrder S (reesMatrixSemigroup G.toSemigroup Bool Bool P) ι ∧
      (∃ x y : S.Carrier, S.mul x y ≠ S.mul y x) ∧
      (∃ x : S.Carrier, x ≠ S.zero ∧ S.mul x x = S.zero) ∧
      ¬ IsRegular S.toSemigroup := by
  have hCanc : IsCancellative natAddSemigroup := by
    exact ⟨fun a x y h => Nat.add_left_cancel h, fun a x y h => Nat.add_right_cancel h⟩
  have hOre : IsLeftOre natAddSemigroup := by
    intro a b
    exact ⟨b, a, Nat.add_comm b a⟩
  have hP : IsRegularMatrix P_4b := by
    constructor
    · intro l
      cases l
      · exact ⟨false, 0, rfl⟩
      · exact ⟨true, 0, rfl⟩
    · intro i
      cases i
      · exact ⟨false, 0, rfl⟩
      · exact ⟨true, 0, rfl⟩
  rcases part3b_lifting natAddSemigroup (0 : Nat) Bool Bool P_4b hCanc hOre hP with
    ⟨G, ιT, ι, _, hPG, hStraight⟩
  refine ⟨reesMatrixSemigroup natAddSemigroup Bool Bool P_4b, G,
    fun l i => (P_4b l i).map ιT.toFun, ι, hPG, hStraight, ?_, ?_, ?_⟩
  · refine ⟨some (false, (0 : Nat), false), some (false, (0 : Nat), true), ?_⟩
    intro h
    cases h
  · refine ⟨some (true, (0 : Nat), false), ?_, rfl⟩
    intro h; cases h
  · intro hReg
    rcases hReg (some (false, (1 : Nat), false)) with ⟨x, hx⟩
    cases x with
    | none => cases hx
    | some x =>
        rcases x with ⟨j, n, m⟩
        dsimp only [reesMatrixSemigroup, reesMul, natAddSemigroup] at hx
        cases j <;> cases m <;> simp only [P_4b] at hx
        · let k : Nat := n
          have hnum : (1 + 0 + k) + 0 + 1 = 1 :=
            congrArg (fun z => z.2.1) (Option.some.inj hx)
          omega
        · let k : Nat := n
          have hnum : (1 + 0 + k) + 0 + 1 = 1 :=
            congrArg (fun z => z.2.1) (Option.some.inj hx)
          omega
        · cases hx
        · cases hx

/-- Witness 4c: `Fin 3` under `min` with absorbing zero `0`. -/
private def fin3Min : Semigroup0 where
  Carrier := Fin 3
  zero := ⟨0, by decide⟩
  mul a b := ⟨Nat.min a.val b.val, by
    have ha := a.isLt
    have hb := b.isLt
    simp only [Nat.min_def]
    split <;> omega⟩
  zero_mul a := by
    apply Fin.ext
    exact Nat.min_eq_left (Nat.zero_le a.val)
  mul_zero a := by
    apply Fin.ext
    exact Nat.min_eq_right (Nat.zero_le a.val)
  mul_assoc a b c := by
    apply Fin.ext
    exact Nat.min_assoc a.val b.val c.val

private theorem part4c_witness :
    ∃ S : Semigroup0,
      IsFiniteOfSize S 3 ∧
      (∀ x y : S.Carrier, S.mul x y = S.mul y x) ∧
      IsRegular S.toSemigroup ∧
      IsZeroPrime S ∧
      (∀ (G : Group) (I Λ : Type) (P : Λ → I → Option G.Carrier)
         (ι : Semigroup0Hom S (reesMatrixSemigroup G.toSemigroup I Λ P)),
        IsRegularMatrix P →
        ¬ (∀ x y : S.Carrier, ι.toFun x = ι.toFun y → x = y)) := by
  refine ⟨fin3Min, ⟨Equiv.refl (Fin 3)⟩, ?_, ?_, ?_, ?_⟩
  · intro x y
    apply Fin.ext
    exact Nat.min_comm x.val y.val
  · intro a
    refine ⟨a, ?_⟩
    apply Fin.ext
    change Nat.min (Nat.min a.val a.val) a.val = a.val
    simp only [Nat.min_def]
    split <;> rfl
  · intro x y hx hy
    refine ⟨(⟨2, by decide⟩ : Fin 3), ?_⟩
    intro h0
    have hval : Nat.min (Nat.min x.val 2) y.val = 0 := congrArg Fin.val h0
    have hx1 : x.val ≠ 0 := fun h => hx (Fin.ext h)
    have hy1 : y.val ≠ 0 := fun h => hy (Fin.ext h)
    simp only [Nat.min_def] at hval
    split at hval <;> split at hval <;> omega
  · intro G I Λ P ι _ hInj
    let e : fin3Min.Carrier := (⟨1, by decide⟩ : Fin 3)
    let f : fin3Min.Carrier := (⟨2, by decide⟩ : Fin 3)
    have he0 : ι.toFun e ≠ none := by
      intro h
      have h1 := hInj e fin3Min.zero (by rw [h, ι.map_zero]; rfl)
      have h2 := congrArg Fin.val h1
      cases h2
    have hf0 : ι.toFun f ≠ none := by
      intro h
      have h1 := hInj f fin3Min.zero (by rw [h, ι.map_zero]; rfl)
      have h2 := congrArg Fin.val h1
      cases h2
    have hee : (reesMatrixSemigroup G.toSemigroup I Λ P).mul (ι.toFun e) (ι.toFun e) =
        ι.toFun e := by
      rw [← ι.map_mul]; rfl
    have hff : (reesMatrixSemigroup G.toSemigroup I Λ P).mul (ι.toFun f) (ι.toFun f) =
        ι.toFun f := by
      rw [← ι.map_mul]; rfl
    have hef : (reesMatrixSemigroup G.toSemigroup I Λ P).mul (ι.toFun e) (ι.toFun f) =
        ι.toFun e := by
      rw [← ι.map_mul]; rfl
    have hfe : (reesMatrixSemigroup G.toSemigroup I Λ P).mul (ι.toFun f) (ι.toFun e) =
        ι.toFun e := by
      rw [← ι.map_mul]; rfl
    have hEq := rees_hasPrimitiveIdempotents G I Λ P (ι.toFun e) (ι.toFun f)
      he0 hf0 hee hff hef hfe
    have h12 := congrArg Fin.val (hInj e f hEq)
    cases h12

end Part4_Witnesses

end OMA.P_mo_200721

theorem OMA.solution : type_of% @OMA.S_mo_200721.main := by
  refine ⟨⟨OMA.P_mo_200721.groupInv_unique,
    OMA.P_mo_200721.isGroupElem_imp_isSquareCancellable, ?_⟩, ?_, ?_, ?_,
    OMA.P_mo_200721.part4a_witness,
    OMA.P_mo_200721.part4b_witness,
    OMA.P_mo_200721.part4c_witness⟩
  · intro G I Λ i0 l0 P hP
    exact ⟨OMA.P_mo_200721.rees_isRegular G I Λ P hP,
      OMA.P_mo_200721.rees_isZeroSimple G I Λ i0 l0 P hP,
      OMA.P_mo_200721.rees_hasPrimitiveIdempotents G I Λ P,
      OMA.P_mo_200721.rees_isGroupElem_iff G I Λ P,
      OMA.P_mo_200721.rees_isGroupInv G I Λ P⟩
  · intro S s0 hCanc hOre
    exact ⟨OMA.P_mo_200721.oreGroup S, OMA.P_mo_200721.oreEmbed S,
      OMA.P_mo_200721.oreEmbed_injective S s0 hCanc hOre,
      OMA.P_mo_200721.ore_normal_form S s0 hOre⟩
  · intro S G I Λ P ι hP hOrd
    exact OMA.P_mo_200721.part3a_structure S G I Λ P ι hP hOrd
  · intro T t0 I Λ P hCanc hOre hP
    exact OMA.P_mo_200721.part3b_lifting T t0 I Λ P hCanc hOre hP
