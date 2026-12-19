import OMAStatements.S_arxiv_1805_09535

/-!
# Disproof of the Culik–Karhumäki bound for independent three-variable systems

We refute `OMA.S_arxiv_1805_09535.main` by constructing an explicit independent
system `S = {eq1, eq2, eq3}` of three constant-free word equations in three
variables `X, Y, Z` over `Γ = Bool` (`a = false`, `b = true`) that admits a
common nonperiodic solution `sub0 : (X, Y, Z) ↦ (ε, a, b)`.

Let `A = YZY`, `B = ZYZ`, `u₁ = YZ`, `u₂ = AB = u₁³`, and
`v = u₂ (A u₂ B) u₂`. Then `v` simultaneously satisfies the two factorizations
`v = u₂ Q₁(u₂) u₂` and `v = u₁ Q₃(u₁) u₁`, where `Q₁(X) = A X B` and
`Q₃(X) = X³ Y X³ Z X³`. Forming the two generalized three-solution palindrome
equations `eq1` (built from `u₂, Q₁, v`) and `eq3` (built from `u₁, Q₃, v`)
together with the commutation equation `eq2 : X Y Z = Y Z X`, the four
substitutions `(ε, a, b)`, `(ab, a, b)`, `(v, a, b)`, and `((ab)³, a, b)`
realize the full independence truth table while `sub0` is nonperiodic.
-/

namespace OMA.Arxiv180509535

open OMA.S_arxiv_1805_09535

private abbrev W3 := FreeMonoid (Fin 3)
private abbrev W2 := FreeMonoid Bool

private def vx : W3 := FreeMonoid.of (0 : Fin 3)
private def vy : W3 := FreeMonoid.of (1 : Fin 3)
private def vz : W3 := FreeMonoid.of (2 : Fin 3)

private def ca : W2 := FreeMonoid.of false
private def cb : W2 := FreeMonoid.of true

private def wA : W3 := vy * vz * vy
private def wB : W3 := vz * vy * vz
private def wu1 : W3 := vy * vz
private def wu2 : W3 := wA * wB

private def wQ1X : W3 := wA * vx * wB
private def wP1X : W3 := vx * wQ1X * vx
private def wQ1u2 : W3 := wA * wu2 * wB
private def wv : W3 := wu2 * wQ1u2 * wu2

private def wQ3X : W3 :=
  vx * vx * vx * vy * (vx * vx * vx) * vz * (vx * vx * vx)

private def wP3X : W3 := vx * wQ3X * vx

private def wQ3u1 : W3 :=
  (wu1 * wu1 * wu1) * vy * (wu1 * wu1 * wu1) * vz * (wu1 * wu1 * wu1)

private def eq1 : W3 × W3 :=
  (wP1X * wQ1u2 * wu2 * wQ1X * wv, wv * wQ1X * wu2 * wQ1u2 * wP1X)

private def eq2 : W3 × W3 :=
  (vx * vy * vz, vy * vz * vx)

private def eq3 : W3 × W3 :=
  (wP3X * wQ3u1 * wu1 * wQ3X * wv, wv * wQ3X * wu1 * wQ3u1 * wP3X)

private lemma wv_eq_u1 : wv = wu1 * wQ3u1 * wu1 := by
  change (wA * wB) * (wA * (wA * wB) * wB) * (wA * wB) =
    (vy * vz) * ((vy * vz * (vy * vz) * (vy * vz)) * vy *
      (vy * vz * (vy * vz) * (vy * vz)) * vz *
      (vy * vz * (vy * vz) * (vy * vz))) * (vy * vz)
  simp only [wA, wB, mul_assoc]

private lemma wu2_eq_u1 : wu2 = wu1 * wu1 * wu1 := by
  simp only [wu2, wu1, wA, wB, mul_assoc]

private def mkSub (wx : W2) : W3 →* W2 :=
  FreeMonoid.lift (fun i : Fin 3 =>
    match i with
    | ⟨0, _⟩ => wx
    | ⟨1, _⟩ => ca
    | ⟨2, _⟩ => cb)

private lemma mkSub_vx (wx : W2) : mkSub wx vx = wx := rfl
private lemma mkSub_vy (wx : W2) : mkSub wx vy = ca := rfl
private lemma mkSub_vz (wx : W2) : mkSub wx vz = cb := rfl

private def sub0 : W3 →* W2 := mkSub 1
private def sub1 : W3 →* W2 := mkSub (ca * cb)
private def sub2 : W3 →* W2 := mkSub (sub0 wv)
private def sub3 : W3 →* W2 := mkSub (sub0 wu2)

private lemma sub0_vx : sub0 vx = 1 := rfl
private lemma sub1_vx : sub1 vx = sub0 wu1 := by
  simp only [sub1, sub0, wu1, map_mul, mkSub_vx, mkSub_vy, mkSub_vz]
private lemma sub2_vx : sub2 vx = sub0 wv := rfl
private lemma sub3_vx : sub3 vx = sub0 wu2 := rfl

private lemma mkSub_eq_sub0_vy (wx : W2) : mkSub wx vy = sub0 vy := rfl
private lemma mkSub_eq_sub0_vz (wx : W2) : mkSub wx vz = sub0 vz := rfl

private lemma mkSub_eq_sub0_wu1 (wx : W2) : mkSub wx wu1 = sub0 wu1 := by
  simp only [wu1, map_mul, mkSub_eq_sub0_vy, mkSub_eq_sub0_vz]

private lemma mkSub_eq_sub0_wA (wx : W2) : mkSub wx wA = sub0 wA := by
  simp only [wA, map_mul, mkSub_eq_sub0_vy, mkSub_eq_sub0_vz]

private lemma mkSub_eq_sub0_wB (wx : W2) : mkSub wx wB = sub0 wB := by
  simp only [wB, map_mul, mkSub_eq_sub0_vy, mkSub_eq_sub0_vz]

private lemma mkSub_eq_sub0_wu2 (wx : W2) : mkSub wx wu2 = sub0 wu2 := by
  simp only [wu2, map_mul, mkSub_eq_sub0_wA, mkSub_eq_sub0_wB]

private lemma mkSub_eq_sub0_wQ1u2 (wx : W2) : mkSub wx wQ1u2 = sub0 wQ1u2 := by
  simp only [wQ1u2, map_mul, mkSub_eq_sub0_wA, mkSub_eq_sub0_wB,
    mkSub_eq_sub0_wu2]

private lemma mkSub_eq_sub0_wv (wx : W2) : mkSub wx wv = sub0 wv := by
  simp only [wv, map_mul, mkSub_eq_sub0_wu2, mkSub_eq_sub0_wQ1u2]

private lemma mkSub_eq_sub0_wQ3u1 (wx : W2) : mkSub wx wQ3u1 = sub0 wQ3u1 := by
  simp only [wQ3u1, map_mul, mkSub_eq_sub0_wu1, mkSub_eq_sub0_vy,
    mkSub_eq_sub0_vz]

private lemma sub1_vy : sub1 vy = sub0 vy := rfl
private lemma sub1_vz : sub1 vz = sub0 vz := rfl
private lemma sub1_wu1 : sub1 wu1 = sub0 wu1 := mkSub_eq_sub0_wu1 _
private lemma sub1_wQ3u1 : sub1 wQ3u1 = sub0 wQ3u1 := mkSub_eq_sub0_wQ3u1 _
private lemma sub1_wv : sub1 wv = sub0 wv := mkSub_eq_sub0_wv _

private lemma sub2_wu1 : sub2 wu1 = sub0 wu1 := mkSub_eq_sub0_wu1 _
private lemma sub2_wu2 : sub2 wu2 = sub0 wu2 := mkSub_eq_sub0_wu2 _
private lemma sub2_wQ1u2 : sub2 wQ1u2 = sub0 wQ1u2 := mkSub_eq_sub0_wQ1u2 _
private lemma sub2_wQ3u1 : sub2 wQ3u1 = sub0 wQ3u1 := mkSub_eq_sub0_wQ3u1 _
private lemma sub2_wv : sub2 wv = sub0 wv := mkSub_eq_sub0_wv _

private lemma sub3_wA : sub3 wA = sub0 wA := mkSub_eq_sub0_wA _
private lemma sub3_wB : sub3 wB = sub0 wB := mkSub_eq_sub0_wB _
private lemma sub3_wu2 : sub3 wu2 = sub0 wu2 := mkSub_eq_sub0_wu2 _
private lemma sub3_wQ1u2 : sub3 wQ1u2 = sub0 wQ1u2 := mkSub_eq_sub0_wQ1u2 _
private lemma sub3_wv : sub3 wv = sub0 wv := mkSub_eq_sub0_wv _

private lemma solves_sub0_eq1 : Solves sub0 eq1 := by
  change sub0 (wP1X * wQ1u2 * wu2 * wQ1X * wv) =
    sub0 (wv * wQ1X * wu2 * wQ1u2 * wP1X)
  have hQ : sub0 wQ1X = sub0 wu2 := by
    simp only [wQ1X, wu2, map_mul, sub0_vx, mul_one]
  have hP : sub0 wP1X = sub0 wu2 := by
    simp only [wP1X, map_mul, sub0_vx, one_mul, mul_one, hQ]
  have hv : sub0 wv = sub0 wu2 * sub0 wQ1u2 * sub0 wu2 := by
    simp only [wv, map_mul]
  simp only [map_mul, hP, hQ, hv, mul_assoc]

private lemma solves_sub3_eq1 : Solves sub3 eq1 := by
  change sub3 (wP1X * wQ1u2 * wu2 * wQ1X * wv) =
    sub3 (wv * wQ1X * wu2 * wQ1u2 * wP1X)
  have hQ : sub3 wQ1X = sub0 wQ1u2 := by
    simp only [wQ1X, wQ1u2, map_mul, sub3_vx, sub3_wA, sub3_wB]
  have hP : sub3 wP1X = sub0 wv := by
    simp only [wP1X, wv, map_mul, sub3_vx, hQ]
  simp only [map_mul, hP, hQ, sub3_wQ1u2, sub3_wu2, sub3_wv]

private lemma solves_sub2_eq1 : Solves sub2 eq1 := by
  change sub2 (wP1X * wQ1u2 * wu2 * wQ1X * wv) =
    sub2 (wv * wQ1X * wu2 * wQ1u2 * wP1X)
  have hP : sub2 wP1X = sub0 wv * sub2 wQ1X * sub0 wv := by
    simp only [wP1X, map_mul, sub2_vx]
  have hv : sub0 wv = sub0 wu2 * sub0 wQ1u2 * sub0 wu2 := by
    simp only [wv, map_mul]
  simp only [map_mul, hP, sub2_wQ1u2, sub2_wu2, sub2_wv, hv, mul_assoc]

private lemma solves_sub0_eq2 : Solves sub0 eq2 := by
  change sub0 (vx * vy * vz) = sub0 (vy * vz * vx)
  simp only [map_mul, sub0_vx, one_mul, mul_one]

private lemma solves_sub1_eq2 : Solves sub1 eq2 := by
  change sub1 (vx * vy * vz) = sub1 (vy * vz * vx)
  simp only [map_mul, sub1, mkSub_vx, mkSub_vy, mkSub_vz, mul_assoc]

private lemma solves_sub3_eq2 : Solves sub3 eq2 := by
  change sub3 (vx * vy * vz) = sub3 (vy * vz * vx)
  have h : sub0 wu2 = (ca * cb) * (ca * cb) * (ca * cb) := by
    rw [wu2_eq_u1]
    simp only [wu1, map_mul, sub0, mkSub_vy, mkSub_vz]
  simp only [map_mul, sub3, mkSub_vx, mkSub_vy, mkSub_vz, h, mul_assoc]

private lemma solves_sub0_eq3 : Solves sub0 eq3 := by
  change sub0 (wP3X * wQ3u1 * wu1 * wQ3X * wv) =
    sub0 (wv * wQ3X * wu1 * wQ3u1 * wP3X)
  have hQ : sub0 wQ3X = sub0 wu1 := by
    simp only [wQ3X, wu1, map_mul, sub0_vx, one_mul, mul_one]
  have hP : sub0 wP3X = sub0 wu1 := by
    simp only [wP3X, map_mul, sub0_vx, one_mul, mul_one, hQ]
  have hv : sub0 wv = sub0 wu1 * sub0 wQ3u1 * sub0 wu1 := by
    rw [wv_eq_u1]
    simp only [map_mul]
  simp only [map_mul, hP, hQ, hv, mul_assoc]

private lemma solves_sub1_eq3 : Solves sub1 eq3 := by
  change sub1 (wP3X * wQ3u1 * wu1 * wQ3X * wv) =
    sub1 (wv * wQ3X * wu1 * wQ3u1 * wP3X)
  have hQ : sub1 wQ3X = sub0 wQ3u1 := by
    simp only [wQ3X, wQ3u1, map_mul, sub1_vx, sub1_vy, sub1_vz]
  have hP : sub1 wP3X = sub0 wv := by
    rw [wv_eq_u1]
    simp only [wP3X, map_mul, sub1_vx, hQ]
  simp only [map_mul, hP, hQ, sub1_wQ3u1, sub1_wu1, sub1_wv]

private lemma solves_sub2_eq3 : Solves sub2 eq3 := by
  change sub2 (wP3X * wQ3u1 * wu1 * wQ3X * wv) =
    sub2 (wv * wQ3X * wu1 * wQ3u1 * wP3X)
  have hP : sub2 wP3X = sub0 wv * sub2 wQ3X * sub0 wv := by
    simp only [wP3X, map_mul, sub2_vx]
  have hv : sub0 wv = sub0 wu1 * sub0 wQ3u1 * sub0 wu1 := by
    rw [wv_eq_u1]
    simp only [map_mul]
  simp only [map_mul, hP, sub2_wQ3u1, sub2_wu1, sub2_wv, hv, mul_assoc]

private lemma toList_mul (u v : W2) :
    FreeMonoid.toList (u * v) = FreeMonoid.toList u ++ FreeMonoid.toList v := rfl

private lemma toList_ca : FreeMonoid.toList ca = [false] := rfl
private lemma toList_cb : FreeMonoid.toList cb = [true] := rfl

private lemma toList_sub0_wv :
    FreeMonoid.toList (sub0 wv) =
      [false, true, false, true, false, true, false, true, false,
       false, true, false, true, false, true, true,
       false, true, false, true, false, true, false, true] := by
  simp only [wv, wQ1u2, wu2, wA, wB, map_mul, sub0, mkSub_vy, mkSub_vz,
    toList_mul, toList_ca, toList_cb, List.cons_append, List.nil_append]

private lemma not_solves_sub1_eq1 : ¬ Solves sub1 eq1 := by
  intro h
  have hL : (FreeMonoid.toList (sub1 eq1.1))[5]? = some false := by
    have h1 : FreeMonoid.toList (sub1 wP1X) =
        [false, true, false, true, false, false, true, true,
         false, true, false, true] := by
      simp only [wP1X, wQ1X, wA, wB, map_mul, sub1, mkSub_vx, mkSub_vy,
        mkSub_vz, toList_mul, toList_ca, toList_cb, List.cons_append,
        List.nil_append]
    have hSplit : eq1.1 = wP1X * (wQ1u2 * wu2 * wQ1X * wv) := by
      simp only [eq1, mul_assoc]
    rw [hSplit, map_mul, toList_mul, h1]
    rfl
  have hR : (FreeMonoid.toList (sub1 eq1.2))[5]? = some true := by
    have hSplit : eq1.2 = wv * (wQ1X * wu2 * wQ1u2 * wP1X) := by
      simp only [eq1, mul_assoc]
    rw [hSplit, map_mul, toList_mul, sub1_wv, toList_sub0_wv]
    rfl
  have hEq : (FreeMonoid.toList (sub1 eq1.1))[5]? =
      (FreeMonoid.toList (sub1 eq1.2))[5]? :=
    congrArg (fun w => (FreeMonoid.toList w)[5]?) h
  rw [hL, hR] at hEq
  exact Option.some.inj hEq |> Bool.noConfusion

private lemma not_solves_sub2_eq2 : ¬ Solves sub2 eq2 := by
  intro h
  have hL : (FreeMonoid.toList (sub2 eq2.1))[9]? = some false := by
    have hSplit : eq2.1 = vx * (vy * vz) := by
      simp only [eq2, mul_assoc]
    rw [hSplit, map_mul, toList_mul, sub2_vx, toList_sub0_wv]
    rfl
  have hR : (FreeMonoid.toList (sub2 eq2.2))[9]? = some true := by
    have hSplit : eq2.2 = (vy * vz) * vx := rfl
    have hyz : FreeMonoid.toList (sub2 (vy * vz)) = [false, true] := by
      simp only [map_mul, sub2, mkSub_vy, mkSub_vz, toList_mul, toList_ca,
        toList_cb, List.cons_append, List.nil_append]
    rw [hSplit, map_mul, toList_mul, hyz, sub2_vx, toList_sub0_wv]
    rfl
  have hEq : (FreeMonoid.toList (sub2 eq2.1))[9]? =
      (FreeMonoid.toList (sub2 eq2.2))[9]? :=
    congrArg (fun w => (FreeMonoid.toList w)[9]?) h
  rw [hL, hR] at hEq
  exact Option.some.inj hEq |> Bool.noConfusion

private lemma not_solves_sub3_eq3 : ¬ Solves sub3 eq3 := by
  intro h
  have hL : (FreeMonoid.toList (sub3 eq3.1))[9]? = some true := by
    have h4 : FreeMonoid.toList (sub3 (vx * vx)) =
        [false, true, false, true, false, true,
         false, true, false, true, false, true] := by
      simp only [map_mul, sub3_vx, wu2_eq_u1, wu1, sub0, mkSub_vy, mkSub_vz,
        toList_mul, toList_ca, toList_cb, List.cons_append, List.nil_append]
    have hSplit : eq3.1 = (vx * vx) *
        (vx * vx * vy * (vx * vx * vx) * vz * (vx * vx * vx) * vx *
          wQ3u1 * wu1 * wQ3X * wv) := by
      simp only [eq3, wP3X, wQ3X, mul_assoc]
    rw [hSplit, map_mul, toList_mul, h4]
    rfl
  have hR : (FreeMonoid.toList (sub3 eq3.2))[9]? = some false := by
    have hSplit : eq3.2 = wv * (wQ3X * wu1 * wQ3u1 * wP3X) := by
      simp only [eq3, mul_assoc]
    rw [hSplit, map_mul, toList_mul, sub3_wv, toList_sub0_wv]
    rfl
  have hEq : (FreeMonoid.toList (sub3 eq3.1))[9]? =
      (FreeMonoid.toList (sub3 eq3.2))[9]? :=
    congrArg (fun w => (FreeMonoid.toList w)[9]?) h
  rw [hL, hR] at hEq
  exact Option.some.inj hEq |> Bool.noConfusion

private lemma nonperiodic_sub0 :
    ¬ ∃ p : W2, ∀ i : Fin 3, ∃ k : ℕ, sub0 (FreeMonoid.of i) = p ^ k := by
  rintro ⟨p, hp⟩
  obtain ⟨k1, hk1⟩ := hp 1
  obtain ⟨k2, hk2⟩ := hp 2
  have hlen_pow : ∀ (w : W2) (k : ℕ),
      (FreeMonoid.toList (w ^ k)).length =
        k * (FreeMonoid.toList w).length := by
    intro w k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, toList_mul, List.length_append, ih, Nat.succ_mul]
  have h1 : FreeMonoid.toList (p ^ k1) = [false] :=
    congrArg FreeMonoid.toList hk1.symm
  have h2 : FreeMonoid.toList (p ^ k2) = [true] :=
    congrArg FreeMonoid.toList hk2.symm
  have hl1 : k1 * (FreeMonoid.toList p).length = 1 := by
    rw [← hlen_pow, h1]; rfl
  have hl2 : k2 * (FreeMonoid.toList p).length = 1 := by
    rw [← hlen_pow, h2]; rfl
  have hlp_pos : 0 < (FreeMonoid.toList p).length := by
    by_contra h0
    have hz : (FreeMonoid.toList p).length = 0 := by omega
    rw [hz, mul_zero] at hl1
    omega
  have hk1_eq : k1 = 1 := by nlinarith
  have hk2_eq : k2 = 1 := by nlinarith
  rw [hk1_eq, pow_one] at hk1
  rw [hk2_eq, pow_one] at hk2
  have hcontra : ca = cb := hk1.trans hk2.symm
  have hlist : ([false] : List Bool) = [true] :=
    congrArg FreeMonoid.toList hcontra
  exact List.cons.inj hlist |>.1 |> Bool.noConfusion

private lemma eq1_ne_eq2 : eq1 ≠ eq2 := by
  intro h
  have hl := congrArg (fun e : W3 × W3 => (FreeMonoid.toList e.1).length) h
  have hlen1 : (FreeMonoid.toList eq1.1).length = 58 := by
    simp only [eq1, wP1X, wQ1X, wQ1u2, wv, wu2, wA, wB, vx, vy, vz,
      FreeMonoid.toList_mul, FreeMonoid.toList_of, List.length_append,
      List.length_singleton]
  have hlen2 : (FreeMonoid.toList eq2.1).length = 3 := by
    simp only [eq2, vx, vy, vz,
      FreeMonoid.toList_mul, FreeMonoid.toList_of, List.length_append,
      List.length_singleton]
  omega

private lemma eq1_ne_eq3 : eq1 ≠ eq3 := by
  intro h
  have hl := congrArg (fun e : W3 × W3 => (FreeMonoid.toList e.1).length) h
  have hlen1 : (FreeMonoid.toList eq1.1).length = 58 := by
    simp only [eq1, wP1X, wQ1X, wQ1u2, wv, wu2, wA, wB, vx, vy, vz,
      FreeMonoid.toList_mul, FreeMonoid.toList_of, List.length_append,
      List.length_singleton]
  have hlen3 : (FreeMonoid.toList eq3.1).length = 70 := by
    simp only [eq3, wP3X, wQ3X, wQ3u1, wv, wu1, wu2, wQ1u2, wA, wB, vx, vy, vz,
      FreeMonoid.toList_mul, FreeMonoid.toList_of, List.length_append,
      List.length_singleton]
  omega

private lemma eq2_ne_eq3 : eq2 ≠ eq3 := by
  intro h
  have hl := congrArg (fun e : W3 × W3 => (FreeMonoid.toList e.1).length) h
  have hlen2 : (FreeMonoid.toList eq2.1).length = 3 := by
    simp only [eq2, vx, vy, vz,
      FreeMonoid.toList_mul, FreeMonoid.toList_of, List.length_append,
      List.length_singleton]
  have hlen3 : (FreeMonoid.toList eq3.1).length = 70 := by
    simp only [eq3, wP3X, wQ3X, wQ3u1, wv, wu1, wu2, wQ1u2, wA, wB, vx, vy, vz,
      FreeMonoid.toList_mul, FreeMonoid.toList_of, List.length_append,
      List.length_singleton]
  omega

private lemma encard_S : ({eq1, eq2, eq3} : Set (W3 × W3)).encard = 3 := by
  rw [Set.encard_insert_of_notMem, Set.encard_insert_of_notMem,
    Set.encard_singleton]
  · norm_num
  · simp [eq2_ne_eq3]
  · simp [eq1_ne_eq2, eq1_ne_eq3]

end OMA.Arxiv180509535

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1805_09535.main) := by
  intro hmain
  let S : Set (FreeMonoid (Fin 3) × FreeMonoid (Fin 3)) :=
    {OMA.Arxiv180509535.eq1, OMA.Arxiv180509535.eq2, OMA.Arxiv180509535.eq3}
  have hindep : ∀ e ∈ S, ∃ h : FreeMonoid (Fin 3) →* FreeMonoid Bool,
      (∀ f ∈ S, f ≠ e → OMA.S_arxiv_1805_09535.Solves h f) ∧
      ¬ OMA.S_arxiv_1805_09535.Solves h e := by
    intro e he
    rcases he with rfl | rfl | rfl
    · refine ⟨OMA.Arxiv180509535.sub1, ?_,
        OMA.Arxiv180509535.not_solves_sub1_eq1⟩
      intro f hf hne
      rcases hf with rfl | rfl | rfl
      · exact absurd rfl hne
      · exact OMA.Arxiv180509535.solves_sub1_eq2
      · exact OMA.Arxiv180509535.solves_sub1_eq3
    · refine ⟨OMA.Arxiv180509535.sub2, ?_,
        OMA.Arxiv180509535.not_solves_sub2_eq2⟩
      intro f hf hne
      rcases hf with rfl | rfl | rfl
      · exact OMA.Arxiv180509535.solves_sub2_eq1
      · exact absurd rfl hne
      · exact OMA.Arxiv180509535.solves_sub2_eq3
    · refine ⟨OMA.Arxiv180509535.sub3, ?_,
        OMA.Arxiv180509535.not_solves_sub3_eq3⟩
      intro f hf hne
      rcases hf with rfl | rfl | rfl
      · exact OMA.Arxiv180509535.solves_sub3_eq1
      · exact OMA.Arxiv180509535.solves_sub3_eq2
      · exact absurd rfl hne
  have hnonper : ∃ h : FreeMonoid (Fin 3) →* FreeMonoid Bool,
      (∀ e ∈ S, OMA.S_arxiv_1805_09535.Solves h e) ∧
      ¬ ∃ p : FreeMonoid Bool,
        ∀ i : Fin 3, ∃ k : ℕ, h (FreeMonoid.of i) = p ^ k := by
    refine ⟨OMA.Arxiv180509535.sub0, ?_, OMA.Arxiv180509535.nonperiodic_sub0⟩
    intro e he
    rcases he with rfl | rfl | rfl
    · exact OMA.Arxiv180509535.solves_sub0_eq1
    · exact OMA.Arxiv180509535.solves_sub0_eq2
    · exact OMA.Arxiv180509535.solves_sub0_eq3
  have hle : S.encard ≤ 2 := hmain Bool S hindep hnonper
  rw [OMA.Arxiv180509535.encard_S] at hle
  norm_num at hle
