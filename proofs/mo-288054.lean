import OMAStatements.S_mo_288054

namespace OMA.S_mo_288054_Proof

open OMA.S_mo_288054

/-! ### Helper lemmas for `AbGroup`, `signMul`, `stasheffSum`, `HasDegrees` -/

private lemma ab_neg_zero (A : AbGroup) : A.neg A.zero = A.zero := by
  have h := A.neg_add_cancel A.zero
  rw [A.add_zero] at h
  exact h

private lemma ab_add_neg_cancel (A : AbGroup) (a : A.carrier) : A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.neg_add_cancel]

private lemma signMul_zero (A : AbGroup) (k : Nat) : signMul A k A.zero = A.zero := by
  unfold signMul
  split
  · rfl
  · exact ab_neg_zero A

private lemma stasheffInner_zero (A : AbGroup) (m : List A.carrier → A.carrier)
    (xs : List A.carrier) (r maxS : Nat)
    (h : ∀ s, s < maxS →
      m (xs.take r ++ [m ((xs.drop r).take (s + 1))] ++ xs.drop (r + (s + 1))) = A.zero) :
    stasheffInner A m xs r maxS = A.zero := by
  induction maxS with
  | zero => rfl
  | succ s ih =>
    unfold stasheffInner
    dsimp only
    rw [ih (fun s' hs' => h s' (Nat.lt_succ_of_lt hs')), h s (Nat.lt_succ_self s),
      signMul_zero, A.zero_add]

private lemma stasheffOuter_zero (A : AbGroup) (m : List A.carrier → A.carrier)
    (xs : List A.carrier) (maxR : Nat)
    (h : ∀ r s, r < maxR → s < xs.length - r →
      m (xs.take r ++ [m ((xs.drop r).take (s + 1))] ++ xs.drop (r + (s + 1))) = A.zero) :
    stasheffOuter A m xs maxR = A.zero := by
  induction maxR with
  | zero => rfl
  | succ r ih =>
    unfold stasheffOuter
    rw [ih (fun r' s hr' hs => h r' s (Nat.lt_succ_of_lt hr') hs),
      stasheffInner_zero A m xs r (xs.length - r) (fun s hs => h r s (Nat.lt_succ_self r) hs),
      A.zero_add]

/-! ### Part 1: `DgAlg` gives an `AInfAlg` with cutoff 2 -/

private lemma dgOp_zero_arg (D : DgAlg) (xs : List D.G.A.carrier) (h : D.G.A.zero ∈ xs) :
    dgOp D xs = D.G.A.zero := by
  match xs with
  | [] => cases h
  | [x] =>
    have hx : x = D.G.A.zero := by
      cases h with
      | head => rfl
      | tail _ h' => cases h'
    rw [hx]; exact D.d_zero
  | [x, y] =>
    cases h with
    | head => exact D.mul_zero_left y
    | tail _ h' =>
      cases h' with
      | head => exact D.mul_zero_right x
      | tail _ h'' => cases h''
  | _ :: _ :: _ :: _ => rfl

private lemma dgOp_deg (D : DgAlg) (ds : List Int) (xs : List D.G.A.carrier)
    (h : HasDegrees D.G ds xs) :
    D.G.inDeg (listSum ds + 2 - (xs.length : Int)) (dgOp D xs) := by
  match ds, xs with
  | [], [] =>
    exact D.G.zero_inDeg _
  | [d], [x] =>
    rcases h with ⟨hx, _⟩
    have heq : listSum [d] + 2 - ([x].length : Int) = d + 1 := by
      simp [listSum]; omega
    rw [heq]
    exact D.d_deg d x hx
  | [d1, d2], [x, y] =>
    rcases h with ⟨hx, hy, _⟩
    have heq : listSum [d1, d2] + 2 - ([x, y].length : Int) = d1 + d2 := by
      simp [listSum]
    rw [heq]
    exact D.mul_deg d1 d2 x y hx hy
  | _ :: _ :: _ :: _, _ :: _ :: _ :: _ =>
    exact D.G.zero_inDeg _
  | [], _ :: _ | _ :: _, [] | [_], _ :: _ :: _ | _ :: _ :: _, [_]
  | [_, _], _ :: _ :: _ :: _ | _ :: _ :: _ :: _, [_, _] =>
    exact False.elim (by simp [HasDegrees] at h)

private lemma dgOp_stasheff (D : DgAlg) (xs : List D.G.A.carrier) (hlen : 1 ≤ xs.length) :
    stasheffSum D.G.A (dgOp D) xs = D.G.A.zero := by
  match xs with
  | [] => simp at hlen
  | [x] =>
    simp [stasheffSum, stasheffOuter, stasheffInner, dgOp, signMul, D.G.A.zero_add, D.d_sq]
  | [x, y] =>
    simp [stasheffSum, stasheffOuter, stasheffInner, dgOp, signMul, D.G.A.zero_add, D.leibniz]
    rw [D.G.A.add_assoc, D.G.A.add_comm (D.G.A.neg (D.mul (D.d x) y)),
      D.G.A.add_assoc (D.mul (D.d x) y), ab_add_neg_cancel, D.G.A.add_zero, ab_add_neg_cancel]
  | [x, y, z] =>
    simp [stasheffSum, stasheffOuter, stasheffInner, dgOp, signMul, D.d_zero, D.mul_assoc,
      ab_neg_zero, D.G.A.zero_add, D.G.A.add_zero, D.G.A.neg_add_cancel]
  | x :: y :: z :: w :: rest =>
    unfold stasheffSum
    apply stasheffOuter_zero
    intro r s hr hs
    by_cases hs2 : s + 1 ≤ 2
    · have hlen_out : 3 ≤ (List.take r (x :: y :: z :: w :: rest) ++
          [dgOp D (List.take (s + 1) (List.drop r (x :: y :: z :: w :: rest)))] ++
          List.drop (r + (s + 1)) (x :: y :: z :: w :: rest)).length := by
        simp only [List.length_append, List.length_cons, List.length_nil, List.length_take,
          List.length_drop] at hs hr ⊢
        omega
      generalize (List.take r (x :: y :: z :: w :: rest) ++
          [dgOp D (List.take (s + 1) (List.drop r (x :: y :: z :: w :: rest)))] ++
          List.drop (r + (s + 1)) (x :: y :: z :: w :: rest)) = ys at hlen_out ⊢
      match ys with
      | [] | [_] | [_, _] => simp at hlen_out
      | _ :: _ :: _ :: _ => rfl
    · have hinner_len : 3 ≤ (List.take (s + 1) (List.drop r (x :: y :: z :: w :: rest))).length := by
        simp only [List.length_take, List.length_drop] at hs hr ⊢
        omega
      have hinner : dgOp D (List.take (s + 1) (List.drop r (x :: y :: z :: w :: rest))) = D.G.A.zero := by
        generalize List.take (s + 1) (List.drop r (x :: y :: z :: w :: rest)) = zs at hinner_len ⊢
        match zs with
        | [] | [_] | [_, _] => simp at hinner_len
        | _ :: _ :: _ :: _ => rfl
      rw [hinner]
      exact dgOp_zero_arg D _ (by simp)

private lemma part1 (D : DgAlg) :
    (∀ (ds : List Int) (xs : List D.G.A.carrier),
      HasDegrees D.G ds xs → D.G.inDeg (listSum ds + 2 - (xs.length : Int)) (dgOp D xs)) ∧
    (∀ xs : List D.G.A.carrier, 1 ≤ xs.length → stasheffSum D.G.A (dgOp D) xs = D.G.A.zero) ∧
    (∀ (a b : Int), IsBoundedIn D.G a b →
      ∃ B : AInfAlg D.G, B.m = dgOp D ∧ IsAFinCutoff B 2 ∧ IsAFin B) := by
  refine ⟨dgOp_deg D, dgOp_stasheff D, fun a b hbdd => ?_⟩
  let B : AInfAlg D.G :=
    { m := dgOp D
      m_zero_arg := dgOp_zero_arg D
      m_deg := dgOp_deg D
      stasheff := dgOp_stasheff D }
  have hcut : IsAFinCutoff B 2 := by
    intro ds xs _ hgt
    match xs with
    | [] | [_] | [_, _] => simp at hgt
    | _ :: _ :: _ :: _ => rfl
  exact ⟨B, rfl, hcut, ⟨⟨a, b, hbdd⟩, ⟨2, hcut⟩⟩⟩

/-! ### Part 2 & 3: Automatic `A_fin` for degree-bounded `A_infinity`-algebras -/

private lemma listSum_ge_of_nonzero {G : GradedAb} {a b : Int} (hbdd : IsBoundedIn G a b)
    (ds : List Int) (xs : List G.A.carrier) (hdeg : HasDegrees G ds xs)
    (hnz : G.A.zero ∉ xs) :
    (xs.length : Int) * a ≤ listSum ds := by
  induction ds generalizing xs with
  | nil =>
    cases xs with
    | nil => simp [listSum]
    | cons _ _ => exact False.elim hdeg
  | cons d ds ih =>
    cases xs with
    | nil => exact False.elim hdeg
    | cons x xs =>
      rcases hdeg with ⟨hx, hxs⟩
      have hx_ne : x ≠ G.A.zero := fun h => hnz (h ▸ List.Mem.head xs)
      have hnz' : G.A.zero ∉ xs := fun h => hnz (List.Mem.tail x h)
      have hda : a ≤ d := by
        by_cases hlt : d < a
        · exact False.elim (hx_ne (hbdd d x (Or.inl hlt) hx))
        · omega
      have hih := ih xs hxs hnz'
      simp only [List.length_cons, listSum]
      grind

private lemma listSum_le_of_nonzero {G : GradedAb} {a b : Int} (hbdd : IsBoundedIn G a b)
    (ds : List Int) (xs : List G.A.carrier) (hdeg : HasDegrees G ds xs)
    (hnz : G.A.zero ∉ xs) :
    listSum ds ≤ (xs.length : Int) * b := by
  induction ds generalizing xs with
  | nil =>
    cases xs with
    | nil => simp [listSum]
    | cons _ _ => exact False.elim hdeg
  | cons d ds ih =>
    cases xs with
    | nil => exact False.elim hdeg
    | cons x xs =>
      rcases hdeg with ⟨hx, hxs⟩
      have hx_ne : x ≠ G.A.zero := fun h => hnz (h ▸ List.Mem.head xs)
      have hnz' : G.A.zero ∉ xs := fun h => hnz (List.Mem.tail x h)
      have hdb : d ≤ b := by
        by_cases hgt : b < d
        · exact False.elim (hx_ne (hbdd d x (Or.inr hgt) hx))
        · omega
      have hih := ih xs hxs hnz'
      simp only [List.length_cons, listSum]
      grind

private lemma part2 (G : GradedAb) (B : AInfAlg G) (a b : Int) (ha : 2 ≤ a)
    (hbdd : IsBoundedIn G a b) :
    (∀ (ds : List Int) (xs : List G.A.carrier),
      HasDegrees G ds xs → b < (xs.length : Int) * (a - 1) + 2 → B.m xs = G.A.zero) ∧
    IsAFin B := by
  have hvan : ∀ (ds : List Int) (xs : List G.A.carrier),
      HasDegrees G ds xs → b < (xs.length : Int) * (a - 1) + 2 → B.m xs = G.A.zero := by
    intro ds xs hdeg hgt
    by_cases hzero : G.A.zero ∈ xs
    · exact B.m_zero_arg xs hzero
    · have hsum := listSum_ge_of_nonzero hbdd ds xs hdeg hzero
      have hmdeg := B.m_deg ds xs hdeg
      exact hbdd _ (B.m xs) (Or.inr (by grind)) hmdeg
  refine ⟨hvan, ⟨a, b, hbdd⟩, (b - 2).toNat + 1, fun ds xs hdeg hN => hvan ds xs hdeg ?_⟩
  have h1 : (xs.length : Int) * 1 ≤ (xs.length : Int) * (a - 1) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  omega

private lemma part3 (G : GradedAb) (B : AInfAlg G) (a b : Int) (hb : b ≤ 0)
    (hbdd : IsBoundedIn G a b) :
    (∀ (ds : List Int) (xs : List G.A.carrier),
      HasDegrees G ds xs → 2 - (xs.length : Int) * (1 - b) < a → B.m xs = G.A.zero) ∧
    IsAFin B := by
  have hvan : ∀ (ds : List Int) (xs : List G.A.carrier),
      HasDegrees G ds xs → 2 - (xs.length : Int) * (1 - b) < a → B.m xs = G.A.zero := by
    intro ds xs hdeg hlt
    by_cases hzero : G.A.zero ∈ xs
    · exact B.m_zero_arg xs hzero
    · have hsum := listSum_le_of_nonzero hbdd ds xs hdeg hzero
      have hmdeg := B.m_deg ds xs hdeg
      exact hbdd _ (B.m xs) (Or.inl (by grind)) hmdeg
  refine ⟨hvan, ⟨a, b, hbdd⟩, (2 - a).toNat + 1, fun ds xs hdeg hN => hvan ds xs hdeg ?_⟩
  have h1 : (xs.length : Int) * 1 ≤ (xs.length : Int) * (1 - b) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  omega

/-! ### Part 4: Minimal bounded non-`A_fin` example on `deg12Graded` -/

private lemma prodFst_eq_zero_of_mem_fst_zero (xs : List (Int × Int))
    (p : Int × Int) (hp : p ∈ xs) (hp1 : p.1 = 0) : prodFst xs = 0 := by
  induction xs with
  | nil => cases hp
  | cons q qs ih =>
    cases hp with
    | head => unfold prodFst; rw [hp1]; simp
    | tail _ h' => unfold prodFst; rw [ih h']; simp

private lemma listSum_eq_len_of_prodFst_ne_zero (ds : List Int) (xs : List (Int × Int))
    (hdeg : HasDegrees deg12Graded ds xs) (hprod : prodFst xs ≠ 0) :
    listSum ds = (xs.length : Int) := by
  induction ds generalizing xs with
  | nil =>
    cases xs with
    | nil => rfl
    | cons _ _ => exact False.elim hdeg
  | cons d ds ih =>
    cases xs with
    | nil => exact False.elim hdeg
    | cons p ps =>
      rcases hdeg with ⟨hp, hps⟩
      have hp1_ne : p.1 ≠ 0 := by
        intro h0; apply hprod; unfold prodFst; rw [h0]; simp
      have hps_ne : prodFst ps ≠ 0 := by
        intro h0; apply hprod; unfold prodFst; rw [h0]; simp
      have hd1 : d = 1 := by
        rcases hp with ⟨h1, _⟩ | ⟨_, h0⟩ | ⟨h0, _⟩
        · exact h1
        · exact False.elim (hp1_ne h0)
        · exact False.elim (hp1_ne h0)
      have hih := ih ps hps hps_ne
      simp only [listSum, List.length_cons, hd1, hih]
      omega

private lemma prodFst_replicate_one (n : Nat) : prodFst (List.replicate n (1, 0)) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [List.replicate_succ, prodFst, ih]

private lemma hasDegrees_replicate_one (n : Nat) :
    HasDegrees deg12Graded (List.replicate n 1) (List.replicate n (1, 0)) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    simp only [List.replicate_succ, HasDegrees]
    exact ⟨Or.inl ⟨rfl, rfl⟩, ih⟩

private lemma part4 :
    ∃ B : AInfAlg deg12Graded,
      B.m = infMasseyOp ∧
      (∀ x : deg12Graded.A.carrier, B.m [x] = deg12Graded.A.zero) ∧
      IsBoundedIn deg12Graded 1 2 ∧
      ¬ IsAFin B := by
  let B : AInfAlg deg12Graded :=
    { m := infMasseyOp
      m_zero_arg := fun xs h => by
        unfold infMasseyOp
        split
        · rfl
        · rw [prodFst_eq_zero_of_mem_fst_zero xs (0, 0) h rfl]; rfl
      m_deg := fun ds xs hdeg => by
        unfold infMasseyOp
        split
        · exact deg12Graded.zero_inDeg _
        · by_cases hprod : prodFst xs = 0
          · rw [hprod]; exact deg12Graded.zero_inDeg _
          · have hsum : listSum ds = (xs.length : Int) :=
              listSum_eq_len_of_prodFst_ne_zero ds xs hdeg hprod
            have hdeg2 : listSum ds + 2 - (xs.length : Int) = 2 := by rw [hsum]; omega
            right; left
            exact ⟨hdeg2, rfl⟩
      stasheff := fun xs _ => by
        unfold stasheffSum
        apply stasheffOuter_zero
        intro r s _ _
        let ys : List (Int × Int) := xs
        let inner : Int × Int := infMasseyOp (List.take (s + 1) (List.drop r ys))
        have hfst0 : inner.1 = 0 := by
          dsimp [inner, infMasseyOp]; split <;> rfl
        change (if (List.take r ys ++ [inner] ++ List.drop (r + (s + 1)) ys).length < 2 then
          (0, 0) else (0, prodFst (List.take r ys ++ [inner] ++ List.drop (r + (s + 1)) ys))) = (0, 0)
        split
        · rfl
        · rw [prodFst_eq_zero_of_mem_fst_zero _ inner (by simp) hfst0] }
  refine ⟨B, rfl, fun _ => rfl, ?_, ?_⟩
  · intro d p hd hp
    rcases hp with ⟨h1, hp2⟩ | ⟨h2, hp1⟩ | ⟨hp1, hp2⟩
    · omega
    · omega
    · exact Prod.ext hp1 hp2
  · rintro ⟨_, N, hcut⟩
    have hlen : N < (List.replicate (N + 2) ((1 : Int), (0 : Int))).length := by simp
    have h := hcut (List.replicate (N + 2) 1) (List.replicate (N + 2) ((1 : Int), (0 : Int)))
      (hasDegrees_replicate_one (N + 2)) hlen
    change infMasseyOp (List.replicate (N + 2) (1, 0)) = (0, 0) at h
    unfold infMasseyOp at h
    rw [if_neg (by simp), prodFst_replicate_one] at h
    have h1 := congrArg Prod.snd h
    dsimp only at h1
    omega

end OMA.S_mo_288054_Proof

theorem OMA.solution : type_of% @OMA.S_mo_288054.main :=
  ⟨OMA.S_mo_288054_Proof.part1, OMA.S_mo_288054_Proof.part2,
   OMA.S_mo_288054_Proof.part3, OMA.S_mo_288054_Proof.part4⟩
