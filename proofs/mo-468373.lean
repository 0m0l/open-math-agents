import OMAStatements.S_mo_468373

/-!
# Proof for MO-468373: Vanishing differential of Brown–Gersten–Quillen spectral sequence

Purely constructive first-principles proof (zero `Classical.choice`) of all
parts of `OMA.S_mo_468373.main`:
1. Explicit 3×3 Cramer/adjugate identities over `ℤ` establishing sharpness of
   the dual cone monoid `S_σ`, injectivity of `coneCoords`, and via the
   lexicographic total order on `ℤ³` leading-term cancellation in Cauchy
   convolution, showing every unit of `D[S_σ]` is a constant unit in `Dˣ`.
2. Naturality of `d_2^{0,-1}` under a spectral-sequence morphism surjective on
   `E_2^{0,-1}` from a base with `E_2^{2,-2} = 0`.
3. Homology isomorphism `E_r^{p,q} ≅ E_{r+1}^{p,q}` whenever incoming and
   outgoing `d_r` vanish, yielding `E_2^{2,-2} ≅ E_r^{2,-2}` and
   `E_r^{3,-3} = 0` for all `r ≥ 2` on the 3-fold strip `0 ≤ p ≤ 3`.
-/

namespace OMA.P_mo_468373

open OMA.S_mo_468373

/-! ### Part 1: Linear algebra in `ℤ³`, sharpness, and units of `D[S_σ]` -/

private def vecAdd (u v : Vec3) : Vec3 :=
  (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2)

private theorem cramer_x (v1 v2 v3 m : Vec3) :
    det3 v1 v2 v3 * m.1 =
      (v2.2.1 * v3.2.2 - v2.2.2 * v3.2.1) * dot3 m v1 -
      (v1.2.1 * v3.2.2 - v1.2.2 * v3.2.1) * dot3 m v2 +
      (v1.2.1 * v2.2.2 - v1.2.2 * v2.2.1) * dot3 m v3 := by
  unfold det3 dot3
  grind

private theorem cramer_y (v1 v2 v3 m : Vec3) :
    det3 v1 v2 v3 * m.2.1 =
      -(v2.1 * v3.2.2 - v2.2.2 * v3.1) * dot3 m v1 +
      (v1.1 * v3.2.2 - v1.2.2 * v3.1) * dot3 m v2 -
      (v1.1 * v2.2.2 - v1.2.2 * v2.1) * dot3 m v3 := by
  unfold det3 dot3
  grind

private theorem cramer_z (v1 v2 v3 m : Vec3) :
    det3 v1 v2 v3 * m.2.2 =
      (v2.1 * v3.2.1 - v2.2.1 * v3.1) * dot3 m v1 -
      (v1.1 * v3.2.1 - v1.2.1 * v3.1) * dot3 m v2 +
      (v1.1 * v2.2.1 - v1.2.1 * v2.1) * dot3 m v3 := by
  unfold det3 dot3
  grind

private theorem eq_zero_of_dots_zero {v1 v2 v3 m : Vec3}
    (hdet : det3 v1 v2 v3 ≠ 0)
    (h1 : dot3 m v1 = 0) (h2 : dot3 m v2 = 0) (h3 : dot3 m v3 = 0) :
    m = (0, 0, 0) := by
  have hx : det3 v1 v2 v3 * m.1 = 0 := by
    rw [cramer_x, h1, h2, h3]; simp
  have hy : det3 v1 v2 v3 * m.2.1 = 0 := by
    rw [cramer_y, h1, h2, h3]; simp
  have hz : det3 v1 v2 v3 * m.2.2 = 0 := by
    rw [cramer_z, h1, h2, h3]; simp
  have hm1 : m.1 = 0 := (Int.mul_eq_zero.mp hx).resolve_left hdet
  have hm2 : m.2.1 = 0 := (Int.mul_eq_zero.mp hy).resolve_left hdet
  have hm3 : m.2.2 = 0 := (Int.mul_eq_zero.mp hz).resolve_left hdet
  cases m with
  | mk x yz =>
    cases yz with
    | mk y z =>
      dsimp only at hm1 hm2 hm3
      subst hm1; subst hm2; subst hm3
      rfl

private theorem dot3_vecNeg (u v : Vec3) : dot3 (vecNeg u) v = -dot3 u v := by
  unfold dot3 vecNeg
  grind

private theorem dot3_vecAdd (u w v : Vec3) : dot3 (vecAdd u w) v = dot3 u v + dot3 w v := by
  unfold dot3 vecAdd
  grind

private theorem dot3_vecSub (u w v : Vec3) : dot3 (vecSub u w) v = dot3 u v - dot3 w v := by
  unfold dot3 vecSub
  grind

private theorem dualCone_sharp {v1 v2 v3 m : Vec3} (hdet : det3 v1 v2 v3 ≠ 0)
    (hpos : inDualCone v1 v2 v3 m) (hneg : inDualCone v1 v2 v3 (vecNeg m)) :
    m = (0, 0, 0) := by
  rcases hpos with ⟨h1, h2, h3⟩
  rcases hneg with ⟨hn1, hn2, hn3⟩
  rw [dot3_vecNeg] at hn1 hn2 hn3
  exact eq_zero_of_dots_zero hdet (by omega) (by omega) (by omega)

private def coneCoords (v1 v2 v3 m : Vec3) : Vec3 :=
  (dot3 m v1, dot3 m v2, dot3 m v3)

private theorem coneCoords_inj {v1 v2 v3 : Vec3} (hdet : det3 v1 v2 v3 ≠ 0)
    {u w : Vec3} (h : coneCoords v1 v2 v3 u = coneCoords v1 v2 v3 w) :
    u = w := by
  have h1 : dot3 (vecSub u w) v1 = 0 := by
    rw [dot3_vecSub]
    have := congrArg Prod.fst h
    dsimp only [coneCoords] at this
    omega
  have h2 : dot3 (vecSub u w) v2 = 0 := by
    rw [dot3_vecSub]
    have := congrArg (fun p => p.2.1) h
    dsimp only [coneCoords] at this
    omega
  have h3 : dot3 (vecSub u w) v3 = 0 := by
    rw [dot3_vecSub]
    have := congrArg (fun p => p.2.2) h
    dsimp only [coneCoords] at this
    omega
  have hsub := eq_zero_of_dots_zero hdet h1 h2 h3
  cases u with
  | mk u1 u23 =>
    cases u23 with
    | mk u2 u3 =>
      cases w with
      | mk w1 w23 =>
        cases w23 with
        | mk w2 w3 =>
          unfold vecSub at hsub
          dsimp only at hsub
          have e1 : u1 - w1 = 0 := congrArg Prod.fst hsub
          have e2 : u2 - w2 = 0 := congrArg (fun p => p.2.1) hsub
          have e3 : u3 - w3 = 0 := congrArg (fun p => p.2.2) hsub
          have hu1 : u1 = w1 := by omega
          have hu2 : u2 = w2 := by omega
          have hu3 : u3 = w3 := by omega
          subst hu1; subst hu2; subst hu3
          rfl

private def lexLt (a b : Vec3) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.2.2 < b.2.2)))

private def lexLe (a b : Vec3) : Prop :=
  lexLt a b ∨ a = b

private def lexLeBool (a b : Vec3) : Bool :=
  if a.1 < b.1 then true
  else if a.1 > b.1 then false
  else if a.2.1 < b.2.1 then true
  else if a.2.1 > b.2.1 then false
  else decide (a.2.2 ≤ b.2.2)

private theorem lexLeBool_true {a b : Vec3} (h : lexLeBool a b = true) : lexLe a b := by
  unfold lexLeBool at h
  unfold lexLe lexLt
  split at h
  · left; left; assumption
  · split at h
    · cases h
    · split at h
      · left; right; exact ⟨by omega, Or.inl (by assumption)⟩
      · split at h
        · cases h
        · have hle : a.2.2 ≤ b.2.2 := of_decide_eq_true h
          if heq : a.2.2 = b.2.2 then
            right
            cases a with
            | mk a1 a23 =>
              cases a23 with
              | mk a2 a3 =>
                cases b with
                | mk b1 b23 =>
                  cases b23 with
                  | mk b2 b3 =>
                    dsimp only at *
                    have e1 : a1 = b1 := by omega
                    have e2 : a2 = b2 := by omega
                    subst e1; subst e2; subst heq; rfl
          else
            exact Or.inl (Or.inr ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩)

private theorem lexLeBool_false {a b : Vec3} (h : lexLeBool a b = false) : lexLe b a := by
  unfold lexLeBool at h
  unfold lexLe lexLt
  split at h
  · cases h
  · split at h
    · left; left; omega
    · split at h
      · cases h
      · split at h
        · left; right; exact ⟨by omega, Or.inl (by omega)⟩
        · have hlt : ¬(a.2.2 ≤ b.2.2) := of_decide_eq_false h
          left; right; exact ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩

private theorem lexLe_refl (a : Vec3) : lexLe a a := Or.inr rfl

private theorem lexLe_trans {a b c : Vec3} (hab : lexLe a b) (hbc : lexLe b c) : lexLe a c := by
  rcases hab with h1 | rfl
  · rcases hbc with h2 | rfl
    · left
      unfold lexLt at h1 h2 ⊢
      omega
    · exact Or.inl h1
  · exact hbc

private theorem lexLt_irrefl (a : Vec3) : ¬lexLt a a := by
  unfold lexLt; omega

private theorem lexLt_add_of_lt_le {a1 a2 b1 b2 : Vec3}
    (ha : lexLt a1 a2) (hb : lexLe b1 b2) :
    lexLt (vecAdd a1 b1) (vecAdd a2 b2) := by
  unfold lexLt at ha ⊢
  unfold vecAdd
  rcases hb with hb | rfl
  · unfold lexLt at hb
    dsimp only
    omega
  · dsimp only
    omega

private def maxConeAux (v1 v2 v3 : Vec3) (cur : Vec3) : List Vec3 → Vec3
  | [] => cur
  | y :: ys =>
    if lexLeBool (coneCoords v1 v2 v3 cur) (coneCoords v1 v2 v3 y) then
      maxConeAux v1 v2 v3 y ys
    else
      maxConeAux v1 v2 v3 cur ys

private theorem maxConeAux_mem (v1 v2 v3 : Vec3) :
    ∀ (cur : Vec3) (xs : List Vec3),
      maxConeAux v1 v2 v3 cur xs = cur ∨ maxConeAux v1 v2 v3 cur xs ∈ xs
  | cur, [] => Or.inl rfl
  | cur, y :: ys => by
    unfold maxConeAux
    split
    · rcases maxConeAux_mem v1 v2 v3 y ys with h | h
      · exact Or.inr (by rw [h]; exact List.Mem.head ys)
      · exact Or.inr (List.Mem.tail y h)
    · rcases maxConeAux_mem v1 v2 v3 cur ys with h | h
      · exact Or.inl h
      · exact Or.inr (List.Mem.tail y h)

private theorem maxConeAux_ge (v1 v2 v3 : Vec3) :
    ∀ (cur : Vec3) (xs : List Vec3),
      lexLe (coneCoords v1 v2 v3 cur) (coneCoords v1 v2 v3 (maxConeAux v1 v2 v3 cur xs)) ∧
      ∀ x ∈ xs, lexLe (coneCoords v1 v2 v3 x) (coneCoords v1 v2 v3 (maxConeAux v1 v2 v3 cur xs))
  | cur, [] => ⟨lexLe_refl _, fun _ h => nomatch h⟩
  | cur, y :: ys => by
    unfold maxConeAux
    cases h : lexLeBool (coneCoords v1 v2 v3 cur) (coneCoords v1 v2 v3 y)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hcur_ge_y := lexLeBool_false h
      rcases maxConeAux_ge v1 v2 v3 cur ys with ⟨h1, h2⟩
      refine ⟨h1, fun x hx => ?_⟩
      cases hx with
      | head => exact lexLe_trans hcur_ge_y h1
      | tail _ hmem => exact h2 x hmem
    · simp only [↓reduceIte]
      have hy_ge_cur := lexLeBool_true h
      rcases maxConeAux_ge v1 v2 v3 y ys with ⟨h1, h2⟩
      refine ⟨lexLe_trans hy_ge_cur h1, fun x hx => ?_⟩
      cases hx with
      | head => exact h1
      | tail _ hmem => exact h2 x hmem

private theorem add_zero_D (D : IntDomain) (a : D.Carrier) : D.add a D.zero = a := by
  rw [D.add_comm, D.zero_add]

private theorem mul_zero_D (D : IntDomain) (a : D.Carrier) : D.mul a D.zero = D.zero := by
  have h1 : D.mul a D.zero = D.add (D.mul a D.zero) (D.mul a D.zero) := by
    rw [← D.mul_add, D.zero_add]
  have h2 := congrArg (fun t => D.add t (D.neg (D.mul a D.zero))) h1
  rw [D.add_neg, D.add_assoc, D.add_neg, add_zero_D] at h2
  exact h2.symm

private theorem sumList_eq_zero (D : IntDomain) (h : Vec3 → D.Carrier) :
    ∀ (L : List Vec3), (∀ x ∈ L, h x = D.zero) → sumList D h L = D.zero
  | [], _ => rfl
  | x :: xs, hzero => by
    change D.add (h x) (sumList D h xs) = D.zero
    rw [hzero x (List.Mem.head xs), sumList_eq_zero D h xs (fun y hy => hzero y (List.Mem.tail x hy)),
        D.zero_add]

private theorem sumList_single (D : IntDomain) (h : Vec3 → D.Carrier) :
    ∀ (L : List Vec3) (a : Vec3),
      NoDup L → a ∈ L → (∀ x ∈ L, x ≠ a → h x = D.zero) → sumList D h L = h a
  | [], _, _, hmem, _ => nomatch hmem
  | x :: xs, a, ⟨hnotin, hnodup⟩, hmem, hrest => by
    change D.add (h x) (sumList D h xs) = h a
    cases hmem with
    | head =>
      have htail : sumList D h xs = D.zero :=
        sumList_eq_zero D h xs (fun y hy => hrest y (List.Mem.tail x hy) (fun heq => hnotin (heq ▸ hy)))
      rw [htail, add_zero_D]
    | tail _ hmem' =>
      have hne : x ≠ a := fun heq => hnotin (heq ▸ hmem')
      rw [hrest x (List.Mem.head xs) hne, D.zero_add]
      exact sumList_single D h xs a hnodup hmem' (fun y hy => hrest y (List.Mem.tail x hy))

private theorem vecSub_vecAdd_cancel (a b : Vec3) : vecSub (vecAdd a b) a = b := by
  cases a with
  | mk a1 a23 =>
    cases a23 with
    | mk a2 a3 =>
      cases b with
      | mk b1 b23 =>
        cases b23 with
        | mk b2 b3 =>
          unfold vecSub vecAdd
          dsimp only
          have e1 : a1 + b1 - a1 = b1 := by omega
          have e2 : a2 + b2 - a2 = b2 := by omega
          have e3 : a3 + b3 - a3 = b3 := by omega
          rw [e1, e2, e3]

private theorem vecAdd_vecSub_cancel (x m : Vec3) : vecAdd x (vecSub m x) = m := by
  cases x with
  | mk x1 x23 =>
    cases x23 with
    | mk x2 x3 =>
      cases m with
      | mk m1 m23 =>
        cases m23 with
        | mk m2 m3 =>
          unfold vecAdd vecSub
          dsimp only
          have e1 : x1 + (m1 - x1) = m1 := by omega
          have e2 : x2 + (m2 - x2) = m2 := by omega
          have e3 : x3 + (m3 - x3) = m3 := by omega
          rw [e1, e2, e3]

private theorem monoidAlg_units {v1 v2 v3 : Vec3} (hdet : det3 v1 v2 v3 ≠ 0)
    (D : IntDomain) (f g : MonoidAlgElem D v1 v2 v3)
    (hprod : ∀ m, mulCoeff f g m = if m = (0, 0, 0) then D.one else D.zero) :
    (∀ m, m ≠ (0, 0, 0) → f.coeff m = D.zero) ∧
      D.mul (f.coeff (0, 0, 0)) (g.coeff (0, 0, 0)) = D.one := by
  have h0 : mulCoeff f g (0, 0, 0) = D.one := by
    have := hprod (0, 0, 0)
    simpa only [↓reduceIte] using this
  have hf_ne : f.supp ≠ [] := by
    intro hnil
    unfold mulCoeff at h0
    rw [hnil] at h0
    exact D.zero_ne_one h0
  have hg_ne : g.supp ≠ [] := by
    intro hnil
    have hzero : mulCoeff f g (0, 0, 0) = D.zero := by
      unfold mulCoeff
      apply sumList_eq_zero
      intro x _
      have hg0 : g.coeff (vecSub (0, 0, 0) x) = D.zero :=
        g.supp_zero _ (by rw [hnil]; intro hm; exact nomatch hm)
      rw [hg0, mul_zero_D]
    rw [hzero] at h0
    exact D.zero_ne_one h0
  cases hf_eq : f.supp with
  | nil => exact absurd hf_eq hf_ne
  | cons a0 as =>
    cases hg_eq : g.supp with
    | nil => exact absurd hg_eq hg_ne
    | cons b0 bs =>
      let a := maxConeAux v1 v2 v3 a0 as
      let b := maxConeAux v1 v2 v3 b0 bs
      have ha_mem : a ∈ f.supp := by
        rw [hf_eq]
        rcases maxConeAux_mem v1 v2 v3 a0 as with h | h
        · exact h ▸ List.Mem.head as
        · exact List.Mem.tail a0 h
      have hb_mem : b ∈ g.supp := by
        rw [hg_eq]
        rcases maxConeAux_mem v1 v2 v3 b0 bs with h | h
        · exact h ▸ List.Mem.head bs
        · exact List.Mem.tail b0 h
      have ha_max : ∀ x ∈ f.supp, lexLe (coneCoords v1 v2 v3 x) (coneCoords v1 v2 v3 a) := by
        intro x hx
        rw [hf_eq] at hx
        rcases maxConeAux_ge v1 v2 v3 a0 as with ⟨hhead, htail⟩
        cases hx with
        | head => exact hhead
        | tail _ hm => exact htail x hm
      have hb_max : ∀ y ∈ g.supp, lexLe (coneCoords v1 v2 v3 y) (coneCoords v1 v2 v3 b) := by
        intro y hy
        rw [hg_eq] at hy
        rcases maxConeAux_ge v1 v2 v3 b0 bs with ⟨hhead, htail⟩
        cases hy with
        | head => exact hhead
        | tail _ hm => exact htail y hm
      have hmul_ab : mulCoeff f g (vecAdd a b) = D.mul (f.coeff a) (g.coeff b) := by
        unfold mulCoeff
        have hsingle := sumList_single D (fun x => D.mul (f.coeff x) (g.coeff (vecSub (vecAdd a b) x)))
          f.supp a f.supp_nodup ha_mem (fun x hx hne => by
            have hx_lt : lexLt (coneCoords v1 v2 v3 x) (coneCoords v1 v2 v3 a) := by
              rcases ha_max x hx with hlt | heq
              · exact hlt
              · exact absurd (coneCoords_inj hdet heq) hne
            have hy_notin : vecSub (vecAdd a b) x ∉ g.supp := by
              intro hy_mem
              have hy_le := hb_max _ hy_mem
              have hlt := lexLt_add_of_lt_le hx_lt hy_le
              have heq_coords : vecAdd (coneCoords v1 v2 v3 x) (coneCoords v1 v2 v3 (vecSub (vecAdd a b) x)) =
                  vecAdd (coneCoords v1 v2 v3 a) (coneCoords v1 v2 v3 b) := by
                unfold coneCoords vecAdd
                dsimp only
                rw [← dot3_vecAdd, ← dot3_vecAdd, ← dot3_vecAdd,
                    ← dot3_vecAdd, ← dot3_vecAdd, ← dot3_vecAdd,
                    vecAdd_vecSub_cancel]
                rfl
              rw [heq_coords] at hlt
              exact lexLt_irrefl _ hlt
            rw [g.supp_zero _ hy_notin, mul_zero_D])
        rw [hsingle, vecSub_vecAdd_cancel]
      have hmul_ne : D.mul (f.coeff a) (g.coeff b) ≠ D.zero := by
        intro hz
        rcases D.mul_eq_zero _ _ hz with hfa | hgb
        · exact f.supp_nonzero a ha_mem hfa
        · exact g.supp_nonzero b hb_mem hgb
      have hab_zero : vecAdd a b = (0, 0, 0) := by
        have hp := hprod (vecAdd a b)
        rw [hmul_ab] at hp
        if h : vecAdd a b = (0, 0, 0) then
          exact h
        else
          rw [if_neg h] at hp
          exact absurd hp hmul_ne
      have ha_cone := f.supp_cone a ha_mem
      have hb_cone := g.supp_cone b hb_mem
      have ha_zero : a = (0, 0, 0) := by
        rcases ha_cone with ⟨ha1, ha2, ha3⟩
        rcases hb_cone with ⟨hb1, hb2, hb3⟩
        have hd1 : dot3 a v1 + dot3 b v1 = 0 := by
          rw [← dot3_vecAdd, hab_zero]; unfold dot3; simp
        have hd2 : dot3 a v2 + dot3 b v2 = 0 := by
          rw [← dot3_vecAdd, hab_zero]; unfold dot3; simp
        have hd3 : dot3 a v3 + dot3 b v3 = 0 := by
          rw [← dot3_vecAdd, hab_zero]; unfold dot3; simp
        exact eq_zero_of_dots_zero hdet (by omega) (by omega) (by omega)
      have hb_zero : b = (0, 0, 0) := by
        rcases ha_cone with ⟨ha1, ha2, ha3⟩
        rcases hb_cone with ⟨hb1, hb2, hb3⟩
        have hd1 : dot3 a v1 + dot3 b v1 = 0 := by
          rw [← dot3_vecAdd, hab_zero]; unfold dot3; simp
        have hd2 : dot3 a v2 + dot3 b v2 = 0 := by
          rw [← dot3_vecAdd, hab_zero]; unfold dot3; simp
        have hd3 : dot3 a v3 + dot3 b v3 = 0 := by
          rw [← dot3_vecAdd, hab_zero]; unfold dot3; simp
        exact eq_zero_of_dots_zero hdet (by omega) (by omega) (by omega)
      refine ⟨fun m hm => ?_, ?_⟩
      · apply f.supp_zero m
        intro hm_mem
        have hm_le := ha_max m hm_mem
        rw [ha_zero] at hm_le
        have hm_cone := f.supp_cone m hm_mem
        rcases hm_cone with ⟨h1, h2, h3⟩
        have hzero_coords : coneCoords v1 v2 v3 (0, 0, 0) = (0, 0, 0) := by
          unfold coneCoords dot3; simp
        rw [hzero_coords] at hm_le
        have hdots : dot3 m v1 = 0 ∧ dot3 m v2 = 0 ∧ dot3 m v3 = 0 := by
          unfold lexLe lexLt coneCoords at hm_le
          dsimp only at hm_le
          rcases hm_le with hlt | heq
          · omega
          · have e1 : dot3 m v1 = 0 := congrArg Prod.fst heq
            have e2 : dot3 m v2 = 0 := congrArg (fun p => p.2.1) heq
            have e3 : dot3 m v3 = 0 := congrArg (fun p => p.2.2) heq
            exact ⟨e1, e2, e3⟩
        exact hm (eq_zero_of_dots_zero hdet hdots.1 hdots.2.1 hdots.2.2)
      · rw [ha_zero, hb_zero] at hmul_ab
        have hadd0 : vecAdd (0, 0, 0) (0, 0, 0) = (0, 0, 0) := rfl
        rw [hadd0, h0] at hmul_ab
        exact hmul_ab.symm

/-! ### Part 2 & 3: Spectral sequence naturality and 3-fold strip degeneration -/

private theorem ab_add_zero (G : AbGroup) (x : G.Carrier) : G.add x G.zero = x := by
  rw [G.add_comm, G.zero_add]

private theorem ab_neg_add (G : AbGroup) (x : G.Carrier) : G.add (G.neg x) x = G.zero := by
  rw [G.add_comm, G.add_neg]

private theorem ab_eq_of_sub_zero (G : AbGroup) {x y : G.Carrier}
    (h : G.add x (G.neg y) = G.zero) : x = y := by
  have h1 := congrArg (fun t => G.add t y) h
  rw [G.zero_add, G.add_assoc, ab_neg_add, ab_add_zero] at h1
  exact h1

private theorem abHom_map_neg {G H : AbGroup} (φ : AbHom G H) (x : G.Carrier) :
    φ.toFun (G.neg x) = H.neg (φ.toFun x) := by
  have h1 : H.add (φ.toFun x) (φ.toFun (G.neg x)) = H.zero := by
    rw [← φ.map_add, G.add_neg, φ.map_zero]
  have h2 := congrArg (fun t => H.add (H.neg (φ.toFun x)) t) h1
  rw [ab_add_zero, ← H.add_assoc, ab_neg_add, H.zero_add] at h2
  exact h2

private theorem abIso_refl (G : AbGroup) : AbIso G G :=
  ⟨{ toFun := fun x => x, map_zero := rfl, map_add := fun _ _ => rfl },
    fun _ _ h => h, fun y => ⟨y, rfl⟩⟩

private theorem abIso_trans {G H K : AbGroup} (h1 : AbIso G H) (h2 : AbIso H K) :
    AbIso G K := by
  rcases h1 with ⟨φ, hφ_inj, hφ_surj⟩
  rcases h2 with ⟨ψ, hψ_inj, hψ_surj⟩
  refine ⟨{ toFun := fun x => ψ.toFun (φ.toFun x)
            map_zero := by rw [φ.map_zero, ψ.map_zero]
            map_add := fun a b => by rw [φ.map_add, ψ.map_add] },
    fun x y h => hφ_inj x y (hψ_inj _ _ h),
    fun z => ?_⟩
  rcases hψ_surj z with ⟨y, rfl⟩
  rcases hφ_surj y with ⟨x, rfl⟩
  exact ⟨x, rfl⟩

private theorem cast_zero_abGroup {G1 G2 : AbGroup} (h : G1 = G2) :
    cast (congrArg AbGroup.Carrier h) G1.zero = G2.zero := by
  cases h; rfl

private theorem page_iso_of_zero_d (S : CoHomSS) (r : Nat) (p q : Int)
    (hOut : ∀ x : (S.E r p q).Carrier, (S.d r p q).toFun x = (S.E r (p + r) (q - r + 1)).zero)
    (hIn : ∀ y : (S.E r (p - r) (q + r - 1)).Carrier,
      (S.d r (p - r) (q + r - 1)).toFun y =
        (S.E r ((p - r) + r) ((q + r - 1) - r + 1)).zero) :
    AbIso (S.E r p q) (S.E (r + 1) p q) := by
  let φ : AbHom (S.E r p q) (S.E (r + 1) p q) :=
    { toFun := fun x => S.proj r p q ⟨x, hOut x⟩
      map_zero := S.proj_zero r p q
      map_add := fun a b => S.proj_add r p q a b (hOut a) (hOut b) }
  refine ⟨φ, fun x y hxy => ?_, fun z => ?_⟩
  · have hsub : φ.toFun ((S.E r p q).add x ((S.E r p q).neg y)) = (S.E (r + 1) p q).zero := by
      rw [φ.map_add, abHom_map_neg, hxy, (S.E (r + 1) p q).add_neg]
    rcases S.proj_ker r p q ((S.E r p q).add x ((S.E r p q).neg y)) (hOut _) hsub with ⟨w, hw⟩
    rw [hIn w, cast_zero_abGroup (congr (congrArg (S.E r) (Int.sub_add_cancel p r)) (by omega))] at hw
    exact ab_eq_of_sub_zero (S.E r p q) hw.symm
  · rcases S.proj_surj r p q z with ⟨x, hx, rfl⟩
    exact ⟨x, rfl⟩

private theorem d2_vanish_of_surj_base (Sbase SX : CoHomSS) (Φ : CoHomSSHom Sbase SX)
    (hSurj : ∀ x : (SX.E 2 0 (-1)).Carrier, ∃ y : (Sbase.E 2 0 (-1)).Carrier,
      (Φ.map 2 0 (-1)).toFun y = x)
    (hBase : ∀ z : (Sbase.E 2 2 (-2)).Carrier, z = (Sbase.E 2 2 (-2)).zero) :
    ∀ x : (SX.E 2 0 (-1)).Carrier, (SX.d 2 0 (-1)).toFun x = (SX.E 2 2 (-2)).zero := by
  intro x
  rcases hSurj x with ⟨y, rfl⟩
  have hcomm := Φ.comm_d 2 0 (-1) y
  have hb : (Sbase.d 2 0 (-1)).toFun y = (Sbase.E 2 2 (-2)).zero := hBase _
  rw [hcomm, hb]; exact (Φ.map 2 2 (-2)).map_zero

private theorem strip_deg_2 (S : CoHomSS)
    (hStrip : ∀ (r : Nat) (p q : Int), (p < 0 ∨ p > 3) → ∀ x : (S.E r p q).Carrier, x = (S.E r p q).zero)
    (hd2 : ∀ x : (S.E 2 0 (-1)).Carrier, (S.d 2 0 (-1)).toFun x = (S.E 2 2 (-2)).zero) :
    ∀ k : Nat, AbIso (S.E 2 2 (-2)) (S.E (2 + k) 2 (-2))
  | 0 => abIso_refl (S.E 2 2 (-2))
  | k + 1 => by
    apply abIso_trans (strip_deg_2 S hStrip hd2 k)
    apply page_iso_of_zero_d S (2 + k) 2 (-2)
    · intro x
      exact hStrip (2 + k) (2 + ↑(2 + k)) (-2 - ↑(2 + k) + 1) (Or.inr (by omega)) _
    · intro y
      cases k with
      | zero => exact hd2 y
      | succ k' =>
        have hy : y = (S.E (2 + (k' + 1)) (2 - ↑(2 + (k' + 1))) (-2 + ↑(2 + (k' + 1)) - 1)).zero :=
          hStrip (2 + (k' + 1)) (2 - ↑(2 + (k' + 1))) (-2 + ↑(2 + (k' + 1)) - 1) (Or.inl (by omega)) y
        rw [hy]
        exact (S.d (2 + (k' + 1)) (2 - ↑(2 + (k' + 1))) (-2 + ↑(2 + (k' + 1)) - 1)).map_zero

private theorem strip_deg_3 (S : CoHomSS)
    (h3 : ∀ x : (S.E 2 3 (-3)).Carrier, x = (S.E 2 3 (-3)).zero) :
    ∀ k : Nat, ∀ x : (S.E (2 + k) 3 (-3)).Carrier, x = (S.E (2 + k) 3 (-3)).zero
  | 0, x => h3 x
  | k + 1, z => by
    rcases S.proj_surj (2 + k) 3 (-3) z with ⟨x, hx, rfl⟩
    have hx0 : x = (S.E (2 + k) 3 (-3)).zero := strip_deg_3 S h3 k x
    subst hx0
    exact S.proj_zero (2 + k) 3 (-3)

end OMA.P_mo_468373

theorem OMA.solution : type_of% @OMA.S_mo_468373.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro v1 v2 v3 hdet
    exact ⟨fun m h1 h2 => OMA.P_mo_468373.dualCone_sharp hdet h1 h2,
      fun D f g hprod => OMA.P_mo_468373.monoidAlg_units hdet D f g hprod⟩
  · intro Sbase SX Φ hSurj hBase
    exact OMA.P_mo_468373.d2_vanish_of_surj_base Sbase SX Φ hSurj hBase
  · intro S hStrip
    refine ⟨fun hd2 r hr => ?_, fun h3 r hr x => ?_⟩
    · have h := OMA.P_mo_468373.strip_deg_2 S hStrip hd2 (r - 2)
      have heq : 2 + (r - 2) = r := by omega
      rw [heq] at h
      exact h
    · have h := OMA.P_mo_468373.strip_deg_3 S h3 (r - 2)
      have heq : 2 + (r - 2) = r := by omega
      rw [heq] at h
      exact h x
