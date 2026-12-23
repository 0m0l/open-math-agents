import OMAStatements.S_mo_353169
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

namespace OMA_mo_353169

open OMA.S_mo_353169

-- Part 1: Bruhat-Tits tree T_{q+1}
private lemma flipAt_invol (R : Nat) (v : List Nat) : flipAt R (flipAt R v) = v := by
  induction R generalizing v with
  | zero =>
    cases v with
    | nil => rfl
    | cons a rest =>
      match a with
      | 0 => rfl
      | 1 => rfl
      | _ + 2 => rfl
  | succ k ih =>
    cases v with
    | nil => rfl
    | cons a rest =>
      match a with
      | 0 => simp only [flipAt, ih]
      | _ + 1 => rfl

private lemma flipAt_length (R : Nat) (v : List Nat) : (flipAt R v).length = v.length := by
  induction R generalizing v with
  | zero =>
    cases v with
    | nil => rfl
    | cons a rest =>
      match a with
      | 0 => rfl
      | 1 => rfl
      | _ + 2 => rfl
  | succ k ih =>
    cases v with
    | nil => rfl
    | cons a rest =>
      match a with
      | 0 => simp only [flipAt, List.length_cons, ih]
      | _ + 1 => rfl

private lemma flipAt_mem_lt (q : Nat) (hq : 2 ≤ q) (R : Nat) (v : List Nat)
    (hv : ∀ x ∈ v, x < q) : ∀ x ∈ flipAt R v, x < q := by
  induction R generalizing v with
  | zero =>
    cases v with
    | nil => exact hv
    | cons a rest =>
      match a with
      | 0 =>
        intro x hx
        simp only [flipAt, List.mem_cons] at hx
        rcases hx with rfl | hx
        · omega
        · exact hv x (List.mem_cons_of_mem _ hx)
      | 1 =>
        intro x hx
        simp only [flipAt, List.mem_cons] at hx
        rcases hx with rfl | hx
        · omega
        · exact hv x (List.mem_cons_of_mem _ hx)
      | _ + 2 => exact hv
  | succ k ih =>
    cases v with
    | nil => exact hv
    | cons a rest =>
      match a with
      | 0 =>
        intro x hx
        simp only [flipAt, List.mem_cons] at hx
        rcases hx with rfl | hx
        · omega
        · exact ih rest (fun y hy => hv y (List.mem_cons_of_mem _ hy)) x hx
      | _ + 1 => exact hv

private lemma flipAt_isTreeVertex (q R : Nat) (hq : 2 ≤ q) (hR : 1 ≤ R) (v : List Nat)
    (hv : IsTreeVertex q v) : IsTreeVertex q (flipAt R v) := by
  rcases R with _ | k
  · omega
  · cases v with
    | nil => trivial
    | cons a rest =>
      match a with
      | 0 =>
        simp only [flipAt, IsTreeVertex] at hv ⊢
        exact ⟨hv.1, flipAt_mem_lt q hq k rest hv.2⟩
      | _ + 1 => exact hv

private lemma flipAt_append_singleton (R : Nat) (u : List Nat) (c : Nat) :
    ∃ c' : Nat, flipAt R (u ++ [c]) = flipAt R u ++ [c'] := by
  induction R generalizing u with
  | zero =>
    cases u with
    | nil =>
      match c with
      | 0 => exact ⟨1, rfl⟩
      | 1 => exact ⟨0, rfl⟩
      | n + 2 => exact ⟨n + 2, rfl⟩
    | cons a rest =>
      match a with
      | 0 => exact ⟨c, rfl⟩
      | 1 => exact ⟨c, rfl⟩
      | n + 2 => exact ⟨c, rfl⟩
  | succ k ih =>
    cases u with
    | nil => cases c with | zero => exact ⟨0, by cases k <;> rfl⟩ | succ n => exact ⟨n + 1, rfl⟩
    | cons a rest =>
      match a with
      | 0 =>
        obtain ⟨c', hc'⟩ := ih rest
        exact ⟨c', by simp only [List.cons_append, flipAt, hc']⟩
      | n + 1 => exact ⟨c, rfl⟩

private lemma flipAt_isChild (q R : Nat) (hq : 2 ≤ q) (hR : 1 ≤ R) (u v : List Nat)
    (h : IsChild q u v) : IsChild q (flipAt R u) (flipAt R v) := by
  obtain ⟨hu, hv, c, rfl⟩ := h
  obtain ⟨c', hc'⟩ := flipAt_append_singleton R u c
  exact ⟨flipAt_isTreeVertex q R hq hR u hu, flipAt_isTreeVertex q R hq hR (u ++ [c]) hv, c', hc'⟩

private lemma flipAt_eq_of_length_le (R : Nat) (v : List Nat) (h : v.length ≤ R) :
    flipAt R v = v := by
  induction R generalizing v with
  | zero =>
    cases v with
    | nil => rfl
    | cons _ _ => simp at h
  | succ k ih =>
    cases v with
    | nil => rfl
    | cons a rest =>
      match a with
      | 0 =>
        simp only [flipAt]
        congr 1
        exact ih rest (by simp at h; omega)
      | _ + 1 => rfl

private lemma flipAt_replicate_zero (R : Nat) :
    flipAt R (List.replicate R 0 ++ [0]) = List.replicate R 0 ++ [1] := by
  induction R with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, flipAt, ih]

private lemma allZeroBefore_eq_false_of_zero_ne (R : Nat) (hR : 1 ≤ R) (ξ : Nat → Nat)
    (h0 : ξ 0 ≠ 0) : allZeroBefore R ξ = false := by
  induction R with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [allZeroBefore, h0]
    | succ m =>
      change (decide (ξ (m + 1) = 0) && allZeroBefore (m + 1) ξ) = false
      rw [ih (by omega), Bool.and_false]

private lemma allZeroBefore_const_zero (R : Nat) : allZeroBefore R (fun _ => 0) = true := by
  induction R with
  | zero => rfl
  | succ k ih => simp [allZeroBefore, ih]

private lemma part1 (q R : Nat) (hq : 2 ≤ q) (hR : 1 ≤ R) :
    (∀ v, flipAt R (flipAt R v) = v) ∧
    (∀ v, vertexType (flipAt R v) = vertexType v) ∧
    (∀ v, IsTreeVertex q v → IsTreeVertex q (flipAt R v)) ∧
    (∀ u v, IsAdj q u v ↔ IsAdj q (flipAt R u) (flipAt R v)) ∧
    (∀ v, v.length ≤ R → flipAt R v = v) ∧
    (IsTreeVertex q (List.replicate R 0 ++ [0]) ∧
     flipAt R (List.replicate R 0 ++ [0]) ≠ List.replicate R 0 ++ [0]) ∧
    (∃ ξ₁ ξ₂ ξ₃ ξ₄ : Nat → Nat,
      IsEnd q ξ₁ ∧ IsEnd q ξ₂ ∧ IsEnd q ξ₃ ∧ IsEnd q ξ₄ ∧
      ξ₁ ≠ ξ₂ ∧ ξ₁ ≠ ξ₃ ∧ ξ₂ ≠ ξ₃ ∧
      flipEnd R ξ₁ = ξ₁ ∧ flipEnd R ξ₂ = ξ₂ ∧ flipEnd R ξ₃ = ξ₃ ∧
      flipEnd R ξ₄ ≠ ξ₄) := by
  refine ⟨flipAt_invol R, fun v => by simp [vertexType, flipAt_length],
    flipAt_isTreeVertex q R hq hR, ?_, flipAt_eq_of_length_le R, ?_, ?_⟩
  · intro u v
    constructor
    · rintro (h | h)
      · exact Or.inl (flipAt_isChild q R hq hR u v h)
      · exact Or.inr (flipAt_isChild q R hq hR v u h)
    · rintro (h | h)
      · have h' := flipAt_isChild q R hq hR _ _ h
        rw [flipAt_invol, flipAt_invol] at h'
        exact Or.inl h'
      · have h' := flipAt_isChild q R hq hR _ _ h
        rw [flipAt_invol, flipAt_invol] at h'
        exact Or.inr h'
  · constructor
    · rcases R with _ | k
      · omega
      · simp only [List.replicate_succ, List.cons_append, IsTreeVertex]
        refine ⟨by omega, fun x hx => ?_⟩
        simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hx
        rcases hx with ⟨_, rfl⟩ | rfl <;> omega
    · rw [flipAt_replicate_zero]
      intro h
      have := List.append_cancel_left h
      simp at this
  · let ξ₁ : Nat → Nat := fun _ => 1
    let ξ₂ : Nat → Nat := fun i => if i = 0 then 2 else 0
    let ξ₃ : Nat → Nat := fun i => if i = 0 then 1 else 0
    let ξ₄ : Nat → Nat := fun _ => 0
    refine ⟨ξ₁, ξ₂, ξ₃, ξ₄, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨by simp [ξ₁]; omega, fun _ _ => by simp [ξ₁]; omega⟩
    · exact ⟨by simp [ξ₂]; omega, fun i hi => by simp [ξ₂, show i ≠ 0 by omega]; omega⟩
    · exact ⟨by simp [ξ₃]; omega, fun i hi => by simp [ξ₃, show i ≠ 0 by omega]; omega⟩
    · exact ⟨by simp [ξ₄], fun _ _ => by simp [ξ₄]; omega⟩
    · intro h; have := congrFun h 0; simp [ξ₁, ξ₂] at this
    · intro h; have := congrFun h 1; simp [ξ₁, ξ₃] at this
    · intro h; have := congrFun h 0; simp [ξ₂, ξ₃] at this
    · funext i; simp [flipEnd, allZeroBefore_eq_false_of_zero_ne R hR ξ₁ (by simp [ξ₁])]
    · funext i; simp [flipEnd, allZeroBefore_eq_false_of_zero_ne R hR ξ₂ (by simp [ξ₂])]
    · funext i; simp [flipEnd, allZeroBefore_eq_false_of_zero_ne R hR ξ₃ (by simp [ξ₃])]
    · intro h
      have := congrFun h R
      simp [flipEnd, allZeroBefore_const_zero, ξ₄] at this

-- Part 2: Projective rigidity of PGL₂(ℚ)
private lemma part2 (M : IntMat2) (hdet : intMat2Det M ≠ 0) (P₁ P₂ P₃ : P1Pt)
    (h12 : ¬ P1Eq P₁ P₂) (h13 : ¬ P1Eq P₁ P₃) (h23 : ¬ P1Eq P₂ P₃)
    (hf1 : P1Eq (pgl2Act M P₁) P₁) (hf2 : P1Eq (pgl2Act M P₂) P₂)
    (hf3 : P1Eq (pgl2Act M P₃) P₃) :
    (M.2.1 = 0 ∧ M.2.2.1 = 0 ∧ M.1 = M.2.2.2 ∧ M.1 ≠ 0) ∧
    ∀ P : P1Pt, P1Eq (pgl2Act M P) P := by
  rcases M with ⟨a, b, c, d⟩
  rcases P₁ with ⟨x1, y1⟩
  rcases P₂ with ⟨x2, y2⟩
  rcases P₃ with ⟨x3, y3⟩
  simp only [P1Eq, pgl2Act, intMat2Det] at hdet h12 h13 h23 hf1 hf2 hf3 ⊢
  have hd12 : x1 * y2 - x2 * y1 ≠ 0 := sub_ne_zero.mpr h12
  have hd13 : x1 * y3 - x3 * y1 ≠ 0 := sub_ne_zero.mpr h13
  have hd23 : x2 * y3 - x3 * y2 ≠ 0 := sub_ne_zero.mpr h23
  have hΔ : (x1 * y2 - x2 * y1) * (x2 * y3 - x3 * y2) * (x1 * y3 - x3 * y1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hd12 hd23) hd13
  have hcΔ : c * ((x1 * y2 - x2 * y1) * (x2 * y3 - x3 * y2) * (x1 * y3 - x3 * y1)) = 0 := by
    linear_combination
      -(y2 * y3 * (x2 * y3 - x3 * y2)) * hf1 +
      (y1 * y3 * (x1 * y3 - x3 * y1)) * hf2 -
      (y1 * y2 * (x1 * y2 - x2 * y1)) * hf3
  have hbΔ : b * ((x1 * y2 - x2 * y1) * (x2 * y3 - x3 * y2) * (x1 * y3 - x3 * y1)) = 0 := by
    linear_combination
      (x2 * x3 * (x2 * y3 - x3 * y2)) * hf1 -
      (x1 * x3 * (x1 * y3 - x3 * y1)) * hf2 +
      (x1 * x2 * (x1 * y2 - x2 * y1)) * hf3
  have hdaΔ : (d - a) * ((x1 * y2 - x2 * y1) * (x2 * y3 - x3 * y2) * (x1 * y3 - x3 * y1)) = 0 := by
    linear_combination
      ((x2 * y3 + x3 * y2) * (x2 * y3 - x3 * y2)) * hf1 -
      ((x1 * y3 + x3 * y1) * (x1 * y3 - x3 * y1)) * hf2 +
      ((x1 * y2 + x2 * y1) * (x1 * y2 - x2 * y1)) * hf3
  have hc0 : c = 0 := (mul_eq_zero.mp hcΔ).resolve_right hΔ
  have hb0 : b = 0 := (mul_eq_zero.mp hbΔ).resolve_right hΔ
  have hda : a = d := (sub_eq_zero.mp ((mul_eq_zero.mp hdaΔ).resolve_right hΔ)).symm
  have ha0 : a ≠ 0 := by
    intro ha; rw [ha, hb0, hc0] at hdet; simp at hdet
  refine ⟨⟨hb0, hc0, hda, ha0⟩, fun ⟨x, y⟩ => ?_⟩
  rw [hb0, hc0, hda]; ring

-- Part 3: Sphere enumeration & quantitative gap
private lemma part3a (q R : Nat) (v : List Nat) :
    v ∈ sphereVerts q R ↔ IsTreeVertex q v ∧ v.length = R := by
  induction R generalizing v with
  | zero =>
    simp only [sphereVerts, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨trivial, rfl⟩
    · rintro ⟨_, hl⟩; exact List.eq_nil_of_length_eq_zero hl
  | succ R ih =>
    cases R with
    | zero =>
      simp only [sphereVerts, List.mem_map, List.mem_range]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨⟨ha, fun _ h => by simp at h⟩, rfl⟩
      · rintro ⟨hv, hl⟩
        cases v with
        | nil => simp at hl
        | cons a rest =>
          have hnil : rest = [] := by simp at hl; exact hl
          subst hnil
          exact ⟨a, hv.1, rfl⟩
    | succ k =>
      simp only [sphereVerts, List.mem_flatMap, List.mem_map, List.mem_range]
      constructor
      · rintro ⟨u, hu, c, hc, rfl⟩
        obtain ⟨huV, huL⟩ := (ih u).mp hu
        refine ⟨?_, by simp [huL]⟩
        cases u with
        | nil => simp at huL
        | cons a rest =>
          simp only [List.cons_append, IsTreeVertex] at huV ⊢
          refine ⟨huV.1, fun x hx => ?_⟩
          simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact huV.2 x hx
          · exact hc
      · rintro ⟨hv, hl⟩
        have hne : v ≠ [] := by intro h; subst h; simp at hl
        have hex : ∀ l : List Nat, l ≠ [] → ∃ u c, l = u ++ [c] := by
          intro l
          induction l with
          | nil => intro h; exact absurd rfl h
          | cons x xs ihxs =>
            intro _
            cases xs with
            | nil => exact ⟨[], x, rfl⟩
            | cons y ys =>
              obtain ⟨u, c, huc⟩ := ihxs (by simp)
              exact ⟨x :: u, c, by simp [huc]⟩
        obtain ⟨u, c, rfl⟩ := hex v hne
        have huL : u.length = k + 1 := by simp at hl; omega
        cases u with
        | nil => simp at huL
        | cons a rest =>
          simp only [List.cons_append, IsTreeVertex] at hv
          have huV : IsTreeVertex q (a :: rest) :=
            ⟨hv.1, fun x hx => hv.2 x (List.mem_append_left _ hx)⟩
          have hc : c < q := hv.2 c (List.mem_append_right _ (List.mem_singleton.mpr rfl))
          exact ⟨a :: rest, (ih (a :: rest)).mpr ⟨huV, huL⟩, c, hc, rfl⟩

private lemma part3b (q R : Nat) (hR : 1 ≤ R) :
    (sphereVerts q R).length = (q + 1) * q ^ (R - 1) := by
  rcases R with _ | k
  · omega
  · induction k with
    | zero => simp [sphereVerts]
    | succ m ih =>
      simp only [sphereVerts, List.length_flatMap, List.length_map, List.length_range]
      have hsum : (List.map (fun _ => q) (sphereVerts q (m + 1))).sum =
          (sphereVerts q (m + 1)).length * q := by
        induction sphereVerts q (m + 1) with
        | nil => simp
        | cons _ tl ihtl => simp [ihtl, Nat.add_mul, Nat.add_comm]
      rw [hsum, ih (by omega)]
      simp only [Nat.add_sub_cancel, Nat.pow_succ, Nat.mul_assoc]

private lemma natFact_ge (p : Nat) (hp : 2 ≤ p) : p ≤ natFact p := by
  induction p with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => omega
    | succ m =>
      by_cases hm : m = 0
      · subst hm; decide
      · have := ih (by omega)
        show m + 2 ≤ (m + 2) * natFact (m + 1)
        exact Nat.le_mul_of_pos_right _ (by omega)

private lemma part3c (p R : Nat) (hp : 2 ≤ p) (hR : 2 ≤ R) :
    p ^ 3 < (natFact p) ^ (sphereVerts p R).length := by
  rw [part3b p R (by omega)]
  have hpow : p ≤ p ^ (R - 1) := by
    have : 1 ≤ R - 1 := by omega
    calc p = p ^ 1 := (Nat.pow_one p).symm
      _ ≤ p ^ (R - 1) := Nat.pow_le_pow_right (by omega) this
  have hlen : 6 ≤ (p + 1) * p ^ (R - 1) := by nlinarith
  have hfact : p ≤ natFact p := natFact_ge p hp
  have h1 : p ^ 3 < p ^ 6 := Nat.pow_lt_pow_right (by omega) (by omega)
  have h2 : p ^ 6 ≤ p ^ ((p + 1) * p ^ (R - 1)) := Nat.pow_le_pow_right (by omega) hlen
  have h3 : p ^ ((p + 1) * p ^ (R - 1)) ≤ (natFact p) ^ ((p + 1) * p ^ (R - 1)) :=
    Nat.pow_le_pow_left hfact _
  omega

private lemma part3d (p : Nat) (hp : 5 ≤ p) : p * (p * p - 1) < natFact (p + 1) := by
  induction p with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 4
    · subst hk; decide
    · have hk5 : 5 ≤ k := by omega
      have ihk := ih hk5
      have hfact : natFact (k + 1 + 1) = (k + 2) * natFact (k + 1) := rfl
      rw [hfact]
      have hbound : (k + 1) * ((k + 1) * (k + 1) - 1) ≤ (k + 2) * (k * (k * k - 1)) := by
        zify [show 1 ≤ k * k by nlinarith, show 1 ≤ (k + 1) * (k + 1) by nlinarith]
        nlinarith
      nlinarith

-- Part 4a: Rigidity of ℚ
private lemma part4a (σ : Rat → Rat) (h0 : σ 0 = 0) (h1 : σ 1 = 1)
    (hadd : ∀ x y : Rat, σ (x + y) = σ x + σ y)
    (hmul : ∀ x y : Rat, σ (x * y) = σ x * σ y) (x : Rat) : σ x = x := by
  have hnat : ∀ n : Nat, σ (n : Rat) = (n : Rat) := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ k ih =>
      rw [Nat.cast_succ, hadd, ih, h1]
  have hneg : ∀ y : Rat, σ (-y) = -σ y := by
    intro y
    have h := hadd y (-y)
    rw [add_neg_cancel, h0] at h
    exact eq_neg_of_add_eq_zero_right h.symm
  have hint : ∀ z : Int, σ (z : Rat) = (z : Rat) := by
    intro z
    cases z with
    | ofNat n => simpa using hnat n
    | negSucc n =>
      rw [Int.cast_negSucc, hneg, hnat]
  have hinv : ∀ y : Rat, y ≠ 0 → σ y⁻¹ = (σ y)⁻¹ := by
    intro y hy
    have h := hmul y y⁻¹
    rw [mul_inv_cancel₀ hy, h1] at h
    have hsy : σ y ≠ 0 := by
      intro hs0; rw [hs0, zero_mul] at h; exact one_ne_zero h
    exact (eq_inv_of_mul_eq_one_right h.symm)
  have hx : x = (x.num : Rat) * ((x.den : Rat))⁻¹ := by
    rw [← div_eq_mul_inv, Rat.num_div_den]
  have hden : (x.den : Rat) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  rw [hx, hmul, hint, hinv _ hden, hnat]

-- Part 4b: Positive-characteristic non-rigidity
private lemma foldl_add_mod (p : Nat) (l : List Nat) (f g : Nat → Int) (init : Int)
    (hfg : ∀ i ∈ l, f i % (p : Int) = g i % (p : Int)) :
    (l.foldl (fun acc i => acc + f i) init) % (p : Int) =
    (l.foldl (fun acc i => acc + g i) init) % (p : Int) := by
  induction l generalizing init with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.foldl_cons]
    have ha : f a % (p : Int) = g a % (p : Int) := hfg a List.mem_cons_self
    have htl : ∀ i ∈ tl, f i % (p : Int) = g i % (p : Int) :=
      fun i hi => hfg i (List.mem_cons_of_mem _ hi)
    have hstep : ∀ (s : List Nat) (x y : Int), x % (p : Int) = y % (p : Int) →
        (s.foldl (fun acc i => acc + g i) x) % (p : Int) =
        (s.foldl (fun acc i => acc + g i) y) % (p : Int) := by
      intro s
      induction s with
      | nil => intro x y h; exact h
      | cons b s' ihs =>
        intro x y h
        simp only [List.foldl_cons]
        apply ihs
        rw [Int.add_emod, h, ← Int.add_emod]
    rw [ih (init + f a) htl]
    apply hstep tl
    rw [Int.add_emod, ha, ← Int.add_emod]

private lemma foldl_add_shift (l : List Nat) (f : Nat → Int) (init : Int) :
    l.foldl (fun acc i => acc + f i) init = init + l.foldl (fun acc i => acc + f i) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, zero_add]
    rw [ih (init + f a), ih (f a), Int.add_assoc]

private lemma part4b (p k : Nat) (hp : 2 ≤ p) (hk : 2 ≤ k) :
    (∀ f g : Nat → Int,
      SeriesEqMod p (k + 1)
        (seriesSubst p k 1 (seriesAdd p f g))
        (seriesAdd p (seriesSubst p k 1 f) (seriesSubst p k 1 g))) ∧
    (∀ f g : Nat → Int,
      SeriesEqMod p (k + 1)
        (seriesSubst p k 1 (seriesMul p f g))
        (seriesMul p (seriesSubst p k 1 f) (seriesSubst p k 1 g))) ∧
    (∀ f : Nat → Int,
      SeriesEqMod p (k + 1) (seriesSubst p k (-1) (seriesSubst p k 1 f)) f ∧
      SeriesEqMod p (k + 1) (seriesSubst p k 1 (seriesSubst p k (-1) f)) f) ∧
    (∀ f : Nat → Int, SeriesEqMod p k (seriesSubst p k 1 f) f) ∧
    ¬ SeriesEqMod p (k + 1) (seriesSubst p k 1 seriesT) seriesT := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro f g n hn
    simp only [seriesSubst, seriesAdd]
    split_ifs
    · have h1 : ((f k + g k) % (p : Int) + 1 * ((f 1 + g 1) % (p : Int))) % (p : Int) =
          ((f k + g k) + 1 * (f 1 + g 1)) % (p : Int) := by
        rw [Int.add_emod, Int.emod_emod, Int.mul_emod, Int.emod_emod, ← Int.mul_emod, ← Int.add_emod]
      have h2 : ((f k + 1 * f 1) % (p : Int) + (g k + 1 * g 1) % (p : Int)) % (p : Int) =
          ((f k + 1 * f 1) + (g k + 1 * g 1)) % (p : Int) := by
        rw [Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]
      rw [h1, h2]
      congr 1; ring
    · rw [Int.emod_emod, Int.add_emod]
  · intro f g n hn
    by_cases hnk : n = k
    · subst n
      simp only [seriesSubst, seriesMul, ↓reduceIte, Int.emod_emod]
      -- LHS: (sum_{i=0}^k f i * g (k - i) + (f 0 * g 1 + f 1 * g 0)) % p
      have hr1 : List.range 2 = [0, 1] := rfl
      have hsum1 : (List.range 2).foldl (fun acc i => acc + f i * g (1 - i)) 0 =
          f 0 * g 1 + f 1 * g 0 := by simp [hr1]
      rw [Int.add_emod, Int.emod_emod, Int.one_mul, Int.emod_emod, hsum1, ← Int.add_emod]
      -- RHS: sum_{i=0}^k (subst f i) * (subst g (k - i)) % p
      have hterm : ∀ i ∈ List.range (k + 1),
          ((if i = k then f k + 1 * f 1 else f i) % (p : Int) *
            ((if k - i = k then g k + 1 * g 1 else g (k - i)) % (p : Int))) % (p : Int) =
          ((if i = k then f k + f 1 else f i) * (if k - i = k then g k + g 1 else g (k - i))) % (p : Int) := by
        intro i _
        simp only [Int.one_mul]
        rw [Int.mul_emod, Int.emod_emod, Int.emod_emod, ← Int.mul_emod]
      rw [foldl_add_mod p (List.range (k + 1)) _ _ 0 hterm]
      -- Split List.range (k + 1) into 0, middle (1..k-1), and k
      have hrange : List.range (k + 1) = 0 :: (List.range (k - 1)).map (· + 1) ++ [k] := by
        have h1 : List.range (k + 1) = List.range k ++ [k] := List.range_succ
        have h2 : List.range k = 0 :: (List.range (k - 1)).map (· + 1) := by
          rcases k with _ | m
          · omega
          · rw [List.range_succ_eq_map]; rfl
        rw [h1, h2]
      rw [hrange]
      simp only [List.foldl_cons, List.foldl_append, List.foldl_nil, zero_add]
      have hmid_eq : ∀ j ∈ (List.range (k - 1)).map (· + 1),
          ((if j = k then f k + f 1 else f j) * (if k - j = k then g k + g 1 else g (k - j))) =
          f j * g (k - j) := by
        intro j hj
        simp only [List.mem_map, List.mem_range] at hj
        obtain ⟨m, hm, rfl⟩ := hj
        have hne1 : m + 1 ≠ k := by omega
        have hne2 : k - (m + 1) ≠ k := by omega
        simp [hne1, hne2]
      have hfold_mid : ((List.range (k - 1)).map (· + 1)).foldl
            (fun acc i => acc + (if i = k then f k + f 1 else f i) *
              (if k - i = k then g k + g 1 else g (k - i)))
            ((if 0 = k then f k + f 1 else f 0) * (if k - 0 = k then g k + g 1 else g (k - 0))) =
          (if 0 = k then f k + f 1 else f 0) * (if k - 0 = k then g k + g 1 else g (k - 0)) +
          ((List.range (k - 1)).map (· + 1)).foldl (fun acc i => acc + f i * g (k - i)) 0 := by
        rw [foldl_add_shift]
        congr 1
        have hgen : ∀ (l : List Nat) (init : Int),
            (∀ j ∈ l, (if j = k then f k + f 1 else f j) *
              (if k - j = k then g k + g 1 else g (k - j)) = f j * g (k - j)) →
            l.foldl (fun acc i => acc + (if i = k then f k + f 1 else f i) *
              (if k - i = k then g k + g 1 else g (k - i))) init =
            l.foldl (fun acc i => acc + f i * g (k - i)) init := by
          intro l
          induction l with
          | nil => intro _ _; rfl
          | cons a tl ihtl =>
            intro init hl
            simp only [List.foldl_cons, hl a List.mem_cons_self]
            exact ihtl _ (fun j hj => hl j (List.mem_cons_of_mem _ hj))
        exact hgen _ 0 hmid_eq
      rw [hfold_mid, foldl_add_shift ((List.range (k - 1)).map (· + 1)) (fun i => f i * g (k - i))]
      have h0k : (0 : Nat) ≠ k := by omega
      simp only [h0k, Nat.sub_zero, Nat.sub_self, ↓reduceIte]
      congr 1; ring
    · have hlt : n < k := by omega
      simp only [seriesSubst, seriesMul, hnk, ↓reduceIte, Int.emod_emod]
      apply foldl_add_mod
      intro i hi
      rw [List.mem_range] at hi
      have h1 : i ≠ k := by omega
      have h2 : n - i ≠ k := by omega
      simp only [h1, h2, ↓reduceIte]
      rw [Int.mul_emod]
  · intro f
    constructor <;> (
      intro n hn
      by_cases h : n = k
      · subst n
        have h1k : (1 : Nat) ≠ k := by omega
        simp only [seriesSubst, h1k, ↓reduceIte]
        have hmul_mod : ∀ c : Int, (c * (f 1 % (p : Int))) % (p : Int) = (c * f 1) % (p : Int) := by
          intro c; rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
        rw [Int.add_emod, hmul_mod]
        simp only [Int.emod_emod]
        rw [← Int.add_emod]
        congr 1; ring
      · simp only [seriesSubst, h, ↓reduceIte, Int.emod_emod])
  · intro f n hn
    have hne : n ≠ k := by omega
    simp [seriesSubst, hne]
  · intro h
    have hk_eq := h k (by omega)
    simp only [seriesSubst, seriesT, ↓reduceIte, show k ≠ 1 by omega, Int.emod_emod] at hk_eq
    have h1 : (0 + 1 * 1 : Int) % (p : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
    have h0 : (0 : Int) % (p : Int) = 0 := Int.zero_emod _
    omega

end OMA_mo_353169

theorem OMA.solution : type_of% @OMA.S_mo_353169.main := by
  exact ⟨OMA_mo_353169.part1, OMA_mo_353169.part2, OMA_mo_353169.part3a,
    OMA_mo_353169.part3b, OMA_mo_353169.part3c, OMA_mo_353169.part3d,
    OMA_mo_353169.part4a, OMA_mo_353169.part4b⟩
