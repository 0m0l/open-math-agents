import OMAStatements.S_mo_201842

namespace OMA.P_mo_201842

open OMA.S_mo_201842

private lemma hom_zero {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {f : A → B} (hf : IsAddHom f) : f 0 = 0 := by
  have h1 : f 0 + f 0 = f 0 := by
    rw [← hf 0 0, add_zero]
  calc
    f 0 = 0 + f 0 := (zero_add (f 0)).symm
    _ = (-f 0 + f 0) + f 0 := by rw [neg_add_cancel]
    _ = -f 0 + (f 0 + f 0) := add_assoc (-f 0) (f 0) (f 0)
    _ = -f 0 + f 0 := by rw [h1]
    _ = 0 := neg_add_cancel (f 0)

private lemma hom_neg {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {f : A → B} (hf : IsAddHom f) (x : A) : f (-x) = -f x := by
  have h1 : f x + f (-x) = 0 := by
    rw [← hf x (-x), add_neg_cancel, hom_zero hf]
  calc
    f (-x) = 0 + f (-x) := (zero_add (f (-x))).symm
    _ = (-f x + f x) + f (-x) := by rw [neg_add_cancel]
    _ = -f x + (f x + f (-x)) := add_assoc (-f x) (f x) (f (-x))
    _ = -f x + 0 := by rw [h1]
    _ = -f x := add_zero (-f x)

private lemma inj_of_ker_zero {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {f : A → B} (hf : IsAddHom f) (hker : ∀ a : A, f a = 0 → a = 0) :
    ∀ a1 a2 : A, f a1 = f a2 → a1 = a2 := by
  intro a1 a2 h
  have h0 : f (a1 + -a2) = 0 := by
    rw [hf, hom_neg hf, h, add_neg_cancel]
  have hd : a1 + -a2 = 0 := hker (a1 + -a2) h0
  calc
    a1 = a1 + 0 := (add_zero a1).symm
    _ = a1 + (-a2 + a2) := by rw [neg_add_cancel]
    _ = (a1 + -a2) + a2 := (add_assoc a1 (-a2) a2).symm
    _ = 0 + a2 := by rw [hd]
    _ = a2 := zero_add a2

private lemma iso_id (A : Type) [AddCommGroup A] :
    IsGroupIso (fun x : A => x) :=
  ⟨fun _ _ => rfl, fun _ _ h => h, fun b => ⟨b, rfl⟩⟩

private lemma iso_comp {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {f : A → B} {g : B → C} (hf : IsGroupIso f) (hg : IsGroupIso g) :
    IsGroupIso (fun x => g (f x)) := by
  rcases hf with ⟨hf_hom, hf_inj, hf_surj⟩
  rcases hg with ⟨hg_hom, hg_inj, hg_surj⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    dsimp only
    rw [hf_hom, hg_hom]
  · intro a1 a2 h
    exact hf_inj a1 a2 (hg_inj (f a1) (f a2) h)
  · intro c
    rcases hg_surj c with ⟨b, rfl⟩
    rcases hf_surj b with ⟨a, rfl⟩
    exact ⟨a, rfl⟩

private lemma subsingleton_between_zeros {A B C : Type}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {f : A → B} {g : B → C}
    (hf : IsAddHom f) (hex : IsExactAt f g)
    (hA : IsSubsingletonGroup A) (hC : IsSubsingletonGroup C) :
    IsSubsingletonGroup B := by
  intro b
  rcases (hex b).mp (hC (g b)) with ⟨a, rfl⟩
  rw [hA a, hom_zero hf]

private lemma inj_of_exact_from_zero {A B C : Type}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {f : A → B} {g : B → C}
    (hf : IsAddHom f) (hg : IsAddHom g) (hex : IsExactAt f g)
    (hA : IsSubsingletonGroup A) :
    ∀ b1 b2 : B, g b1 = g b2 → b1 = b2 := by
  apply inj_of_ker_zero hg
  intro b hb
  rcases (hex b).mp hb with ⟨a, rfl⟩
  rw [hA a, hom_zero hf]

private lemma surj_of_exact_to_zero {A B C : Type}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {f : A → B} {g : B → C}
    (hex : IsExactAt f g) (hC : IsSubsingletonGroup C) :
    ∀ b : B, ∃ a : A, f a = b := by
  intro b
  exact (hex b).mp (hC (g b))

private lemma subsingleton_of_inj_to_zero {A B : Type}
    [AddCommGroup A] [AddCommGroup B]
    {f : A → B} (hf : IsAddHom f)
    (hinj : ∀ a1 a2 : A, f a1 = f a2 → a1 = a2)
    (hB : IsSubsingletonGroup B) :
    IsSubsingletonGroup A := by
  intro a
  apply hinj a 0
  rw [hom_zero hf, hB (f a)]

private lemma inj_of_prev_surj {A B C D : Type}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    {f : A → B} {g : B → C} {h : C → D}
    (hh : IsAddHom h) (hex1 : IsExactAt f g) (hex2 : IsExactAt g h)
    (hsurj : ∀ b : B, ∃ a : A, f a = b) :
    ∀ c1 c2 : C, h c1 = h c2 → c1 = c2 := by
  apply inj_of_ker_zero hh
  intro c hc
  rcases (hex2 c).mp hc with ⟨b, rfl⟩
  exact (hex1 b).mpr (hsurj b)

private lemma fiber_vanish_low {c : Nat} {E : Int → Nat → Type}
    [∀ m i, AddCommGroup (E m i)]
    (hVan : IsProjectiveFiberVanishing c E)
    {m : Int} {i : Nat} (hm : m < (c : Int)) (hi : 1 ≤ i) :
    IsSubsingletonGroup (E m i) := by
  rcases hVan with ⟨_, hE_mid, hE_top⟩
  if hci : i = c - 1 then
    subst hci
    exact hE_top m hm
  else
    exact hE_mid m i hi hci

private lemma main_proof :
    ∀ (c : Nat) (H E : Int → Nat → Type)
      [∀ m i, AddCommGroup (H m i)] [∀ m i, AddCommGroup (E m i)]
      (α : ∀ m i, H (m - 1) i → H m i)
      (β : ∀ m i, H m i → E m i)
      (δ : ∀ m i, E m i → H (m - 1) (i + 1)),
      2 ≤ c →
      IsBlowupLES H E α β δ →
      IsProjectiveFiberVanishing c E →
      (∀ i : Nat, 1 ≤ i → IsSubsingletonGroup (H 0 i)) →
      (∀ (m : Int) (e : E m 0), m ≤ 0 → ∃ x : H m 0, β m 0 x = e) →
      (∀ n : Nat, ∃ φ : H 0 0 → H (n : Int) 0, IsGroupIso φ) ∧
      (∀ (k : Int) (i : Nat), k ≤ ((c - 1 : Nat) : Int) → 1 ≤ i → IsSubsingletonGroup (H k i)) ∧
      (∀ (k : Int) (i : Nat), 1 ≤ i → i ≠ c - 1 → IsSubsingletonGroup (H k i)) ∧
      (IsGroupIso (α 1 0) ∧
       (∀ i : Nat, 1 ≤ i → IsSubsingletonGroup (H 1 i)) ∧
       IsShortExact (α 0 0) (β 0 0) ∧
       (∀ i : Nat, 1 ≤ i → IsSubsingletonGroup (H (-1) i)) ∧
       (∀ m : Int, m ≤ 0 → IsShortExact (α m 0) (β m 0))) ∧
      ((∀ m : Int, (c : Int) ≤ m → IsShortExact (α m (c - 1)) (β m (c - 1))) ∧
       IsGroupIso (β (c : Int) (c - 1))) := by
  intro c H E _ _ α β δ hc hLES hVan hH0 hSurj
  rcases hLES with ⟨hα_hom, hβ_hom, hδ_hom, hα0_inj, hex_αβ, hex_βδ, hex_δα⟩
  rcases hVan with ⟨hE_pos0, hE_mid, hE_top⟩
  have hVan' : IsProjectiveFiberVanishing c E := ⟨hE_pos0, hE_mid, hE_top⟩
  -- Part 1: R^0 f_* O(nE) ≅ R^0 f_* O for all n : Nat.
  have hPart1 : ∀ n : Nat, ∃ φ : H 0 0 → H (n : Int) 0, IsGroupIso φ := by
    intro n
    induction n with
    | zero =>
      exact ⟨fun x => x, iso_id (H 0 0)⟩
    | succ n ih =>
      have hstep : IsGroupIso (α ((n + 1 : Nat) : Int) 0) :=
        ⟨hα_hom ((n + 1 : Nat) : Int) 0,
         hα0_inj ((n + 1 : Nat) : Int),
         surj_of_exact_to_zero (hex_αβ ((n + 1 : Nat) : Int) 0)
           (hE_pos0 ((n + 1 : Nat) : Int) (by omega))⟩
      have hsub : ((n + 1 : Nat) : Int) - 1 = (n : Int) := by omega
      have ih' : ∃ φ : H 0 0 → H (((n + 1 : Nat) : Int) - 1) 0, IsGroupIso φ := by
        rwa [hsub]
      rcases ih' with ⟨φ, hφ⟩
      exact ⟨fun x => α ((n + 1 : Nat) : Int) 0 (φ x), iso_comp hφ hstep⟩
  -- Non-positive twists: R^i f_* O(-nE) = 0 for all n : Nat and i ≥ 1.
  have hNeg : ∀ (n : Nat) (i : Nat), 1 ≤ i → IsSubsingletonGroup (H (-(n : Int)) i) := by
    intro n
    induction n with
    | zero =>
      intro i hi
      exact hH0 i hi
    | succ n ih =>
      intro i hi
      cases i with
      | zero => omega
      | succ j =>
        have hm_sub : -(n : Int) - 1 = -((n + 1 : Nat) : Int) := by omega
        rw [← hm_sub]
        have hinj : ∀ a1 a2 : H (-(n : Int) - 1) (j + 1),
            α (-(n : Int)) (j + 1) a1 = α (-(n : Int)) (j + 1) a2 → a1 = a2 := by
          cases j with
          | zero =>
            exact inj_of_prev_surj (hα_hom (-(n : Int)) 1)
              (hex_βδ (-(n : Int)) 0) (hex_δα (-(n : Int)) 0)
              (fun e => hSurj (-(n : Int)) e (by omega))
          | succ k =>
            exact inj_of_exact_from_zero
              (hδ_hom (-(n : Int)) (k + 1)) (hα_hom (-(n : Int)) (k + 2))
              (hex_δα (-(n : Int)) (k + 1))
              (fiber_vanish_low hVan' (by omega) (by omega))
        exact subsingleton_of_inj_to_zero (hα_hom (-(n : Int)) (j + 1)) hinj
          (ih (j + 1) (by omega))
  -- Non-negative twists up to c - 1: R^i f_* O(nE) = 0 for 0 ≤ n ≤ c - 1 and i ≥ 1.
  have hPosLow : ∀ (n : Nat) (i : Nat), n ≤ c - 1 → 1 ≤ i → IsSubsingletonGroup (H (n : Int) i) := by
    intro n
    induction n with
    | zero =>
      intro i _ hi
      exact hH0 i hi
    | succ n ih =>
      intro i hn hi
      have hsub : ((n + 1 : Nat) : Int) - 1 = (n : Int) := by omega
      have hprev : IsSubsingletonGroup (H (((n + 1 : Nat) : Int) - 1) i) := by
        rw [hsub]
        exact ih i (by omega) hi
      exact subsingleton_between_zeros
        (hα_hom ((n + 1 : Nat) : Int) i) (hex_αβ ((n + 1 : Nat) : Int) i)
        hprev (fiber_vanish_low hVan' (by omega) hi)
  -- Part 2: Combined vanishing for all k ≤ c - 1 and i ≥ 1.
  have hPart2 : ∀ (k : Int) (i : Nat), k ≤ ((c - 1 : Nat) : Int) → 1 ≤ i →
      IsSubsingletonGroup (H k i) := by
    intro k i hk hi
    cases k with
    | ofNat n =>
      exact hPosLow n i (Int.ofNat_le.mp hk) hi
    | negSucc n =>
      have hk_eq : Int.negSucc n = -((n + 1 : Nat) : Int) := by omega
      rw [hk_eq]
      exact hNeg (n + 1) i hi
  -- Part 3: Global vanishing outside degree c - 1 for all k ∈ ℤ.
  have hPart3 : ∀ (k : Int) (i : Nat), 1 ≤ i → i ≠ c - 1 → IsSubsingletonGroup (H k i) := by
    intro k i hi hne
    cases k with
    | negSucc n =>
      have hk_eq : Int.negSucc n = -((n + 1 : Nat) : Int) := by omega
      rw [hk_eq]
      exact hNeg (n + 1) i hi
    | ofNat n =>
      induction n with
      | zero =>
        exact hH0 i hi
      | succ n ih =>
        have hsub : ((n + 1 : Nat) : Int) - 1 = (n : Int) := by omega
        have hprev : IsSubsingletonGroup (H (((n + 1 : Nat) : Int) - 1) i) := by
          rw [hsub]
          exact ih
        exact subsingleton_between_zeros
          (hα_hom ((n + 1 : Nat) : Int) i) (hex_αβ ((n + 1 : Nat) : Int) i)
          hprev (hE_mid ((n + 1 : Nat) : Int) i hi hne)
  -- Part 4: Special cases k = ±1 and the negative ideal-filtration short exact sequences.
  have hNegSES : ∀ m : Int, m ≤ 0 → IsShortExact (α m 0) (β m 0) := by
    intro m hm
    exact ⟨hα_hom m 0, hβ_hom m 0, hα0_inj m, hex_αβ m 0, fun e => hSurj m e hm⟩
  have hPart4 :
      IsGroupIso (α 1 0) ∧
      (∀ i : Nat, 1 ≤ i → IsSubsingletonGroup (H 1 i)) ∧
      IsShortExact (α 0 0) (β 0 0) ∧
      (∀ i : Nat, 1 ≤ i → IsSubsingletonGroup (H (-1) i)) ∧
      (∀ m : Int, m ≤ 0 → IsShortExact (α m 0) (β m 0)) :=
    ⟨⟨hα_hom 1 0, hα0_inj 1, surj_of_exact_to_zero (hex_αβ 1 0) (hE_pos0 1 (by omega))⟩,
     fun i hi => hPart2 1 i (by omega) hi,
     hNegSES 0 (by omega),
     fun i hi => hPart2 (-1) i (by omega) hi,
     hNegSES⟩
  -- Part 5: Positive threshold m ≥ c at degree c - 1.
  have hPosSES : ∀ m : Int, (c : Int) ≤ m → IsShortExact (α m (c - 1)) (β m (c - 1)) := by
    intro m hm
    have hc1 : (c - 2) + 1 = c - 1 := by omega
    have hE_prev : IsSubsingletonGroup (E m (c - 2)) := by
      if h2 : c - 2 = 0 then
        rw [h2]
        exact hE_pos0 m (by omega)
      else
        exact hE_mid m (c - 2) (by omega) (by omega)
    have hα_inj_raw : ∀ a1 a2 : H (m - 1) ((c - 2) + 1),
        α m ((c - 2) + 1) a1 = α m ((c - 2) + 1) a2 → a1 = a2 :=
      inj_of_exact_from_zero (hδ_hom m (c - 2)) (hα_hom m ((c - 2) + 1))
        (hex_δα m (c - 2)) hE_prev
    have hα_inj : ∀ a1 a2 : H (m - 1) (c - 1),
        α m (c - 1) a1 = α m (c - 1) a2 → a1 = a2 := by
      rwa [hc1] at hα_inj_raw
    have hβ_surj : ∀ e : E m (c - 1), ∃ x : H m (c - 1), β m (c - 1) x = e :=
      surj_of_exact_to_zero (hex_βδ m (c - 1))
        (hPart3 (m - 1) ((c - 1) + 1) (by omega) (by omega))
    exact ⟨hα_hom m (c - 1), hβ_hom m (c - 1), hα_inj, hex_αβ m (c - 1), hβ_surj⟩
  have hThreshIso : IsGroupIso (β (c : Int) (c - 1)) := by
    rcases hPosSES (c : Int) (by omega) with ⟨_, hβh, _, hex, hβs⟩
    have hH_prev : IsSubsingletonGroup (H ((c : Int) - 1) (c - 1)) :=
      hPart2 ((c : Int) - 1) (c - 1) (by omega) (by omega)
    have hβ_inj : ∀ b1 b2 : H (c : Int) (c - 1),
        β (c : Int) (c - 1) b1 = β (c : Int) (c - 1) b2 → b1 = b2 :=
      inj_of_exact_from_zero (hα_hom (c : Int) (c - 1)) hβh hex hH_prev
    exact ⟨hβh, hβ_inj, hβs⟩
  exact ⟨hPart1, hPart2, hPart3, hPart4, ⟨hPosSES, hThreshIso⟩⟩

end OMA.P_mo_201842

theorem OMA.solution : type_of% @OMA.S_mo_201842.main :=
  OMA.P_mo_201842.main_proof
