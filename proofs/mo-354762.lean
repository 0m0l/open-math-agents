import OMAStatements.S_mo_354762

namespace OMA.S_mo_354762

def ev : List Nat → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: xs, i + 1 => ev xs i

theorem ev_normExp (m : List Nat) : ev (normExp m) = ev m := by
  induction m with
  | nil => rfl
  | cons a xs ih =>
    funext i
    unfold normExp
    simp only
    by_cases h : a = 0 ∧ normExp xs = []
    · rw [if_pos h]
      cases i with
      | zero => simp [ev, h.1]
      | succ i => show 0 = ev xs i; rw [← ih, h.2]; rfl
    · rw [if_neg h]
      cases i with
      | zero => rfl
      | succ i => simp only [ev]; rw [ih]

theorem normExp_nil_of (b : List Nat) (h : ∀ i, ev b i = 0) : normExp b = [] := by
  induction b with
  | nil => rfl
  | cons a xs ih =>
    have h0 : a = 0 := h 0
    have h1 : normExp xs = [] := ih (fun i => h (i + 1))
    unfold normExp; simp [h0, h1]

theorem normExp_eq_of_ev (a b : List Nat) (h : ev a = ev b) : normExp a = normExp b := by
  induction a generalizing b with
  | nil =>
    rw [normExp_nil_of b (fun i => by rw [← h]; rfl)]; rfl
  | cons x xs ih =>
    cases b with
    | nil =>
      rw [normExp_nil_of (x :: xs) (fun i => by rw [h]; rfl)]; rfl
    | cons y ys =>
      have hxy : x = y := congrFun h 0
      have hr : normExp xs = normExp ys := ih ys (funext fun i => congrFun h (i + 1))
      unfold normExp; rw [hxy, hr]

theorem normExp_eq_iff (a b : List Nat) : normExp a = normExp b ↔ ev a = ev b := by
  constructor
  · intro h; rw [← ev_normExp a, ← ev_normExp b, h]
  · exact normExp_eq_of_ev a b

open Classical in
noncomputable def II (K : (Nat → Nat) → Int) : Poly → Int
  | [] => 0
  | t :: f => t.1 * K (ev t.2) + II K f

open Classical in
noncomputable def dl (E : Nat → Nat) : (Nat → Nat) → Int := fun F => if F = E then 1 else 0

theorem coeffInt_foldl (f : Poly) (m : List Nat) (a : Int) :
    f.foldl (fun acc t => if normExp t.2 = normExp m then acc + t.1 else acc) a
      = a + II (dl (ev m)) f := by
  induction f generalizing a with
  | nil => simp [II]
  | cons t f ih =>
    simp only [List.foldl, II]
    rw [ih]
    by_cases h : normExp t.2 = normExp m
    · rw [if_pos h]; have h' := (normExp_eq_iff _ _).1 h
      simp only [dl, h', if_true]; omega
    · rw [if_neg h]; have h' : ¬ ev t.2 = ev m := fun e => h ((normExp_eq_iff _ _).2 e)
      simp only [dl, h', if_false]; omega

theorem coeffInt_eq (f : Poly) (m : List Nat) : coeffInt f m = II (dl (ev m)) f := by
  unfold coeffInt; simp only; rw [coeffInt_foldl]; omega

theorem II_append (K) (f g : Poly) : II K (f ++ g) = II K f + II K g := by
  induction f with
  | nil => simp [II]
  | cons t f ih => simp only [List.cons_append, II, ih]; omega

theorem II_nil (K) : II K [] = 0 := rfl

theorem II_scale (K) (c : Int) (f : Poly) : II K (polyScale c f) = c * II K f := by
  induction f with
  | nil => simp [II, polyScale]
  | cons t f ih =>
    simp only [polyScale, List.map_cons, II] at *
    rw [ih, Int.mul_add, Int.mul_assoc]

theorem II_add_fn (K L : (Nat → Nat) → Int) (f : Poly) :
    II (fun F => K F + L F) f = II K f + II L f := by
  induction f with
  | nil => simp [II]
  | cons t f ih => simp only [II, ih, Int.mul_add]; omega

theorem II_mul_fn (c : Int) (K : (Nat → Nat) → Int) (f : Poly) :
    II (fun F => c * K F) f = c * II K f := by
  induction f with
  | nil => simp [II]
  | cons t f ih =>
    simp only [II, ih, Int.mul_add]
    rw [← Int.mul_assoc, Int.mul_comm t.1 c, Int.mul_assoc]

theorem II_zero_fn (f : Poly) : II (fun _ => 0) f = 0 := by
  induction f with
  | nil => rfl
  | cons t f ih => simp [II, ih]

theorem II_congr (K L : (Nat → Nat) → Int) (f : Poly) (h : ∀ F, K F = L F) : II K f = II L f := by
  have : K = L := funext h
  rw [this]

theorem II_swap (L : (Nat → Nat) → (Nat → Nat) → Int) (A B : Poly) :
    II (fun F => II (fun G => L F G) B) A = II (fun G => II (fun F => L F G) A) B := by
  induction A with
  | nil => simp only [II]; rw [II_zero_fn]
  | cons a A ih =>
    simp only [II]
    rw [ih, ← II_mul_fn, ← II_add_fn]

theorem II_dvd (d : Int) (K) (f : Poly) (h : ∀ F, d ∣ K F) : d ∣ II K f := by
  induction f with
  | nil => exact Int.dvd_zero d
  | cons t f ih => exact Int.dvd_add (Int.dvd_trans (h _) (Int.dvd_mul_left _ _)) ih

theorem ev_expAddRaw (a b : List Nat) (i : Nat) : ev (expAddRaw a b) i = ev a i + ev b i := by
  induction a generalizing b i with
  | nil => cases b <;> simp [expAddRaw, ev]
  | cons x xs ih =>
    cases b with
    | nil => cases i <;> simp [expAddRaw, ev]
    | cons y ys => cases i <;> simp [expAddRaw, ev, ih]

theorem ev_expAdd (a b : List Nat) : ev (expAdd a b) = fun i => ev a i + ev b i := by
  funext i; unfold expAdd; rw [ev_normExp, ev_expAddRaw]

theorem II_map_mul (K) (c : Int) (m : List Nat) (B : Poly) :
    II K (B.map fun t₂ => (c * t₂.1, expAdd m t₂.2))
      = c * II (fun G => K (fun i => ev m i + G i)) B := by
  induction B with
  | nil => simp [II]
  | cons t B ih =>
    simp only [List.map_cons, II, ih, ev_expAdd, Int.mul_add, Int.mul_assoc]

theorem II_polyMul (K) (A B : Poly) :
    II K (polyMul A B) = II (fun F => II (fun G => K (fun i => F i + G i)) B) A := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    unfold polyMul at *
    rw [List.flatMap_cons, II_append, ih, II_map_mul]; rfl

def sumFrom (g : Nat → Int) : Nat → Nat → Int
  | _, 0 => 0
  | k, n + 1 => g k + sumFrom g (k + 1) n

theorem sumFrom_add (g : Nat → Int) (k n d : Nat) :
    sumFrom g k (n + d) = sumFrom g k n + sumFrom g (k + n) d := by
  induction n generalizing k with
  | zero => simp [sumFrom]
  | succ n ih =>
    rw [Nat.add_right_comm, sumFrom, sumFrom, ih]
    rw [show k + 1 + n = k + (n + 1) by omega]; omega

theorem sumFrom_zero (g : Nat → Int) (k d : Nat) (h : ∀ i, k ≤ i → g i = 0) : sumFrom g k d = 0 := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih => rw [sumFrom, h k (Nat.le_refl _), ih (k + 1) (fun i hi => h i (by omega))]; rfl

theorem sumFrom_ext (g : Nat → Int) (L N : Nat) (hL : L ≤ N) (h : ∀ i, L ≤ i → g i = 0) :
    sumFrom g 0 N = sumFrom g 0 L := by
  obtain ⟨d, rfl⟩ : ∃ d, N = L + d := ⟨N - L, by omega⟩
  rw [sumFrom_add, sumFrom_zero g (0 + L) d (fun i hi => h i (by omega))]; simp

theorem sumFrom_congr (g g' : Nat → Int) (k n : Nat) (h : ∀ i, g i = g' i) :
    sumFrom g k n = sumFrom g' k n := by
  have : g = g' := funext h
  rw [this]

theorem sumFrom_addf (g g' : Nat → Int) (k n : Nat) :
    sumFrom (fun i => g i + g' i) k n = sumFrom g k n + sumFrom g' k n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp only [sumFrom, ih]; omega

theorem II_sumFrom (K : Nat → (Nat → Nat) → Int) (f : Poly) (k n : Nat) :
    II (fun G => sumFrom (fun i => K i G) k n) f = sumFrom (fun i => II (K i) f) k n := by
  induction n generalizing k with
  | zero => simp only [sumFrom]; exact II_zero_fn f
  | succ n ih =>
    simp only [sumFrom]
    rw [II_add_fn, ih]

theorem sumFrom_mul (c : Int) (g : Nat → Int) (k n : Nat) :
    c * sumFrom g k n = sumFrom (fun i => c * g i) k n := by
  induction n generalizing k with
  | zero => simp [sumFrom]
  | succ n ih => simp only [sumFrom, Int.mul_add, ih]

def Dm (i : Nat) (F : Nat → Nat) : Nat → Nat :=
  fun j => if j = i then F i - 1 else if j + 1 = i then F j + 1 else F j

theorem ev_decExpRaw (l : List Nat) (i j : Nat) :
    ev (decExpRaw l i) j = if j = i then ev l i - 1 else ev l j := by
  induction l generalizing i j with
  | nil => cases i <;> simp [decExpRaw, ev]
  | cons a xs ih =>
    cases i with
    | zero => cases j <;> simp [decExpRaw, ev]
    | succ i =>
      cases j with
      | zero => simp [decExpRaw, ev]
      | succ j => simp only [decExpRaw, ev, ih]; simp

theorem ev_incExpRaw (l : List Nat) (k j : Nat) :
    ev (incExpRaw l k) j = if j = k then ev l k + 1 else ev l j := by
  induction l generalizing k j with
  | nil =>
    induction k generalizing j with
    | zero => cases j <;> simp [incExpRaw, ev]
    | succ k ihk => cases j <;> simp [incExpRaw, ev, ihk]
  | cons a xs ih =>
    cases k with
    | zero => cases j <;> simp [incExpRaw, ev]
    | succ k =>
      cases j with
      | zero => simp [incExpRaw, ev]
      | succ j => simp only [incExpRaw, ev, ih]; simp

theorem ev_len (l : List Nat) (i : Nat) (h : l.length ≤ i) : ev l i = 0 := by
  induction l generalizing i with
  | nil => rfl
  | cons a xs ih =>
    cases i with
    | zero => simp at h
    | succ i => exact ih i (by simp at h; omega)

theorem derivMonomAux_II (K) (cm : List Nat) (k : Nat) (xs : List Nat)
    (h : ∀ j, ev xs j = ev cm (k + j)) :
    II K (derivMonomAux cm k xs)
      = sumFrom (fun i => (ev cm i : Int) * K (Dm i (ev cm))) k xs.length := by
  induction xs generalizing k with
  | nil => cases k <;> rfl
  | cons e ys ih =>
    have he : e = ev cm k := by have := h 0; simpa [ev] using this
    have hy : ∀ j, ev ys j = ev cm (k + 1 + j) := by
      intro j; have := h (j + 1); simp only [ev] at this; rw [this]; congr 1; omega
    cases k with
    | zero =>
      simp only [derivMonomAux, List.length_cons, sumFrom]
      rw [II_append, ih 1 (by simpa using hy)]
      congr 1
      by_cases e0 : e = 0
      · simp [e0, II, ← he]
      · rw [if_neg e0]
        simp only [II, Int.add_zero, ← he]
        congr 2
        funext j
        rw [ev_normExp, ev_decExpRaw]; simp [Dm]
    | succ k =>
      simp only [derivMonomAux, List.length_cons, sumFrom]
      rw [II_append, ih (k + 2) (by intro j; rw [hy j])]
      congr 1
      by_cases e0 : e = 0
      · simp [e0, II, ← he]
      · rw [if_neg e0]
        simp only [II, Int.add_zero, ← he]
        congr 2
        funext j
        rw [ev_normExp, ev_incExpRaw, ev_decExpRaw, ev_decExpRaw]
        simp only [Dm]
        by_cases h1 : j = k + 1
        · subst h1; simp
        · by_cases h2 : j = k
          · subst h2; simp
          · simp [h1, h2]

theorem normExp_length (m : List Nat) : (normExp m).length ≤ m.length := by
  induction m with
  | nil => simp [normExp]
  | cons a xs ih =>
    unfold normExp; simp only
    split <;> simp <;> omega

theorem derivMonom_II (K) (m : List Nat) (N : Nat) (hN : m.length ≤ N) :
    II K (derivMonom m) = sumFrom (fun i => (ev m i : Int) * K (Dm i (ev m))) 0 N := by
  unfold derivMonom; simp only
  rw [derivMonomAux_II K _ 0 _ (fun j => by simp), ev_normExp]
  symm
  apply sumFrom_ext
  · exact Nat.le_trans (normExp_length m) hN
  · intro i hi
    rw [← ev_normExp m, ev_len _ i hi]; simp

theorem derivMonom_congr (m m' : List Nat) (h : ev m = ev m') : derivMonom m = derivMonom m' := by
  unfold derivMonom; rw [normExp_eq_of_ev m m' h]

open Classical in
noncomputable def DK (K : (Nat → Nat) → Int) (F : Nat → Nat) : Int :=
  if h : ∃ m, ev m = F then II K (derivMonom (Classical.choose h)) else 0

theorem DK_ev (K) (m : List Nat) : DK K (ev m) = II K (derivMonom m) := by
  have h : ∃ m', ev m' = ev m := ⟨m, rfl⟩
  unfold DK; rw [dif_pos h, derivMonom_congr _ _ (Classical.choose_spec h)]

theorem derivD_II (K) (f : Poly) : II K (derivD f) = II (DK K) f := by
  induction f with
  | nil => rfl
  | cons t f ih =>
    unfold derivD at *
    rw [List.flatMap_cons, II_append, ih, II_scale]; simp only [II]; rw [DK_ev]

theorem II_congr_mem (K L : (Nat → Nat) → Int) (f : Poly)
    (h : ∀ t, t ∈ f → K (ev t.2) = L (ev t.2)) : II K f = II L f := by
  induction f with
  | nil => rfl
  | cons t f ih =>
    simp only [II]
    rw [h t (by simp), ih (fun t' ht' => h t' (by simp [ht']))]

theorem DK_sum (K) (m : List Nat) (N : Nat) (hN : m.length ≤ N) :
    DK K (ev m) = sumFrom (fun i => (ev m i : Int) * K (Dm i (ev m))) 0 N := by
  rw [DK_ev, derivMonom_II K m N hN]

theorem expAddRaw_length (a b : List Nat) : (expAddRaw a b).length ≤ a.length + b.length := by
  induction a generalizing b with
  | nil => cases b <;> simp [expAddRaw]
  | cons x xs ih =>
    cases b with
    | nil => simp [expAddRaw]
    | cons y ys => simp only [expAddRaw, List.length_cons]; have := ih ys; omega

theorem expAdd_length (a b : List Nat) : (expAdd a b).length ≤ a.length + b.length :=
  Nat.le_trans (normExp_length _) (expAddRaw_length a b)

theorem Dm_add_left (i : Nat) (F G : Nat → Nat) (h : 1 ≤ F i) :
    Dm i (fun j => F j + G j) = fun j => Dm i F j + G j := by
  funext j; unfold Dm; by_cases h1 : j = i
  · subst h1; simp; omega
  · by_cases h2 : j + 1 = i <;> simp [h1, h2] <;> omega

theorem Dm_add_right (i : Nat) (F G : Nat → Nat) (h : 1 ≤ G i) :
    Dm i (fun j => F j + G j) = fun j => F j + Dm i G j := by
  funext j; unfold Dm; by_cases h1 : j = i
  · subst h1; simp; omega
  · by_cases h2 : j + 1 = i <;> simp [h1, h2] <;> omega

theorem leib_point (K : (Nat → Nat) → Int) (F G : Nat → Nat) (i : Nat) :
    ((F i + G i : Nat) : Int) * K (Dm i (fun j => F j + G j))
      = (F i : Int) * K (fun j => Dm i F j + G j) + (G i : Int) * K (fun j => F j + Dm i G j) := by
  by_cases hx : F i = 0
  · by_cases hy : G i = 0
    · simp [hx, hy]
    · rw [Dm_add_right i F G (by omega), hx]; simp
  · by_cases hy : G i = 0
    · rw [Dm_add_left i F G (by omega), hy]; simp
    · rw [Int.natCast_add, Int.add_mul]
      congr 1
      · rw [Dm_add_left i F G (by omega)]
      · rw [Dm_add_right i F G (by omega)]

theorem leibniz_II (K) (f g : Poly) :
    II K (derivD (polyMul f g))
      = II K (polyMul (derivD f) g) + II K (polyMul f (derivD g)) := by
  rw [derivD_II, II_polyMul, II_polyMul, II_polyMul, derivD_II, ← II_add_fn]
  apply II_congr_mem
  intro a _
  rw [derivD_II, DK_sum _ a.2 a.2.length (Nat.le_refl _)]
  have e1 : sumFrom (fun i => (ev a.2 i : Int) * II (fun G => K fun j => Dm i (ev a.2) j + G j) g) 0 a.2.length
      = II (fun G => sumFrom (fun i => (ev a.2 i : Int) * K (fun j => Dm i (ev a.2) j + G j)) 0 a.2.length) g := by
    rw [II_sumFrom (fun i G => (ev a.2 i : Int) * K (fun j => Dm i (ev a.2) j + G j))]
    apply sumFrom_congr; intro i; rw [II_mul_fn]
  rw [e1, ← II_add_fn]
  apply II_congr_mem
  intro b _
  have hab : (fun i => ev a.2 i + ev b.2 i) = ev (expAdd a.2 b.2) := (ev_expAdd _ _).symm
  rw [hab, DK_sum K _ (a.2.length + b.2.length) (expAdd_length _ _),
    DK_sum _ b.2 (a.2.length + b.2.length) (by omega)]
  rw [← sumFrom_ext (fun i => (ev a.2 i : Int) * K (fun j => Dm i (ev a.2) j + ev b.2 j)) a.2.length
    (a.2.length + b.2.length) (by omega) (fun i hi => by rw [ev_len _ i hi]; simp)]
  rw [← sumFrom_addf]
  apply sumFrom_congr
  intro i
  rw [← hab]
  exact leib_point K (ev a.2) (ev b.2) i

theorem II_mul_comm_assoc (K) (A B C : Poly) :
    II K (polyMul A (polyMul B C)) = II K (polyMul B (polyMul A C)) := by
  simp only [II_polyMul]
  rw [II_swap]
  apply II_congr; intro G; apply II_congr; intro F; apply II_congr; intro H
  congr 1; funext i; omega

theorem derivD_const1 : derivD (polyConst 1) = [] := by decide

theorem polyMul_nil (f : Poly) : polyMul f [] = [] := by
  induction f with
  | nil => rfl
  | cons t f ih => unfold polyMul at *; rw [List.flatMap_cons, ih]; rfl

theorem pow_II (K) (f : Poly) (k : Nat) :
    II K (derivD (polyPow f (k + 1)))
      = ((k + 1 : Nat) : Int) * II K (polyMul (derivD f) (polyPow f k)) := by
  induction k generalizing K with
  | zero =>
    show II K (derivD (polyMul f (polyConst 1))) = _
    rw [leibniz_II, derivD_const1, polyMul_nil]
    simp [II]; rfl
  | succ k ih =>
    show II K (derivD (polyMul f (polyPow f (k + 1)))) = _
    rw [leibniz_II, II_polyMul K f (derivD _)]
    have : ∀ F : Nat → Nat, II (fun G => K fun i => F i + G i) (derivD (polyPow f (k + 1)))
        = ((k + 1 : Nat) : Int) * II (fun G => K fun i => F i + G i) (polyMul (derivD f) (polyPow f k)) :=
      fun F => ih _
    rw [II_congr _ _ f this, II_mul_fn, ← II_polyMul, II_mul_comm_assoc]
    show _ + _ * II K (polyMul (derivD f) (polyPow f (k + 1))) = _
    rw [show ((k + 1 + 1 : Nat) : Int) = ((k + 1 : Nat) : Int) + 1 by omega, Int.add_mul, Int.one_mul,
      Int.add_comm]

theorem ev_nil : ev [] = fun _ => 0 := by funext i; rfl

theorem II_one_mul (K) (X : Poly) : II K (polyMul (polyConst 1) X) = II K X := by
  rw [II_polyMul]; simp only [polyConst, II, Int.one_mul, Int.add_zero, ev_nil, Nat.zero_add]

theorem II_powA1 (K) (j : Nat) :
    II K (polyPow (polyVar 1) j) = K (fun i => if i = 0 then j else 0) := by
  induction j generalizing K with
  | zero =>
    simp only [polyPow, polyConst, II, Int.one_mul, Int.add_zero, ev_nil]
    congr 1; funext i; split <;> rfl
  | succ j ih =>
    simp only [polyPow]
    rw [II_polyMul]
    simp only [ih]
    simp only [polyVar, varExp, II, Int.one_mul, Int.add_zero]
    congr 1; funext i
    cases i <;> simp [ev] <;> omega

open Classical in
noncomputable def dropE (E0 : Nat → Nat) : Poly → Poly
  | [] => []
  | s :: X => if ev s.2 = E0 then dropE E0 X else s :: dropE E0 X

theorem dropE_len (E0) (X : Poly) : (dropE E0 X).length ≤ X.length := by
  induction X with
  | nil => simp [dropE]
  | cons s X ih => unfold dropE; split <;> simp <;> omega

theorem II_dropE (H) (E0) (X : Poly) :
    II H X = II (dl E0) X * H E0 + II H (dropE E0 X) := by
  induction X with
  | nil => simp [II, dropE]
  | cons s X ih =>
    unfold dropE; simp only [II]
    by_cases h : ev s.2 = E0
    · rw [if_pos h]; simp only [dl, h, if_true]; rw [ih, Int.add_mul, Int.mul_one]; omega
    · rw [if_neg h]; simp only [dl, h, if_false, II]; rw [ih]; simp; omega

open Classical in
theorem II_dl_dropE (E E0) (X : Poly) :
    II (dl E) (dropE E0 X) = if E = E0 then 0 else II (dl E) X := by
  induction X with
  | nil => simp [II, dropE]
  | cons s X ih =>
    unfold dropE; simp only [II]
    by_cases h : ev s.2 = E0
    · rw [if_pos h, ih]
      by_cases hE : E = E0
      · simp [hE]
      · simp only [hE, if_false, dl]; rw [if_neg (by rw [h]; exact fun e => hE e.symm)]; simp
    · rw [if_neg h]; simp only [II]; rw [ih]
      by_cases hE : E = E0
      · simp only [hE, if_true, dl, h, if_false]; simp
      · simp [hE]

theorem II_dvd_of_coeff (d : Int) (X : Poly) (h : ∀ m : List Nat, d ∣ II (dl (ev m)) X) (H) :
    d ∣ II H X := by
  induction hn : X.length using Nat.strongRecOn generalizing X with
  | ind n ihn =>
    cases X with
    | nil => exact Int.dvd_zero d
    | cons t X' =>
      rw [II_dropE H (ev t.2)]
      apply Int.dvd_add (Int.dvd_trans (h t.2) (Int.dvd_mul_right _ _))
      have hl : (dropE (ev t.2) (t :: X')).length < n := by
        rw [← hn]; unfold dropE; rw [if_pos rfl]; have := dropE_len (ev t.2) X'; simp; omega
      apply ihn _ hl _ _ rfl
      intro m
      rw [II_dl_dropE]
      split
      · exact Int.dvd_zero d
      · exact h m

theorem coeffInt_nil (m : List Nat) : coeffInt [] m = 0 := by simp [coeffInt]

theorem pme_of_II (p : Nat) (f g : Poly) (h : ∀ m : List Nat, II (dl (ev m)) f = II (dl (ev m)) g) :
    PolyModEq p f g := by
  intro m; rw [coeffInt_eq, coeffInt_eq, h m, Int.sub_self]; exact Int.dvd_zero _

theorem inMSU_iff (p : Nat) (f : Poly) :
    InMSU p f ↔ ∀ m : List Nat, (p : Int) ∣ II (dl (ev m)) (derivD f) := by
  unfold InMSU PolyModEq
  constructor
  · intro h m; have := h m; rwa [coeffInt_nil, Int.sub_zero, coeffInt_eq] at this
  · intro h m; rw [coeffInt_nil, Int.sub_zero, coeffInt_eq]; exact h m

theorem sumFrom_single (g : Nat → Int) (a : Nat) (hg : ∀ i, i ≠ a → g i = 0) (k n : Nat) :
    sumFrom g k n = if k ≤ a ∧ a < k + n then g a else 0 := by
  induction n generalizing k with
  | zero => simp [sumFrom]; intro h1 h2; omega
  | succ n ih =>
    rw [sumFrom, ih]
    by_cases hk : k = a
    · subst hk
      have : ¬ (k + 1 ≤ k ∧ k < k + 1 + n) := by omega
      rw [if_neg this, if_pos (by omega)]; simp
    · rw [hg k hk, Int.zero_add]
      by_cases h1 : k + 1 ≤ a ∧ a < k + 1 + n
      · rw [if_pos h1, if_pos (by omega)]
      · rw [if_neg h1, if_neg (by omega)]

theorem ev_varExp_succ (k : Nat) : ev (varExp (k + 1)) = fun j => if j = k then 1 else 0 := by
  funext j
  show ev (List.replicate k 0 ++ [1]) j = _
  induction k generalizing j with
  | zero => cases j <;> simp [ev]
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    cases j with
    | zero => simp [ev]
    | succ j => simp only [ev]; rw [ih]; simp

theorem varExp_length (k : Nat) : (varExp k).length = k := by
  cases k with
  | zero => rfl
  | succ k => simp [varExp]

theorem Dm_delta (n : Nat) :
    Dm (n + 1) (fun j => if j = n + 1 then 1 else 0) = fun j => if j = n then 1 else 0 := by
  funext j; unfold Dm
  by_cases h1 : j = n + 1
  · subst h1; simp
  · by_cases h2 : j = n
    · subst h2; simp
    · simp [h1, h2]

theorem part1 : ∀ (p : Nat), 2 ≤ p →
      (∀ f g : Poly, PolyModEq p (derivD (polyAdd f g)) (polyAdd (derivD f) (derivD g))) ∧
      (∀ f g : Poly, PolyModEq p (derivD (polyMul f g))
        (polyAdd (polyMul (derivD f) g) (polyMul f (derivD g)))) ∧
      PolyModEq p (derivD (polyVar 1)) (polyConst 1) ∧
      (∀ n : Nat, PolyModEq p (derivD (polyVar (n + 2))) (polyVar (n + 1))) ∧
      InMSU p (polyConst 1) ∧
      (∀ f g : Poly, InMSU p f → InMSU p g → InMSU p (polyAdd f g)) ∧
      (∀ f g : Poly, InMSU p f → InMSU p g → InMSU p (polyMul f g)) ∧
      (∀ f : Poly, InMSU p (polyPow f p)) ∧
      (∀ k : Nat, 1 ≤ k → k < p → ¬ InMSU p (polyPow (polyVar 1) k)) := by
  intro p hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f g; apply pme_of_II; intro m
    unfold derivD polyAdd; rw [List.flatMap_append]
  · intro f g; apply pme_of_II; intro m
    rw [leibniz_II]; unfold polyAdd; rw [II_append]
  · intro m; rw [show derivD (polyVar 1) = polyConst 1 by decide, Int.sub_self]; exact Int.dvd_zero _
  · intro n; apply pme_of_II; intro m
    rw [derivD_II]
    simp only [polyVar, II, Int.one_mul, Int.add_zero]
    rw [DK_sum _ _ (n + 2) (by rw [varExp_length]; exact Nat.le_refl _), ev_varExp_succ (n + 1), sumFrom_single _ (n + 1)]
    · rw [if_pos (by omega), Dm_delta, ← ev_varExp_succ n]; simp
    · intro i hi; simp [hi]
  · rw [inMSU_iff]; intro m; rw [derivD_const1]; exact Int.dvd_zero _
  · intro f g hf hg
    rw [inMSU_iff] at *
    intro m; unfold polyAdd derivD; rw [List.flatMap_append, II_append]
    exact Int.dvd_add (hf m) (hg m)
  · intro f g hf hg
    rw [inMSU_iff] at *
    intro m
    rw [leibniz_II, II_polyMul, II_polyMul]
    apply Int.dvd_add
    · exact II_dvd_of_coeff _ _ hf _
    · apply II_dvd; intro F; exact II_dvd_of_coeff _ _ hg _
  · intro f
    rw [inMSU_iff]; intro m
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    rw [pow_II]; exact Int.dvd_mul_right _ _
  · intro k hk1 hkp h
    rw [inMSU_iff] at h
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have h1 := h [j]
    rw [pow_II, show derivD (polyVar 1) = polyConst 1 by decide, II_one_mul, II_powA1] at h1
    have e : (fun i => if i = 0 then j else 0) = ev [j] := by funext i; cases i <;> rfl
    rw [e] at h1
    simp only [dl, if_true, Int.mul_one] at h1
    have := Int.natCast_dvd_natCast.1 h1
    have := Nat.le_of_dvd (by omega) this
    omega

def MM (k j : Nat) : Nat → Nat := fun i => (if i = 0 then k else 0) + ev (varExp j) i

theorem ev_varExp (j i : Nat) : ev (varExp j) i = if j ≠ 0 ∧ i = j - 1 then 1 else 0 := by
  cases j with
  | zero => rfl
  | succ j => rw [ev_varExp_succ]; simp

theorem MM_ev (k j : Nat) : MM k j = ev (expAdd [k] (varExp j)) := by
  rw [ev_expAdd]; funext i; unfold MM; cases i <;> rfl

theorem DK_MM (K) (k j : Nat) :
    DK K (MM k j) = (k : Int) * K (MM (k - 1) j) + (if j = 0 then 0 else K (MM k (j - 1))) := by
  rw [MM_ev, DK_sum K _ (j + 2) (Nat.le_trans (expAdd_length _ _) (by rw [varExp_length]; simp; omega)),
    ← MM_ev]
  have hM : ∀ i, MM k j i = (if i = 0 then k else 0) + (if j ≠ 0 ∧ i = j - 1 then 1 else 0) := by
    intro i; unfold MM; rw [ev_varExp]
  rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with hj | hj | hj
  · subst hj
    rw [sumFrom_single _ 0 (fun i hi => by rw [hM]; simp [hi])]
    rw [if_pos (by omega), if_pos rfl, Int.add_zero]
    have a1 : MM k 0 0 = k := by simp [MM, ev_varExp]
    have a2 : Dm 0 (MM k 0) = MM (k - 1) 0 := by
      funext i; unfold Dm MM; simp only [ev_varExp]; cases i <;> simp
    rw [a1, a2]
  · subst hj
    rw [sumFrom_single _ 0 (fun i hi => by rw [hM]; simp [hi])]
    rw [if_pos (by omega), if_neg (by omega), hM]
    simp only [if_true]
    have e1 : Dm 0 (MM k 1) = MM k 0 := by
      funext i; unfold Dm MM; simp only [ev_varExp]; cases i <;> simp
    rw [e1]
    by_cases hk : k = 0
    · subst hk; simp
    · have e2 : MM (k - 1) 1 = MM k 0 := by
        funext i; unfold MM; simp only [ev_varExp]; cases i <;> simp; omega
      rw [e2]; simp; rw [Int.add_mul, Int.one_mul]
  · have g_eq : ∀ i, ((MM k j i : Nat) : Int) * K (Dm i (MM k j))
        = (if i = 0 then (k : Int) * K (Dm 0 (MM k j)) else 0)
          + (if i = j - 1 then K (Dm (j - 1) (MM k j)) else 0) := by
      intro i; rw [hM]
      by_cases h0 : i = 0
      · subst h0
        rw [if_pos rfl, if_neg (show ¬ (j ≠ 0 ∧ 0 = j - 1) by omega), if_pos rfl,
          if_neg (show ¬ (0 = j - 1) by omega)]; simp
      · by_cases h1 : i = j - 1
        · rw [if_neg h0, if_pos (show j ≠ 0 ∧ i = j - 1 from ⟨by omega, h1⟩), if_neg h0, if_pos h1, h1]
          simp
        · rw [if_neg h0, if_neg (show ¬ (j ≠ 0 ∧ i = j - 1) by omega), if_neg h0, if_neg h1]; simp
    rw [sumFrom_congr _ _ 0 (j + 2) g_eq, sumFrom_addf,
      sumFrom_single _ 0 (fun i hi => by simp [hi]), sumFrom_single _ (j - 1) (fun i hi => by simp [hi])]
    have hA : (0 ≤ j - 1 ∧ j - 1 < 0 + (j + 2)) := by omega
    have hB : (0 ≤ 0 ∧ 0 < 0 + (j + 2)) := by omega
    simp only [hA, hB, if_true, show ¬ j = 0 by omega, if_false, and_self]
    have d1 : Dm 0 (MM k j) = MM (k - 1) j := by
      funext i; unfold Dm MM; simp only [ev_varExp]; repeat' split
      all_goals first | omega | simp_all
    have d2 : Dm (j - 1) (MM k j) = MM k (j - 1) := by
      funext i; unfold Dm MM; simp only [ev_varExp]; repeat' split
      all_goals first | omega | simp_all
    rw [d1, d2]

theorem II_powvar (H) (k j : Nat) :
    II H (polyMul (polyPow (polyVar 1) k) (polyVar j)) = H (MM k j) := by
  rw [II_polyMul, II_powA1]
  simp only [polyVar, II, Int.one_mul, Int.add_zero]
  rfl

theorem ev_varExp_MM (n : Nat) : ev (varExp n) = MM 0 n := by
  funext i; unfold MM; cases i <;> simp

def sg (k : Nat) : Int := if k % 2 = 0 then 1 else -1

theorem sg_succ (k : Nat) : sg (k + 1) = - sg k := by
  unfold sg
  by_cases h : k % 2 = 0
  · rw [if_neg (by omega), if_pos h]
  · rw [if_pos (by omega), if_neg h]; rfl

theorem ff_le (n k : Nat) (h : n ≤ k) : fallFact n k = 1 := by
  cases n with
  | zero => rfl
  | succ m => unfold fallFact; rw [if_pos h]

theorem ff_succ (n k : Nat) (h : k < n) : fallFact n k = (k + 1) * fallFact n (k + 1) := by
  induction n with
  | zero => omega
  | succ m ih =>
    unfold fallFact
    rw [if_neg (by omega)]
    by_cases hm : m ≤ k
    · have : m = k := by omega
      subst this
      rw [if_pos (by omega), ff_le m m (Nat.le_refl _)]
    · rw [if_neg (by omega), ih (by omega)]
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm (k + 1) (m + 1)]

theorem tele (K) (n : Nat) : ∀ k, k ≤ n →
    II (DK K) (shiftInvAux n k)
      = sg k * (fallFact n k : Int) * (if n - k = 0 then 0 else K (MM k (n - k - 1))) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [shiftInvAux]
    rw [II_scale]
    simp only [polyVar, II, Int.one_mul, Int.add_zero]
    rw [ev_varExp_MM, DK_MM]
    simp [sg]
  | succ k ih =>
    intro hk
    simp only [shiftInvAux]
    unfold polyAdd
    rw [II_append, ih (by omega), II_scale, II_powvar, DK_MM]
    rw [if_neg (show ¬ (n - k = 0) by omega)]
    have hs : (if (k + 1) % 2 = 0 then (1 : Int) else -1) = sg (k + 1) := rfl
    rw [hs, sg_succ, ff_succ n k (by omega)]
    have e1 : n - k - 1 = n - (k + 1) := by omega
    have e2 : k + 1 - 1 = k := by omega
    rw [e1, e2]
    generalize K (MM k (n - (k + 1))) = x
    generalize (if n - (k + 1) = 0 then 0 else K (MM (k + 1) (n - (k + 1) - 1))) = y
    rw [Int.natCast_mul]
    rw [Int.ofNat_eq_natCast]
    generalize (fallFact n (k + 1) : Int) = a
    generalize sg k = s
    have : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [this]
    grind

theorem part2a (n : Nat) (K) : II (DK K) (shiftInvGen n) = 0 := by
  unfold shiftInvGen; rw [tele K n n (Nat.le_refl _)]; simp

theorem euclid (p a b : Nat) (hp : IsPrimeNat p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with hg | hg
  · right; exact Nat.Coprime.dvd_of_dvd_mul_left hg h
  · left; rw [← hg]; exact Nat.gcd_dvd_right p a

theorem ff0_ndvd (p : Nat) (hp : IsPrimeNat p) : ∀ n, n < p → ¬ p ∣ fallFact n 0 := by
  intro n
  induction n with
  | zero => intro _ h; have h' : p ∣ 1 := h; have := Nat.le_of_dvd (by decide) h'; have := hp.1; omega
  | succ m ih =>
    intro hm h
    unfold fallFact at h
    rw [if_neg (by omega)] at h
    rcases euclid p _ _ hp h with h1 | h1
    · have := Nat.le_of_dvd (by omega) h1; omega
    · exact ih (by omega) h1

theorem coeff_shift (n : Nat) (hn : 2 ≤ n) : ∀ k,
    II (dl (MM 0 n)) (shiftInvAux n k) = (fallFact n 0 : Int) := by
  intro k
  induction k with
  | zero =>
    simp only [shiftInvAux]
    rw [II_scale]
    simp only [polyVar, II, Int.one_mul, Int.add_zero]
    rw [ev_varExp_MM]; simp [dl]
  | succ k ih =>
    simp only [shiftInvAux]; unfold polyAdd
    rw [II_append, ih, II_scale, II_powvar]
    have : MM (k + 1) (n - (k + 1)) ≠ MM 0 n := by
      intro h; have := congrFun h 0; unfold MM at this; simp only [ev_varExp] at this
      revert this; repeat' split
      all_goals first | omega | simp_all
    simp [dl, this]

theorem pme_refl (p : Nat) (f : Poly) : PolyModEq p f f := by
  intro m; rw [Int.sub_self]; exact Int.dvd_zero _

theorem part2 :
    (∀ n : Nat, 1 ≤ n → ∀ m : List Nat, coeffInt (derivD (shiftInvGen n)) m = 0) ∧
    (∀ p n : Nat, IsPrimeNat p → 2 ≤ n → n < p →
       InMSU p (shiftInvGen n) ∧ ¬ PolyModEq p (shiftInvGen n) []) := by
  refine ⟨?_, ?_⟩
  · intro n _ m; rw [coeffInt_eq, derivD_II, part2a]
  · intro p n hp hn hnp
    refine ⟨?_, ?_⟩
    · rw [inMSU_iff]; intro m; rw [derivD_II, part2a]; exact Int.dvd_zero _
    · intro h
      have h1 := h (varExp n)
      rw [coeffInt_nil, Int.sub_zero, coeffInt_eq, ev_varExp_MM] at h1
      unfold shiftInvGen at h1
      rw [coeff_shift n hn] at h1
      exact ff0_ndvd p hp n hnp (Int.natCast_dvd_natCast.1 h1)

theorem wpos (k : Nat) (hk : 1 ≤ k) (xs : List Nat) :
    expWeightAux k xs = 0 ∨ k ≤ expWeightAux k xs := by
  induction xs generalizing k with
  | nil => left; rfl
  | cons e xs ih =>
    simp only [expWeightAux]
    rcases ih (k + 1) (by omega) with h | h
    · rcases Nat.eq_zero_or_pos e with he | he
      · left; rw [he, h]; simp
      · right; have : k ≤ k * e := Nat.le_mul_of_pos_right k he; omega
    · right; omega

theorem wzero (k : Nat) (hk : 1 ≤ k) (xs : List Nat) (h : expWeightAux k xs = 0) :
    ∀ i, ev xs i = 0 := by
  induction xs generalizing k with
  | nil => intro i; rfl
  | cons e xs ih =>
    simp only [expWeightAux] at h
    have h1 : k * e = 0 := by omega
    have he : e = 0 := by
      rcases Nat.mul_eq_zero.1 h1 with h2 | h2
      · omega
      · exact h2
    have h2 := ih (k + 1) (by omega) (by omega)
    intro i; cases i with
    | zero => exact he
    | succ i => exact h2 i

theorem wt1 (l : List Nat) (h : expWeightAux 1 l = 1) : ev l = ev [1] := by
  cases l with
  | nil => simp [expWeightAux] at h
  | cons e xs =>
    have h' : 1 * e + expWeightAux 2 xs = 1 := h
    rw [Nat.one_mul] at h'
    rcases wpos 2 (by omega) xs with h2 | h2
    · have he : e = 1 := by omega
      have hz := wzero 2 (by omega) xs h2
      funext i; cases i with
      | zero => exact he
      | succ i => exact hz i
    · omega

theorem wt2 (l : List Nat) (h : expWeightAux 1 l = 2) : ev l = ev [2] ∨ ev l = ev [0, 1] := by
  cases l with
  | nil => simp [expWeightAux] at h
  | cons e xs =>
    have h' : 1 * e + expWeightAux 2 xs = 2 := h
    rw [Nat.one_mul] at h'
    rcases wpos 2 (by omega) xs with h2 | h2
    · left
      have he : e = 2 := by omega
      have hz := wzero 2 (by omega) xs h2
      funext i; cases i with
      | zero => exact he
      | succ i => exact hz i
    · right
      have he : e = 0 := by omega
      cases xs with
      | nil => simp [expWeightAux] at h2
      | cons e2 ys =>
        have h'' : 2 * e2 + expWeightAux 3 ys = expWeightAux 2 (e2 :: ys) := rfl
        rcases wpos 3 (by omega) ys with h3 | h3
        · have he2 : e2 = 1 := by omega
          have hz := wzero 3 (by omega) ys h3
          funext i; cases i with
          | zero => exact he
          | succ i => cases i with
            | zero => exact he2
            | succ i => exact hz i
        · omega

theorem II_one_point (K) (E0 : Nat → Nat) (f : Poly) (h : ∀ t, t ∈ f → ev t.2 = E0) :
    II K f = II (fun _ => 1) f * K E0 := by
  induction f with
  | nil => simp [II]
  | cons t f ih =>
    simp only [II]
    rw [ih (fun t' ht' => h t' (by simp [ht'])), h t (by simp), Int.add_mul, Int.mul_one]

open Classical in
theorem II_two_point (K) (P Q : Nat → Nat) (hPQ : P ≠ Q) (f : Poly)
    (h : ∀ t, t ∈ f → ev t.2 = P ∨ ev t.2 = Q) :
    II K f = II (dl P) f * K P + II (dl Q) f * K Q := by
  induction f with
  | nil => simp [II]
  | cons t f ih =>
    simp only [II]
    rw [ih (fun t' ht' => h t' (by simp [ht']))]
    rcases h t (by simp) with h1 | h1
    · rw [h1]; simp only [dl, if_true, if_neg hPQ]; rw [Int.add_mul, Int.add_mul]; simp; omega
    · rw [h1]; simp only [dl, if_true, if_neg (Ne.symm hPQ)]; rw [Int.add_mul, Int.add_mul]; simp; omega

theorem homog_ev (d : Nat) (f : Poly) (hf : IsHomog d f) (t) (ht : t ∈ f) :
    expWeightAux 1 t.2 = d := by
  have := hf t ht
  unfold expWeight at this
  have key : ∀ k (a b : List Nat), ev a = ev b → expWeightAux k a = expWeightAux k b := by
    intro k a
    induction a generalizing k with
    | nil =>
      intro b hab
      have hz : ∀ i, ev b i = 0 := fun i => by rw [← hab]; rfl
      clear hab
      induction b generalizing k with
      | nil => rfl
      | cons y ys ihb =>
        simp only [expWeightAux]
        have : y = 0 := hz 0
        rw [this, ← ihb (k + 1) (fun i => hz (i + 1))]; simp [expWeightAux]
    | cons x xs ih =>
      intro b hab
      cases b with
      | nil =>
        have hz : ∀ i, ev (x :: xs) i = 0 := fun i => by rw [hab]; rfl
        have : x = 0 := hz 0
        simp only [expWeightAux]
        rw [this, ih (k + 1) [] (funext fun i => hz (i + 1))]; simp [expWeightAux]
      | cons y ys =>
        simp only [expWeightAux]
        have hxy : x = y := congrFun hab 0
        rw [hxy, ih (k + 1) ys (funext fun i => congrFun hab (i + 1))]
  rw [key 1 t.2 (normExp t.2) (ev_normExp t.2).symm]; exact this

theorem part3 :
    ((∀ p : Nat, 2 ≤ p →
        ¬ PolyModEq p (polyConst 1) [] ∧
        ∀ f : Poly, IsHomog 1 f → InMSU p f → PolyModEq p f []) ∧
     (milnorDeg 2 1 = 2 ∧
      ∀ A S : GradedMod, 1 ≤ A.dim 2 → 1 ≤ S.dim 0 → 1 ≤ (tensorMod A S).dim 2) ∧
     (∀ f : Poly, IsHomog 2 f → InMSU 2 f →
        PolyModEq 2 f (polyScale (coeffInt f [2]) (polyPow (polyVar 1) 2))) ∧
     (let u3 := polyAdd (polyVar 3) (polyAdd (polyMul (polyVar 2) (polyVar 1)) (polyPow (polyVar 1) 3))
      IsHomog 3 u3 ∧ InMSU 2 u3 ∧ coeffInt u3 (varExp 3) = 1 ∧ ¬ PolyModEq 2 u3 [])) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    refine ⟨?_, ?_⟩
    · intro h
      have h1 := h []
      rw [coeffInt_nil, Int.sub_zero, show coeffInt (polyConst 1) [] = ((1 : Nat) : Int) by decide] at h1
      have h2 : p ∣ 1 := Int.natCast_dvd_natCast.1 h1
      have := Nat.le_of_dvd (by decide) h2
      omega
    · intro f hf hm
      have hev : ∀ t, t ∈ f → ev t.2 = ev [1] := fun t ht => wt1 _ (homog_ev 1 f hf t ht)
      rw [inMSU_iff] at hm
      have h1 := hm []
      rw [derivD_II, II_one_point _ _ f hev, DK_ev, show derivMonom [1] = [(1, [])] by decide] at h1
      simp only [II, dl, if_true, Int.add_zero, Int.mul_one] at h1
      intro m
      rw [coeffInt_nil, Int.sub_zero, coeffInt_eq, II_one_point _ _ f hev]
      exact Int.dvd_trans h1 (Int.dvd_mul_right _ _)
  · refine ⟨by decide, ?_⟩
    intro A S hA hS
    show 1 ≤ A.dim 2 * S.dim (2 - 2) + (A.dim 1 * S.dim (2 - 1) + A.dim 0 * S.dim 2)
    have : 1 * 1 ≤ A.dim 2 * S.dim 0 := Nat.mul_le_mul hA hS
    simp only [Nat.sub_self]; omega
  · intro f hf hm
    have hPQ : ev [2] ≠ ev [0, 1] := by intro h; have := congrFun h 0; simp [ev] at this
    have hev : ∀ t, t ∈ f → ev t.2 = ev [2] ∨ ev t.2 = ev [0, 1] :=
      fun t ht => wt2 _ (homog_ev 2 f hf t ht)
    rw [inMSU_iff] at hm
    have h1 := hm [1]
    rw [derivD_II, II_two_point _ _ _ hPQ f hev, DK_ev, DK_ev, show derivMonom [2] = [(2, [1])] by decide,
      show derivMonom [0, 1] = [(1, [1])] by decide] at h1
    simp only [II, dl, if_true, Int.add_zero, Int.mul_one] at h1
    have hB : (2 : Int) ∣ II (dl (ev [0, 1])) f := by
      have : (2 : Int) ∣ II (dl (ev [2])) f * 2 := Int.dvd_mul_left _ _
      have h3 := Int.dvd_sub h1 this
      have e3 : II (dl (ev [2])) f * 2 + II (dl (ev [0, 1])) f - II (dl (ev [2])) f * 2
          = II (dl (ev [0, 1])) f := by omega
      rwa [e3] at h3
    intro m
    have e : (fun i => if i = 0 then 2 else 0) = ev [2] := by funext i; cases i <;> rfl
    rw [coeffInt_eq f m, coeffInt_eq (polyScale _ _) m, II_scale, II_powA1, e,
      II_two_point _ _ _ hPQ f hev, coeffInt_eq f [2]]
    generalize II (dl (ev [2])) f = A
    generalize II (dl (ev [0, 1])) f = B at hB
    generalize dl (ev m) (ev [2]) = x
    generalize dl (ev m) (ev [0, 1]) = y
    have e4 : A * x + B * y - A * x = B * y := by omega
    rw [e4]
    exact Int.dvd_trans hB (Int.dvd_mul_right _ _)
  · refine ⟨by unfold IsHomog; decide, ?_, by decide, ?_⟩
    · rw [inMSU_iff]; intro m
      rw [show derivD (polyAdd (polyVar 3) (polyAdd (polyMul (polyVar 2) (polyVar 1)) (polyPow (polyVar 1) 3)))
        = [(1, [0, 1]), (1, [0, 1]), (1, [2]), (3, [2])] by decide]
      simp only [II, Int.add_zero, Int.one_mul]
      generalize dl (ev m) (ev [0, 1]) = q
      generalize dl (ev m) (ev [2]) = r
      exact ⟨q + 2 * r, by omega⟩
    · intro h
      have := h (varExp 3)
      revert this; decide

theorem prime_ge3 (p : Nat) (hp : IsPrimeNat p) (ho : p % 2 = 1) : 3 ≤ p := by
  have := hp.1; omega

theorem isPowOf_two (p : Nat) (hp : 3 ≤ p) : isPowOf p 2 = false := by
  unfold isPowOf isPowOfAux
  rw [if_neg (by decide), if_neg (by omega), if_neg (by rw [Nat.mod_eq_of_lt (by omega)]; decide)]

theorem isPowOf_self (p : Nat) (hp : 3 ≤ p) : isPowOf p p = true := by
  obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by omega⟩
  unfold isPowOf
  rw [isPowOfAux, if_neg (by omega), if_neg (by omega), if_pos (Nat.mod_self _), Nat.div_self (by omega)]
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
  rw [isPowOfAux, if_pos rfl]

theorem hasSV_rep (p idx j : Nat) (l : List Nat) :
    hasSteenrodVarAux p idx (List.replicate j 0 ++ l) = hasSteenrodVarAux p (idx + j) l := by
  induction j generalizing idx with
  | zero => rfl
  | succ j ih =>
    rw [List.replicate_succ, List.cons_append, hasSteenrodVarAux, ih]
    simp; congr 1; omega

theorem normExp_rep (j : Nat) : normExp (List.replicate j 0 ++ [1]) = List.replicate j 0 ++ [1] := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.replicate_succ, List.cons_append, normExp]
    simp only [ih]
    rw [if_neg (by simp)]

theorem part4 :
    ((∀ p : Nat, IsPrimeNat p → p % 2 = 1 →
        (∀ t : Nat, 1 ≤ t → 4 ≤ milnorDeg p t) ∧
        InMSU p (shiftInvGen 2) ∧ ¬ PolyModEq p (shiftInvGen 2) [] ∧
        PolyModEq p (updMap p (polyVar 1)) (polyVar 1) ∧
        PolyModEq p (updMap p (polyVar (p - 1))) []) ∧
     PolyModEq 2 (updMap 2 (polyVar 1)) []) := by
  refine ⟨?_, ?_⟩
  · intro p hp ho
    have h3 := prime_ge3 p hp ho
    have hU := part2.2 p 2 hp (Nat.le_refl _) (by omega)
    refine ⟨?_, hU.1, hU.2, ?_, ?_⟩
    · intro t ht
      unfold milnorDeg
      have : p ^ 1 ≤ p ^ t := Nat.pow_le_pow_right (by omega) ht
      rw [Nat.pow_one] at this; omega
    · have : updMap p (polyVar 1) = polyVar 1 := by
        simp [updMap, polyVar, varExp, normExp, hasSteenrodVarAux, isPowOf_two p h3]
      rw [this]; exact pme_refl _ _
    · have : updMap p (polyVar (p - 1)) = [] := by
        obtain ⟨q, hq⟩ : ∃ q, p - 1 = q + 1 := ⟨p - 2, by omega⟩
        rw [hq]
        simp only [updMap, polyVar, varExp, List.flatMap_cons, List.flatMap_nil, normExp_rep, hasSV_rep]
        rw [hasSteenrodVarAux, show 0 + q + 2 = p by omega, isPowOf_self p h3]
        simp
      rw [this]; exact pme_refl _ _
  · rw [show updMap 2 (polyVar 1) = [] by decide]; exact pme_refl _ _

theorem mainProof :
    (∀ (p : Nat), 2 ≤ p →
      (∀ f g : Poly, PolyModEq p (derivD (polyAdd f g)) (polyAdd (derivD f) (derivD g))) ∧
      (∀ f g : Poly, PolyModEq p (derivD (polyMul f g))
        (polyAdd (polyMul (derivD f) g) (polyMul f (derivD g)))) ∧
      PolyModEq p (derivD (polyVar 1)) (polyConst 1) ∧
      (∀ n : Nat, PolyModEq p (derivD (polyVar (n + 2))) (polyVar (n + 1))) ∧
      InMSU p (polyConst 1) ∧
      (∀ f g : Poly, InMSU p f → InMSU p g → InMSU p (polyAdd f g)) ∧
      (∀ f g : Poly, InMSU p f → InMSU p g → InMSU p (polyMul f g)) ∧
      (∀ f : Poly, InMSU p (polyPow f p)) ∧
      (∀ k : Nat, 1 ≤ k → k < p → ¬ InMSU p (polyPow (polyVar 1) k))) ∧
    ((∀ n : Nat, 1 ≤ n → ∀ m : List Nat, coeffInt (derivD (shiftInvGen n)) m = 0) ∧
     (∀ p n : Nat, IsPrimeNat p → 2 ≤ n → n < p →
       InMSU p (shiftInvGen n) ∧ ¬ PolyModEq p (shiftInvGen n) [])) ∧
    ((∀ p : Nat, 2 ≤ p →
        ¬ PolyModEq p (polyConst 1) [] ∧
        ∀ f : Poly, IsHomog 1 f → InMSU p f → PolyModEq p f []) ∧
     (milnorDeg 2 1 = 2 ∧
      ∀ A S : GradedMod, 1 ≤ A.dim 2 → 1 ≤ S.dim 0 → 1 ≤ (tensorMod A S).dim 2) ∧
     (∀ f : Poly, IsHomog 2 f → InMSU 2 f →
        PolyModEq 2 f (polyScale (coeffInt f [2]) (polyPow (polyVar 1) 2))) ∧
     (let u3 := polyAdd (polyVar 3) (polyAdd (polyMul (polyVar 2) (polyVar 1)) (polyPow (polyVar 1) 3))
      IsHomog 3 u3 ∧ InMSU 2 u3 ∧ coeffInt u3 (varExp 3) = 1 ∧ ¬ PolyModEq 2 u3 [])) ∧
    ((∀ p : Nat, IsPrimeNat p → p % 2 = 1 →
        (∀ t : Nat, 1 ≤ t → 4 ≤ milnorDeg p t) ∧
        InMSU p (shiftInvGen 2) ∧ ¬ PolyModEq p (shiftInvGen 2) [] ∧
        PolyModEq p (updMap p (polyVar 1)) (polyVar 1) ∧
        PolyModEq p (updMap p (polyVar (p - 1))) []) ∧
     PolyModEq 2 (updMap 2 (polyVar 1)) []) :=
  ⟨part1, part2, part3, part4⟩

end OMA.S_mo_354762

theorem OMA.solution : type_of% @OMA.S_mo_354762.main := OMA.S_mo_354762.mainProof
