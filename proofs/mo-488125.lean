import OMAStatements.S_mo_488125

open OMA.S_mo_488125

namespace OMA_mo_488125_Proof

/-! ### Section 1: `Sign` Algebra, `List` / `FinPerm` / `cycleCount` Lemmas -/

private theorem sign_mul_pos (s : Sign) : s.mul .pos = s := by cases s <;> rfl
private theorem sign_pos_mul (s : Sign) : Sign.pos.mul s = s := rfl
private theorem sign_mul_self (s : Sign) : s.mul s = .pos := by cases s <;> rfl
private theorem sign_mul_comm (a b : Sign) : a.mul b = b.mul a := by cases a <;> cases b <;> rfl
private theorem sign_mul_assoc (a b c : Sign) : (a.mul b).mul c = a.mul (b.mul c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem list_nodup_length_le {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => exact Nat.zero_le _
  | cons a l₁' ih =>
    have ha : a ∈ l₂ := hsub a (List.Mem.head _)
    have hnd' : l₁'.Nodup := (List.nodup_cons.mp hnd).2
    have hna : a ∉ l₁' := (List.nodup_cons.mp hnd).1
    have hsub' : ∀ x ∈ l₁', x ∈ l₂.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hna (h ▸ hx)
      exact List.mem_erase_of_ne hne |>.mpr (hsub x (List.Mem.tail _ hx))
    have hle := ih hnd' hsub'
    have her : (l₂.erase a).length + 1 = l₂.length := by
      have := List.length_erase_of_mem ha
      have hpos : 0 < l₂.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]
    omega

private theorem list_nodup_fin_length_le {n : Nat} {l : List (Fin n)} (hnd : l.Nodup) :
    l.length ≤ n := by
  have := list_nodup_length_le hnd (fun x _ => List.mem_finRange x)
  simpa [List.length_finRange] using this

private theorem iterateN_add {α : Type} (f : α → α) (a b : Nat) (x : α) :
    iterateN f (a + b) x = iterateN f a (iterateN f b x) := by
  induction a with
  | zero => simp [iterateN]
  | succ a' ih =>
    rw [Nat.succ_add]
    simp only [iterateN, ih]

private theorem iterateN_comm {α : Type} (f : α → α) (k : Nat) (x : α) :
    iterateN f k (f x) = f (iterateN f k x) := by
  induction k with
  | zero => rfl
  | succ k' ih => simp only [iterateN, ih]

private theorem finPerm_inv_iterate {n : Nat} (π : FinPerm n) (k : Nat) (x : Fin n) :
    iterateN π.invFun k (iterateN π.toFun k x) = x := by
  induction k with
  | zero => rfl
  | succ k' ih =>
    simp only [iterateN]
    rw [← iterateN_comm π.invFun, π.left_inv, ih]

private theorem finPerm_to_iterate {n : Nat} (π : FinPerm n) (k : Nat) (x : Fin n) :
    iterateN π.toFun k (iterateN π.invFun k x) = x := by
  induction k with
  | zero => rfl
  | succ k' ih =>
    simp only [iterateN]
    rw [← iterateN_comm π.toFun, π.right_inv, ih]

private theorem finPerm_injective {n : Nat} (π : FinPerm n) {x y : Fin n}
    (h : π.toFun x = π.toFun y) : x = y := by
  have := congrArg π.invFun h
  rwa [π.left_inv, π.left_inv] at this

private theorem finPerm_iterate_inj {n : Nat} (π : FinPerm n) (k : Nat) {x y : Fin n}
    (h : iterateN π.toFun k x = iterateN π.toFun k y) : x = y := by
  have := congrArg (iterateN π.invFun k) h
  rwa [finPerm_inv_iterate, finPerm_inv_iterate] at this

/-- Every element of `Fin n` returns to itself under `π` within `1 .. n` steps. -/
private theorem finPerm_period {n : Nat} (π : FinPerm n) (x : Fin n) :
    ∃ p : Nat, 1 ≤ p ∧ p ≤ n ∧ iterateN π.toFun p x = x := by
  -- Pigeonhole on the list `[x, π x, ..., π^n x]` of length `n + 1` in `Fin n`
  have hnot_nd : ¬ ((List.range (n + 1)).map (fun k => iterateN π.toFun k x)).Nodup := by
    intro hnd
    have hle := list_nodup_fin_length_le hnd
    simp at hle
    omega
  -- Extract indices `i < j ≤ n` with `π^i x = π^j x`
  have hex : ∃ i j : Nat, i < j ∧ j ≤ n ∧ iterateN π.toFun i x = iterateN π.toFun j x := by
    have haux : ∀ (m : Nat),
        ¬ ((List.range m).map (fun k => iterateN π.toFun k x)).Nodup →
        ∃ i j, i < j ∧ j < m ∧ iterateN π.toFun i x = iterateN π.toFun j x := by
      intro m
      induction m with
      | zero => intro h; exact False.elim (h List.nodup_nil)
      | succ m' ih =>
        intro h
        rw [List.range_succ, List.map_append, List.map_singleton, List.nodup_append] at h
        by_cases h1 : ((List.range m').map (fun k => iterateN π.toFun k x)).Nodup
        · have hmem : iterateN π.toFun m' x ∈ (List.range m').map (fun k => iterateN π.toFun k x) := by
            apply Classical.byContradiction
            intro hnm
            apply h
            refine ⟨h1, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, ?_⟩
            intro a ha b hb
            rw [List.mem_singleton.mp hb]
            intro heq; exact hnm (heq ▸ ha)
          obtain ⟨i, hi, heq⟩ := List.mem_map.mp hmem
          exact ⟨i, m', List.mem_range.mp hi, Nat.lt_succ_self m', heq⟩
        · obtain ⟨i, j, hij, hjm, heq⟩ := ih h1
          exact ⟨i, j, hij, Nat.lt_succ_of_lt hjm, heq⟩
    obtain ⟨i, j, hij, hjn, heq⟩ := haux (n + 1) hnot_nd
    exact ⟨i, j, hij, Nat.lt_succ_iff.mp hjn, heq⟩
  obtain ⟨i, j, hij, hjn, heq⟩ := hex
  refine ⟨j - i, by omega, by omega, ?_⟩
  have hj : j = i + (j - i) := by omega
  rw [hj, iterateN_add] at heq
  exact (finPerm_iterate_inj π i heq).symm

/-- Any iterate `π^m x` equals `π^k x` for some `k < n`. -/
private theorem finPerm_iterate_mod {n : Nat} (π : FinPerm n) (x : Fin n) (m : Nat) :
    ∃ k : Fin n, iterateN π.toFun m x = iterateN π.toFun k.val x := by
  obtain ⟨p, hp1, hpn, hper⟩ := finPerm_period π x
  have hmod : ∀ q r, iterateN π.toFun (q * p + r) x = iterateN π.toFun r x := by
    intro q r
    induction q with
    | zero => simp
    | succ q' ih =>
      rw [Nat.succ_mul, Nat.add_right_comm, iterateN_add, hper, ih]
  have hdiv : m = (m / p) * p + m % p := by
    have := Nat.div_add_mod m p; rw [Nat.mul_comm]; omega
  refine ⟨⟨m % p, Nat.lt_of_lt_of_le (Nat.mod_lt m (by omega)) hpn⟩, ?_⟩
  have hres := hmod (m / p) (m % p)
  rwa [← hdiv] at hres

private theorem isOrbitMin_iff_forall {n : Nat} (π : FinPerm n) (x : Fin n) :
    isOrbitMin π.toFun x = true ↔ ∀ m : Nat, x.val ≤ (iterateN π.toFun m x).val := by
  unfold isOrbitMin
  rw [List.all_eq_true]
  constructor
  · intro h m
    obtain ⟨k, hk⟩ := finPerm_iterate_mod π x m
    rw [hk]
    exact of_decide_eq_true (h k (List.mem_finRange k))
  · intro h k _
    exact decide_eq_true (h k.val)

private theorem finPerm_inv_orbit_mem {n : Nat} (π : FinPerm n) (x : Fin n) (m : Nat) :
    ∃ k : Nat, iterateN π.invFun m x = iterateN π.toFun k x := by
  obtain ⟨p, hp1, _, hper⟩ := finPerm_period π x
  induction m with
  | zero => exact ⟨0, rfl⟩
  | succ m' ih =>
    obtain ⟨k, hk⟩ := ih
    simp only [iterateN, hk]
    refine ⟨p - 1 + k, ?_⟩
    have h1 : iterateN π.toFun (p - 1 + k) x = iterateN π.toFun (p - 1) (iterateN π.toFun k x) :=
      iterateN_add π.toFun (p - 1) k x
    rw [h1]
    apply finPerm_injective π
    rw [π.right_inv]
    have h2 : π.toFun (iterateN π.toFun (p - 1) (iterateN π.toFun k x)) =
        iterateN π.toFun p (iterateN π.toFun k x) := by
      have hp : p = (p - 1) + 1 := by omega
      rw [hp]; rfl
    rw [h2, ← iterateN_add, Nat.add_comm, iterateN_add, hper]

private theorem cycleCount_inv {n : Nat} (π : FinPerm n) :
    cycleCount π.invFun = cycleCount π.toFun := by
  unfold cycleCount
  congr 1
  apply List.filter_congr
  intro x _
  let πInv : FinPerm n := ⟨π.invFun, π.toFun, π.right_inv, π.left_inv⟩
  have hiff : isOrbitMin π.invFun x = true ↔ isOrbitMin π.toFun x = true := by
    rw [isOrbitMin_iff_forall πInv x, isOrbitMin_iff_forall π x]
    constructor
    · intro h m
      obtain ⟨k, hk⟩ := finPerm_inv_orbit_mem πInv x m
      rw [hk]; exact h k
    · intro h m
      obtain ⟨k, hk⟩ := finPerm_inv_orbit_mem π x m
      rw [hk]; exact h k
  cases h1 : isOrbitMin π.invFun x <;> cases h2 : isOrbitMin π.toFun x <;> simp_all

private theorem list_nodup_map_on {α β : Type} {f : α → β} {l : List α}
    (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) (hnd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (fun x hx y hy h => hinj x (List.Mem.tail _ hx) y (List.Mem.tail _ hy) h) (List.nodup_cons.mp hnd).2⟩
    intro hmem
    obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hmem
    have hab := hinj b (List.Mem.tail _ hb) a (List.Mem.head _) hfb
    exact (List.nodup_cons.mp hnd).1 (hab ▸ hb)

private theorem list_nodup_flatMap {α β : Type} {f : α → List β} {l : List α}
    (h1 : ∀ x ∈ l, (f x).Nodup)
    (h2 : l.Pairwise (fun x y => ∀ a ∈ f x, a ∉ f y)) : (l.flatMap f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨h1 a (List.Mem.head _),
      ih (fun x hx => h1 x (List.Mem.tail _ hx)) (List.pairwise_cons.mp h2).2, ?_⟩
    intro b hb c hc hbc
    subst hbc
    obtain ⟨y, hy, hby⟩ := List.mem_flatMap.mp hc
    exact (List.pairwise_cons.mp h2).1 y hy b hb hby

private theorem cycleCount_conj {n : Nat} (π g : FinPerm n) :
    cycleCount (fun x => g.toFun (π.toFun (g.invFun x))) = cycleCount π.toFun := by
  let σ : FinPerm n := ⟨fun x => g.toFun (π.toFun (g.invFun x)),
    fun x => g.toFun (π.invFun (g.invFun x)),
    fun x => by simp [g.left_inv, π.left_inv, g.right_inv],
    fun x => by simp [g.left_inv, π.right_inv, g.right_inv]⟩
  have hiter : ∀ k x, iterateN σ.toFun k (g.toFun x) = g.toFun (iterateN π.toFun k x) := by
    intro k x
    induction k with
    | zero => rfl
    | succ k' ih => simp only [iterateN, ih, σ, g.left_inv]
  -- Every `x` has an orbit minimum `orbitMin π x`
  have hexMin : ∀ (τ : FinPerm n) (x : Fin n),
      ∃ y : Fin n, isOrbitMin τ.toFun y = true ∧ ∃ k : Nat, iterateN τ.toFun k x = y := by
    intro τ x
    -- Take the minimum val in the finite list `(List.finRange n).map (fun k => iterateN τ.toFun k.val x)`
    have haux : ∀ (l : List (Fin n)), l ≠ [] → ∃ y ∈ l, ∀ z ∈ l, y.val ≤ z.val := by
      intro l
      induction l with
      | nil => intro h; exact False.elim (h rfl)
      | cons a l' ih =>
        intro _
        cases l' with
        | nil => exact ⟨a, List.Mem.head _, fun z hz => by rw [List.mem_singleton.mp hz]; exact Nat.le_refl _⟩
        | cons b l'' =>
          obtain ⟨y, hy, hmin⟩ := ih (by simp)
          by_cases hle : a.val ≤ y.val
          · exact ⟨a, List.Mem.head _, fun z hz => by
              rcases List.mem_cons.mp hz with rfl | hz'
              · exact Nat.le_refl _
              · exact Nat.le_trans hle (hmin z hz')⟩
          · exact ⟨y, List.Mem.tail _ hy, fun z hz => by
              rcases List.mem_cons.mp hz with rfl | hz'
              · omega
              · exact hmin z hz'⟩
    have hne : ((List.finRange n).map (fun k => iterateN τ.toFun k.val x)) ≠ [] := by
      intro h
      have hlen := congrArg List.length h
      simp only [List.length_map, List.length_finRange, List.length_nil] at hlen
      have := x.isLt; omega
    obtain ⟨y, hy, hmin⟩ := haux _ hne
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hy
    refine ⟨iterateN τ.toFun k.val x, ?_, k.val, rfl⟩
    rw [isOrbitMin_iff_forall τ]
    intro m
    rw [← iterateN_add]
    obtain ⟨k', hk'⟩ := finPerm_iterate_mod τ x (m + k.val)
    rw [hk']
    exact hmin _ (List.mem_map.mpr ⟨k', List.mem_finRange k', rfl⟩)
  -- Helper: two orbit minima in the same orbit are equal
  have horb_min_uniq : ∀ (τ : FinPerm n) {x y : Fin n},
      isOrbitMin τ.toFun x = true → isOrbitMin τ.toFun y = true →
      (∃ k, iterateN τ.toFun k x = y) → x = y := by
    intro τ x y hx hy ⟨k, hk⟩
    have h1 : x.val ≤ y.val := by
      rw [← hk]; exact (isOrbitMin_iff_forall τ x).mp hx k
    have h2 : y.val ≤ x.val := by
      obtain ⟨m, hm⟩ := finPerm_inv_orbit_mem τ y k
      have hback : iterateN τ.invFun k y = x := by rw [← hk, finPerm_inv_iterate]
      rw [← hback, hm]
      exact (isOrbitMin_iff_forall τ y).mp hy m
    exact Fin.ext (Nat.le_antisymm h1 h2)
  -- Build injections in both directions between the filtered lists
  have hle1 : cycleCount π.toFun ≤ cycleCount σ.toFun := by
    let minsπ := (List.finRange n).filter (isOrbitMin π.toFun)
    let minsσ := (List.finRange n).filter (isOrbitMin σ.toFun)
    let f : Fin n → Fin n := fun x => Classical.choose (hexMin σ (g.toFun x))
    have hf_min : ∀ x, isOrbitMin σ.toFun (f x) = true :=
      fun x => (Classical.choose_spec (hexMin σ (g.toFun x))).1
    have hf_orb : ∀ x, ∃ k, iterateN σ.toFun k (g.toFun x) = f x :=
      fun x => (Classical.choose_spec (hexMin σ (g.toFun x))).2
    have hnd : (minsπ.map f).Nodup := by
      apply list_nodup_map_on
      · intro x hx y hy hxy
        have hmx : isOrbitMin π.toFun x = true := (List.mem_filter.mp hx).2
        have hmy : isOrbitMin π.toFun y = true := (List.mem_filter.mp hy).2
        obtain ⟨kx, hkx⟩ := hf_orb x
        obtain ⟨ky, hky⟩ := hf_orb y
        rw [hiter] at hkx hky
        have heq : g.toFun (iterateN π.toFun kx x) = g.toFun (iterateN π.toFun ky y) := by
          rw [hkx, hky, hxy]
        have heq' : iterateN π.toFun kx x = iterateN π.toFun ky y := finPerm_injective g heq
        have hback : iterateN π.invFun ky (iterateN π.toFun kx x) = y := by
          rw [heq', finPerm_inv_iterate]
        obtain ⟨m, hm⟩ := finPerm_inv_orbit_mem π (iterateN π.toFun kx x) ky
        rw [hm, ← iterateN_add] at hback
        exact horb_min_uniq π hmx hmy ⟨m + kx, hback⟩
      · exact (List.nodup_finRange n).filter _
    have hsub : ∀ z ∈ minsπ.map f, z ∈ minsσ := by
      intro z hz
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hz
      exact List.mem_filter.mpr ⟨List.mem_finRange _, hf_min x⟩
    have := list_nodup_length_le hnd hsub
    simpa [cycleCount, minsπ, minsσ] using this
  have hle2 : cycleCount σ.toFun ≤ cycleCount π.toFun := by
    let minsπ := (List.finRange n).filter (isOrbitMin π.toFun)
    let minsσ := (List.finRange n).filter (isOrbitMin σ.toFun)
    let f : Fin n → Fin n := fun y => Classical.choose (hexMin π (g.invFun y))
    have hf_min : ∀ y, isOrbitMin π.toFun (f y) = true :=
      fun y => (Classical.choose_spec (hexMin π (g.invFun y))).1
    have hf_orb : ∀ y, ∃ k, iterateN π.toFun k (g.invFun y) = f y :=
      fun y => (Classical.choose_spec (hexMin π (g.invFun y))).2
    have hnd : (minsσ.map f).Nodup := by
      apply list_nodup_map_on
      · intro x hx y hy hxy
        have hmx : isOrbitMin σ.toFun x = true := (List.mem_filter.mp hx).2
        have hmy : isOrbitMin σ.toFun y = true := (List.mem_filter.mp hy).2
        obtain ⟨kx, hkx⟩ := hf_orb x
        obtain ⟨ky, hky⟩ := hf_orb y
        have hgx : iterateN σ.toFun kx x = g.toFun (f x) := by
          have := hiter kx (g.invFun x); rwa [g.right_inv, hkx] at this
        have hgy : iterateN σ.toFun ky y = g.toFun (f y) := by
          have := hiter ky (g.invFun y); rwa [g.right_inv, hky] at this
        have heq : iterateN σ.toFun kx x = iterateN σ.toFun ky y := by rw [hgx, hgy, hxy]
        have hback : iterateN σ.invFun ky (iterateN σ.toFun kx x) = y := by
          rw [heq, finPerm_inv_iterate]
        obtain ⟨m, hm⟩ := finPerm_inv_orbit_mem σ (iterateN σ.toFun kx x) ky
        rw [hm, ← iterateN_add] at hback
        exact horb_min_uniq σ hmx hmy ⟨m + kx, hback⟩
      · exact (List.nodup_finRange n).filter _
    have hsub : ∀ z ∈ minsσ.map f, z ∈ minsπ := by
      intro z hz
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hz
      exact List.mem_filter.mpr ⟨List.mem_finRange _, hf_min y⟩
    have := list_nodup_length_le hnd hsub
    simpa [cycleCount, minsπ, minsσ] using this
  exact Nat.le_antisymm hle2 hle1

private theorem three_mul_cycleCount_le {n : Nat} (π : FinPerm n)
    (h1 : ∀ x : Fin n, π.toFun x ≠ x)
    (h2 : ∀ x : Fin n, π.toFun (π.toFun x) ≠ x) :
    3 * cycleCount π.toFun ≤ n := by
  let mins := (List.finRange n).filter (isOrbitMin π.toFun)
  let triples := mins.flatMap (fun x => [x, π.toFun x, π.toFun (π.toFun x)])
  have hlen : triples.length = 3 * mins.length := by
    simp only [triples, List.length_flatMap]
    have : ∀ l : List (Fin n), (l.map (fun x => [x, π.toFun x, π.toFun (π.toFun x)].length)).sum = 3 * l.length := by
      intro l; induction l with
      | nil => rfl
      | cons _ t ih => simp only [List.map_cons, List.sum_cons, List.length_cons, List.length_nil] at ih ⊢; omega
    exact this mins
  have horb_min_uniq : ∀ {x y : Fin n},
      isOrbitMin π.toFun x = true → isOrbitMin π.toFun y = true →
      (∃ k, iterateN π.toFun k x = y) → x = y := by
    intro x y hx hy ⟨k, hk⟩
    have ha : x.val ≤ y.val := by rw [← hk]; exact (isOrbitMin_iff_forall π x).mp hx k
    have hb : y.val ≤ x.val := by
      obtain ⟨m, hm⟩ := finPerm_inv_orbit_mem π y k
      have hback : iterateN π.invFun k y = x := by rw [← hk, finPerm_inv_iterate]
      rw [← hback, hm]; exact (isOrbitMin_iff_forall π y).mp hy m
    exact Fin.ext (Nat.le_antisymm ha hb)
  have hnd : triples.Nodup := by
    apply list_nodup_flatMap
    · intro x _
      simp only [List.nodup_cons, List.mem_cons, not_or, List.nodup_nil,
        List.not_mem_nil, not_false_eq_true, and_true]
      exact ⟨⟨(h1 x).symm, (h2 x).symm⟩, (h1 (π.toFun x)).symm⟩
    · apply List.Pairwise.imp_of_mem _ ((List.nodup_finRange n).filter _)
      intro x y hx hy hne a ha hb
      have hmx : isOrbitMin π.toFun x = true := (List.mem_filter.mp hx).2
      have hmy : isOrbitMin π.toFun y = true := (List.mem_filter.mp hy).2
      have hax : ∃ kx, iterateN π.toFun kx x = a := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      have hay : ∃ ky, iterateN π.toFun ky y = a := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      obtain ⟨kx, hkx⟩ := hax
      obtain ⟨ky, hky⟩ := hay
      have hback : iterateN π.invFun ky (iterateN π.toFun kx x) = y := by
        rw [hkx, ← hky, finPerm_inv_iterate]
      obtain ⟨m, hm⟩ := finPerm_inv_orbit_mem π (iterateN π.toFun kx x) ky
      rw [hm, ← iterateN_add] at hback
      exact hne (horb_min_uniq hmx hmy ⟨m + kx, hback⟩)
  have hle := list_nodup_fin_length_le hnd
  rw [hlen] at hle
  exact hle

/-! ### Section 2: Part 1 (Graphs Always Thicken) and Part 2 (Gauge Flips & Orientability) -/

private theorem part1 (X : CombinatorialTwoComplex) (hf : X.numFaces = 0) :
    ∃ T : ThreeThickening X, IsOrientableThickening T := by
  have hcorners : ∀ v : Fin X.numVerts, vertexCorners X v = [] := by
    intro v
    unfold vertexCorners
    rw [List.filter_eq_nil_iff]
    intro st hst _
    unfold allFaceSteps at hst
    obtain ⟨f, _, _⟩ := List.mem_flatMap.mp hst
    have := f.isLt; omega
  have hrot : ∀ v : Fin X.numVerts, PlanarRotationSystem (vertexLink X v) := by
    intro v
    have hc : (vertexCorners X v).length = 0 := by rw [hcorners v]; rfl
    have hno_dart : ∀ d : Fin (2 * (vertexCorners X v).length), False := fun d => by
      have := d.isLt; omega
    refine ⟨⟨⟨fun d => d, fun d => d, fun _ => rfl, fun _ => rfl⟩,
      fun _ => rfl, fun d₁ _ _ => False.elim (hno_dart d₁)⟩, ?_⟩
    have hact : (vertexLink X v).numActiveVerts = 0 := by
      unfold FinGraph.numActiveVerts FinGraph.isActive vertexLink
      have hnil : (List.finRange (vertexHalfEdges X v).length).filter
          (fun u => (List.finRange (2 * (vertexCorners X v).length)).any
            (fun d => decide (vertexLinkSrc X v d = u))) = [] := by
        rw [List.filter_eq_nil_iff]
        intro u _ h
        obtain ⟨d, _, _⟩ := List.any_eq_true.mp h
        exact hno_dart d
      rw [hnil]; rfl
    have hcomp : (vertexLink X v).numActiveComps = 0 := by
      unfold FinGraph.numActiveComps FinGraph.isActiveCompMin FinGraph.isActive
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro u _ h
      obtain ⟨d, _, _⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp h).1
      exact hno_dart d
    have hfac : cycleCount (FinPerm.comp ⟨fun d => d, fun d => d, fun _ => rfl, fun _ => rfl⟩
        (vertexLink X v).alpha).toFun = 0 := by
      unfold cycleCount vertexLink
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro d _ _; exact hno_dart d
    change (vertexLink X v).numActiveVerts +
      cycleCount (FinPerm.comp ⟨fun d => d, fun d => d, fun _ => rfl, fun _ => rfl⟩
        (vertexLink X v).alpha).toFun = (vertexLink X v).numEdges + 2 * (vertexLink X v).numActiveComps
    rw [hact, hcomp, hfac]
    simp [vertexLink, hc]
  refine ⟨⟨hrot, fun _ => .pos, fun f => by have := f.isLt; omega,
    fun e d₁ => by
      have h1 := d₁.isLt
      have h2 : (vertexCorners X (X.src e)).length = 0 := by rw [hcorners]; rfl
      omega⟩,
    ⟨fun _ => .pos, fun _ => rfl⟩⟩

private theorem invRotationSystem {G : FinGraph} (ρ : PlanarRotationSystem G) :
    ∃ ρ' : PlanarRotationSystem G, ρ'.rot.toFun = ρ.rot.invFun := by
  let invRot : FinPerm (2 * G.numEdges) := ⟨ρ.rot.invFun, ρ.rot.toFun, ρ.rot.right_inv, ρ.rot.left_inv⟩
  have hsrc : ∀ d, G.src (invRot.toFun d) = G.src d := by
    intro d
    have := ρ.preserves_src (ρ.rot.invFun d)
    rw [ρ.rot.right_inv] at this
    exact this.symm
  have htrans : ∀ d₁ d₂, G.src d₁ = G.src d₂ → ∃ k, iterateN invRot.toFun k d₁ = d₂ := by
    intro d₁ d₂ h
    obtain ⟨k, hk⟩ := ρ.star_transitive d₂ d₁ h.symm
    exact ⟨k, by rw [← hk]; exact finPerm_inv_iterate ρ.rot k d₂⟩
  let ρ0 : RotationSystem G := ⟨invRot, hsrc, htrans⟩
  have hfaces : ρ0.numFaces = ρ.toRotationSystem.numFaces := by
    unfold RotationSystem.numFaces RotationSystem.facePerm FinPerm.comp
    dsimp only [ρ0, invRot]
    have hinv := cycleCount_inv ρ.toRotationSystem.facePerm
    have hconj := cycleCount_conj ⟨ρ.toRotationSystem.facePerm.invFun, ρ.toRotationSystem.facePerm.toFun,
      ρ.toRotationSystem.facePerm.right_inv, ρ.toRotationSystem.facePerm.left_inv⟩ G.alpha
    have hfun : (fun x => G.alpha.toFun (ρ.toRotationSystem.facePerm.invFun (G.alpha.invFun x))) =
        (fun x => ρ.rot.invFun (G.alpha.toFun x)) := by
      funext x
      simp only [RotationSystem.facePerm, FinPerm.comp]
      have h1 : G.alpha.invFun x = G.alpha.toFun x := by
        have := G.alpha_invol (G.alpha.invFun x)
        rw [G.alpha.right_inv] at this
        exact this.symm
      rw [h1]
      have h2 : G.alpha.toFun (G.alpha.invFun (ρ.rot.invFun (G.alpha.toFun x))) =
          ρ.rot.invFun (G.alpha.toFun x) := G.alpha.right_inv _
      exact h2
    rw [← hfun, hconj, hinv]
    rfl
  exact ⟨⟨ρ0, by rw [hfaces]; exact ρ.euler_planar⟩, rfl⟩

private theorem foldl_sign_mul (l : List (Fin E × Sign)) (w : Fin E → Sign) (acc : Sign) :
    l.foldl (fun a st => a.mul (w st.1)) acc =
      acc.mul (l.foldl (fun a st => a.mul (w st.1)) .pos) := by
  induction l generalizing acc with
  | nil => simp [sign_mul_pos]
  | cons hd tl ih =>
    simp only [List.foldl_cons, sign_pos_mul]
    rw [ih (acc.mul (w hd.1)), ih (w hd.1), sign_mul_assoc]

private theorem gauge_cocycle (X : CombinatorialTwoComplex) (w : Fin X.numEdges → Sign)
    (ε : Fin X.numVerts → Sign) (f : Fin X.numFaces)
    (hcoc : faceSignProd X w f = .pos) :
    faceSignProd X (fun e => ((ε (X.src e)).mul (w e)).mul (ε (X.tgt e))) f = .pos := by
  -- For any step `(e, s)`, `ε(edgeEnd e s) * ε(edgeEnd e s.flip) = ε(src e) * ε(tgt e)`
  have hstep_eq : ∀ (st : Fin X.numEdges × Sign),
      ((ε (X.src st.1)).mul (w st.1)).mul (ε (X.tgt st.1)) =
        (w st.1).mul ((ε (edgeEnd X.src X.tgt st.1 st.2)).mul (ε (edgeEnd X.src X.tgt st.1 st.2.flip))) := by
    intro ⟨e, s⟩
    cases s <;> simp only [edgeEnd, Sign.flip]
    · rw [sign_mul_comm (ε (X.src e)) (w e), sign_mul_assoc]
    · rw [sign_mul_comm (ε (X.src e)) (w e), sign_mul_assoc, sign_mul_comm (ε (X.src e)) (ε (X.tgt e))]
  -- Telescoping along `faceSteps f`
  let steps := X.faceSteps f
  have hlen : 0 < steps.length := X.face_nonempty f
  have htel : ∀ (k : Nat) (hk : k < steps.length),
      (steps.take (k + 1)).foldl
        (fun (acc : Sign) st => acc.mul (((ε (X.src st.1)).mul (w st.1)).mul (ε (X.tgt st.1)))) Sign.pos =
      ((steps.take (k + 1)).foldl (fun (acc : Sign) st => acc.mul (w st.1)) Sign.pos).mul
        ((ε (edgeEnd X.src X.tgt (steps[0]'hlen).1 (steps[0]'hlen).2)).mul
          (ε (edgeEnd X.src X.tgt (steps[k]'hk).1 (steps[k]'hk).2.flip))) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have ht : steps.take 1 = [steps[0]'hlen] := by
        simpa using List.take_succ_eq_append_getElem hlen
      rw [ht]
      simp only [List.foldl_cons, List.foldl_nil, sign_pos_mul]
      exact hstep_eq (steps[0]'hlen)
    | succ k' ih =>
      intro hk
      have hk' : k' < steps.length := by omega
      rw [List.take_succ_eq_append_getElem hk, List.foldl_append, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [ih hk', hstep_eq (steps[k' + 1]'hk)]
      have hcl := X.face_closed f ⟨k', hk'⟩
      dsimp only at hcl
      have hmod : (k' + 1) % (X.faceSteps f).length = k' + 1 := Nat.mod_eq_of_lt hk
      simp only [hmod] at hcl
      change edgeEnd X.src X.tgt (steps[k']'hk').1 (steps[k']'hk').2.flip =
        edgeEnd X.src X.tgt (steps[k' + 1]'hk).1 (steps[k' + 1]'hk).2 at hcl
      rw [← hcl]
      let P := (steps.take (k' + 1)).foldl (fun (acc : Sign) st => acc.mul (w st.1)) Sign.pos
      let a := ε (edgeEnd X.src X.tgt (steps[0]'hlen).1 (steps[0]'hlen).2)
      let b := ε (edgeEnd X.src X.tgt (steps[k']'hk').1 (steps[k']'hk').2.flip)
      let w' := w (steps[k' + 1]'hk).1
      let c := ε (edgeEnd X.src X.tgt (steps[k' + 1]'hk).1 (steps[k' + 1]'hk).2.flip)
      change (P.mul (a.mul b)).mul (w'.mul (b.mul c)) = (P.mul w').mul (a.mul c)
      cases P <;> cases a <;> cases b <;> cases w' <;> cases c <;> rfl
  have hlast : steps.length - 1 < steps.length := by omega
  have htake : steps.take (steps.length - 1 + 1) = steps := by
    rw [show steps.length - 1 + 1 = steps.length by omega, List.take_length]
  unfold faceSignProd
  change steps.foldl (fun (acc : Sign) st => acc.mul (((ε (X.src st.1)).mul (w st.1)).mul (ε (X.tgt st.1)))) Sign.pos = Sign.pos
  rw [← htake, htel (steps.length - 1) hlast, htake]
  have hcl := X.face_closed f ⟨steps.length - 1, hlast⟩
  dsimp only at hcl
  have hmod : (steps.length - 1 + 1) % (X.faceSteps f).length = 0 := by
    have h1 : steps.length - 1 + 1 = (X.faceSteps f).length := by
      change steps.length - 1 + 1 = steps.length; omega
    rw [h1, Nat.mod_self]
  simp only [hmod] at hcl
  change edgeEnd X.src X.tgt (steps[steps.length - 1]'hlast).1 (steps[steps.length - 1]'hlast).2.flip =
    edgeEnd X.src X.tgt (steps[0]'hlen).1 (steps[0]'hlen).2 at hcl
  rw [hcl, sign_mul_self, sign_mul_pos]
  exact hcoc

private theorem part2a (X : CombinatorialTwoComplex) (T : ThreeThickening X)
    (ε : Fin X.numVerts → Sign) :
    ∃ T' : ThreeThickening X,
      (∀ e, T'.edgeSign e = ((ε (X.src e)).mul (T.edgeSign e)).mul (ε (X.tgt e))) ∧
      (∀ v, (T'.vertRot v).rot.toFun =
        match ε v with
        | .pos => (T.vertRot v).rot.toFun
        | .neg => (T.vertRot v).rot.invFun) := by
  let invR : ∀ v, PlanarRotationSystem (vertexLink X v) :=
    fun v => Classical.choose (invRotationSystem (T.vertRot v))
  have hinvR : ∀ v, (invR v).rot.toFun = (T.vertRot v).rot.invFun :=
    fun v => Classical.choose_spec (invRotationSystem (T.vertRot v))
  let vRot : ∀ v, PlanarRotationSystem (vertexLink X v) :=
    fun v => match ε v with | .pos => T.vertRot v | .neg => invR v
  have hvRot : ∀ v, (vRot v).rot.toFun =
      match ε v with
      | .pos => (T.vertRot v).rot.toFun
      | .neg => (T.vertRot v).rot.invFun := by
    intro v
    cases h : ε v
    · simp [vRot, h]
    · simp [vRot, h, hinvR v]
  let w' : Fin X.numEdges → Sign := fun e => ((ε (X.src e)).mul (T.edgeSign e)).mul (ε (X.tgt e))
  refine ⟨⟨vRot, w', fun f => gauge_cocycle X T.edgeSign ε f (T.cocycle f), ?_⟩,
    fun _ => rfl, hvRot⟩
  intro e d₁ d₂ t₁ t₂ h1 h2 h3 h4 h5 h6 hrot
  rw [hvRot (X.src e)] at hrot
  rw [hvRot (X.tgt e)]
  cases hs : ε (X.src e) <;> cases ht : ε (X.tgt e) <;> cases hw : T.edgeSign e <;>
    simp only [w', hs, ht, hw, Sign.mul] at hrot ⊢
  · have := T.edge_compat e d₁ d₂ t₁ t₂ h1 h2 h3 h4 h5 h6 hrot
    rwa [hw] at this
  · have := T.edge_compat e d₁ d₂ t₁ t₂ h1 h2 h3 h4 h5 h6 hrot
    rwa [hw] at this
  · have := T.edge_compat e d₁ d₂ t₁ t₂ h1 h2 h3 h4 h5 h6 hrot
    rw [hw] at this
    exact ((T.vertRot (X.tgt e)).rot.left_inv t₂).symm.trans (congrArg (T.vertRot (X.tgt e)).rot.invFun this) |>.symm
  · have := T.edge_compat e d₁ d₂ t₁ t₂ h1 h2 h3 h4 h5 h6 hrot
    rw [hw] at this
    exact ((T.vertRot (X.tgt e)).rot.left_inv t₁).symm.trans (congrArg (T.vertRot (X.tgt e)).rot.invFun this) |>.symm
  · have hrot' : (T.vertRot (X.src e)).rot.toFun d₂ = d₁ :=
      (congrArg (T.vertRot (X.src e)).rot.toFun hrot.symm).trans ((T.vertRot (X.src e)).rot.right_inv d₁)
    have := T.edge_compat e d₂ d₁ t₂ t₁ h4 h5 h6 h1 h2 h3 hrot'
    rwa [hw] at this
  · have hrot' : (T.vertRot (X.src e)).rot.toFun d₂ = d₁ :=
      (congrArg (T.vertRot (X.src e)).rot.toFun hrot.symm).trans ((T.vertRot (X.src e)).rot.right_inv d₁)
    have := T.edge_compat e d₂ d₁ t₂ t₁ h4 h5 h6 h1 h2 h3 hrot'
    rwa [hw] at this
  · have hrot' : (T.vertRot (X.src e)).rot.toFun d₂ = d₁ :=
      (congrArg (T.vertRot (X.src e)).rot.toFun hrot.symm).trans ((T.vertRot (X.src e)).rot.right_inv d₁)
    have := T.edge_compat e d₂ d₁ t₂ t₁ h4 h5 h6 h1 h2 h3 hrot'
    rw [hw] at this
    exact ((T.vertRot (X.tgt e)).rot.left_inv t₁).symm.trans (congrArg (T.vertRot (X.tgt e)).rot.invFun this) |>.symm
  · have hrot' : (T.vertRot (X.src e)).rot.toFun d₂ = d₁ :=
      (congrArg (T.vertRot (X.src e)).rot.toFun hrot.symm).trans ((T.vertRot (X.src e)).rot.right_inv d₁)
    have := T.edge_compat e d₂ d₁ t₂ t₁ h4 h5 h6 h1 h2 h3 hrot'
    rw [hw] at this
    exact ((T.vertRot (X.tgt e)).rot.left_inv t₂).symm.trans (congrArg (T.vertRot (X.tgt e)).rot.invFun this) |>.symm

private theorem part2b (X : CombinatorialTwoComplex) (T : ThreeThickening X) :
    IsOrientableThickening T ↔
      ∃ T' : ThreeThickening X, GaugeEquivalent T T' ∧ ∀ e, T'.edgeSign e = .pos := by
  constructor
  · rintro ⟨ε, hε⟩
    obtain ⟨T', hw', hrot'⟩ := part2a X T ε
    refine ⟨T', ⟨ε, hw', hrot'⟩, fun e => ?_⟩
    rw [hw' e, hε e]
    cases ε (X.src e) <;> cases ε (X.tgt e) <;> rfl
  · rintro ⟨T', ⟨ε, hw', _⟩, hpos⟩
    refine ⟨ε, fun e => ?_⟩
    have h := hw' e
    rw [hpos e] at h
    cases ha : ε (X.src e) <;> cases hb : ε (X.tgt e) <;> cases hc : T.edgeSign e <;>
      rw [ha, hb, hc] at h <;> cases h <;> rfl

/-! ### Section 3: Part 3 (Euler Bound, Non-Planarity of `K_5`, `coneK5`) -/

private theorem part3a (G : FinGraph) (ρ : PlanarRotationSystem G)
    (hsimp : G.IsSimple) (hconn : G.IsConnected) (hedges : 0 < G.numEdges)
    (hno_fix : ∀ d, ρ.rot.toFun d ≠ d) :
    G.numEdges + 6 ≤ 3 * G.numVerts := by
  -- Step 1: Every vertex is active, so `numActiveVerts = G.numVerts`
  have hact_all : ∀ u : Fin G.numVerts, G.isActive u = true := by
    intro u
    -- Pick dart 0; its source `v₀` is active, and `u` is reachable from `v₀`
    let d0 : Fin (2 * G.numEdges) := ⟨0, by omega⟩
    have hv0_act : G.isActive (G.src d0) = true := by
      unfold FinGraph.isActive
      exact List.any_eq_true.mpr ⟨d0, List.mem_finRange d0, decide_eq_true rfl⟩
    by_cases heq : u = G.src d0
    · rw [heq]; exact hv0_act
    · -- Since `u` is reachable from `G.src d0` and `u ≠ G.src d0`, some step enters `u`
      have hreach : G.reachIn G.numVerts (G.src d0) u = true := hconn.2 (G.src d0) u
      have hstep : ∀ k v, G.reachIn k v u = true → v ≠ u → G.isActive u = true := by
        intro k
        induction k with
        | zero =>
          intro v hr hne
          simp [FinGraph.reachIn] at hr
          exact False.elim (hne hr)
        | succ k' ih =>
          intro v hr hne
          simp only [FinGraph.reachIn, List.any_eq_true, Bool.and_eq_true] at hr
          obtain ⟨w, _, hrw, hadj⟩ := hr
          by_cases hwu : w = u
          · exact ih v (hwu ▸ hrw) hne
          · unfold FinGraph.adjStep at hadj
            simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hadj
            rcases hadj with rfl | ⟨d, _, _, ht⟩
            · exact False.elim (hwu rfl)
            · unfold FinGraph.isActive
              exact List.any_eq_true.mpr ⟨G.alpha.toFun d, List.mem_finRange _, decide_eq_true ht⟩
      exact hstep G.numVerts (G.src d0) hreach (fun h => heq h.symm)
  have hV : G.numActiveVerts = G.numVerts := by
    unfold FinGraph.numActiveVerts
    have : (List.finRange G.numVerts).filter G.isActive = List.finRange G.numVerts :=
      List.filter_eq_self.mpr (fun u _ => hact_all u)
    rw [this, List.length_finRange]
  -- Step 2: Only vertex `⟨0, _⟩` is `isActiveCompMin`, so `numActiveComps = 1`
  have hC : G.numActiveComps = 1 := by
    unfold FinGraph.numActiveComps
    let h0 : Fin G.numVerts := ⟨0, hconn.1⟩
    have hmin_iff : ∀ u : Fin G.numVerts, G.isActiveCompMin u = true ↔ u = h0 := by
      intro u
      unfold FinGraph.isActiveCompMin
      rw [hact_all u, Bool.true_and, List.all_eq_true]
      constructor
      · intro h
        have := h h0 (List.mem_finRange h0)
        rw [hconn.2 u h0] at this
        simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at this
        exact Fin.ext (Nat.le_zero.mp this)
      · rintro rfl v _
        simp [h0]
    have hfilt : (List.finRange G.numVerts).filter G.isActiveCompMin = [h0] := by
      have hnd : ((List.finRange G.numVerts).filter G.isActiveCompMin).Nodup :=
        (List.nodup_finRange G.numVerts).filter _
      have hmem : ∀ u, u ∈ (List.finRange G.numVerts).filter G.isActiveCompMin ↔ u = h0 := by
        intro u; simp [List.mem_filter, hmin_iff]
      cases hf : (List.finRange G.numVerts).filter G.isActiveCompMin with
      | nil =>
        have := (hmem h0).mpr rfl
        rw [hf] at this; cases this
      | cons a tl =>
        have ha : a = h0 := (hmem a).mp (by rw [hf]; exact List.Mem.head _)
        subst ha
        cases tl with
        | nil => rfl
        | cons b tl' =>
          have hb : b = h0 := (hmem b).mp (by rw [hf]; exact List.Mem.tail _ (List.Mem.head _))
          subst hb
          rw [hf] at hnd
          exact False.elim ((List.nodup_cons.mp hnd).1 (List.Mem.head _))
    rw [hfilt]; rfl
  -- Step 3: Every face cycle of `φ = rot ∘ alpha` has length ≥ 3
  have hφ1 : ∀ d, ρ.toRotationSystem.facePerm.toFun d ≠ d := by
    intro d heq
    have hsrc := ρ.preserves_src (G.alpha.toFun d)
    change G.src (ρ.toRotationSystem.facePerm.toFun d) = G.tgt d at hsrc
    rw [heq] at hsrc
    exact hsimp.1 d hsrc
  have hφ2 : ∀ d, ρ.toRotationSystem.facePerm.toFun (ρ.toRotationSystem.facePerm.toFun d) ≠ d := by
    intro d heq
    let d₁ := ρ.toRotationSystem.facePerm.toFun d
    have hsrc1 : G.src d₁ = G.tgt d := ρ.preserves_src (G.alpha.toFun d)
    have hsrc2 : G.src d = G.tgt d₁ := by
      have := ρ.preserves_src (G.alpha.toFun d₁)
      change G.src (ρ.toRotationSystem.facePerm.toFun d₁) = G.tgt d₁ at this
      rwa [heq] at this
    have hsame : G.alpha.toFun d₁ = d := by
      apply hsimp.2 (G.alpha.toFun d₁) d
      · exact hsrc2.symm
      · simp only [FinGraph.tgt, G.alpha_invol]; exact hsrc1
    have hd1 : d₁ = G.alpha.toFun d := by
      rw [← hsame, G.alpha_invol]
    exact hno_fix (G.alpha.toFun d) hd1
  have h3F : 3 * ρ.toRotationSystem.numFaces ≤ 2 * G.numEdges :=
    three_mul_cycleCount_le ρ.toRotationSystem.facePerm hφ1 hφ2
  have heul := ρ.euler_planar
  rw [hV, hC] at heul
  omega

private theorem part3b : ¬ Nonempty (PlanarRotationSystem graphK5) := by
  rintro ⟨ρ⟩
  have hsimp : graphK5.IsSimple := by
    refine ⟨by decide, by decide⟩
  have hconn : graphK5.IsConnected := ⟨by decide, by decide⟩
  have hno_fix : ∀ d : Fin (2 * graphK5.numEdges), ρ.rot.toFun d ≠ d := by
    intro d heq
    have hdec : (List.finRange 20).all (fun d : Fin 20 => (List.finRange 20).any (fun d' : Fin 20 =>
        decide (graphK5.src d' = graphK5.src d) && decide (d'.val ≠ d.val))) = true := by decide
    have hd := (List.all_eq_true.mp hdec) d (List.mem_finRange d)
    obtain ⟨d', _, h⟩ := List.any_eq_true.mp hd
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    have hsrc : graphK5.src d' = graphK5.src d := of_decide_eq_true h1
    have hne : d'.val ≠ d.val := of_decide_eq_true h2
    obtain ⟨k, hk⟩ := ρ.star_transitive d d' hsrc.symm
    have hfix : ∀ m, iterateN ρ.rot.toFun m d = d := by
      intro m; induction m with
      | zero => rfl
      | succ m' ih => simp [iterateN, ih, heq]
    rw [hfix k] at hk
    exact hne (congrArg Fin.val hk.symm)
  have hbound := part3a graphK5 ρ hsimp hconn (by decide) hno_fix
  simp [graphK5] at hbound

private theorem part3c : ¬ Nonempty (ThreeThickening coneK5) := by
  rintro ⟨T⟩
  let G := vertexLink coneK5 ⟨5, by decide⟩
  let ρ := T.vertRot ⟨5, by decide⟩
  have hV : G.numVerts = 5 := by decide
  have hE : G.numEdges = 10 := by decide
  have hsimp : G.IsSimple := ⟨by decide, by decide⟩
  have hconn : G.IsConnected := ⟨by decide, by decide⟩
  have hno_fix : ∀ d : Fin (2 * G.numEdges), ρ.rot.toFun d ≠ d := by
    intro d heq
    have hdec : (List.finRange (2 * G.numEdges)).all (fun d => (List.finRange (2 * G.numEdges)).any (fun d' =>
        decide (G.src d' = G.src d) && decide (d' ≠ d))) = true := by decide
    have hd := (List.all_eq_true.mp hdec) d (List.mem_finRange d)
    obtain ⟨d', _, h⟩ := List.any_eq_true.mp hd
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    have hsrc : G.src d' = G.src d := of_decide_eq_true h1
    have hne : d' ≠ d := of_decide_eq_true h2
    obtain ⟨k, hk⟩ := ρ.star_transitive d d' hsrc.symm
    have hfix : ∀ m, iterateN ρ.rot.toFun m d = d := by
      intro m; induction m with
      | zero => rfl
      | succ m' ih => simp [iterateN, ih, heq]
    rw [hfix k] at hk
    exact hne hk.symm
  have hbound := part3a G ρ hsimp hconn (by decide) hno_fix
  omega

end OMA_mo_488125_Proof

namespace OMA_mo_488125_Proof

/-! ### Section 4: Helper for 3-Regular Stars and Part 4a (Whitney Uniqueness of `K_4`) -/

private theorem rot_star3 {G : FinGraph} (ρ : RotationSystem G)
    (v : Fin G.numVerts) (a b c : Fin (2 * G.numEdges))
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hstar : ∀ d : Fin (2 * G.numEdges), G.src d = v ↔ d = a ∨ d = b ∨ d = c) :
    (ρ.rot.toFun a = b ∧ ρ.rot.toFun b = c ∧ ρ.rot.toFun c = a) ∨
    (ρ.rot.toFun a = c ∧ ρ.rot.toFun c = b ∧ ρ.rot.toFun b = a) := by
  have ha : G.src a = v := (hstar a).mpr (Or.inl rfl)
  have hb : G.src b = v := (hstar b).mpr (Or.inr (Or.inl rfl))
  have hc : G.src c = v := (hstar c).mpr (Or.inr (Or.inr rfl))
  have hmem : ∀ d, G.src d = v → ρ.rot.toFun d = a ∨ ρ.rot.toFun d = b ∨ ρ.rot.toFun d = c :=
    fun d hd => (hstar (ρ.rot.toFun d)).mp (by rw [ρ.preserves_src, hd])
  have hno_fix : ∀ d, G.src d = v → ρ.rot.toFun d ≠ d := by
    intro d hd hfix
    have hother : ∃ d', G.src d' = v ∧ d' ≠ d := by
      rcases (hstar d).mp hd with rfl | rfl | rfl
      · exact ⟨b, hb, hab.symm⟩
      · exact ⟨a, ha, hab⟩
      · exact ⟨a, ha, hac⟩
    obtain ⟨d', hd', hne⟩ := hother
    obtain ⟨k, hk⟩ := ρ.star_transitive d d' (hd.trans hd'.symm)
    have hit : ∀ m, iterateN ρ.rot.toFun m d = d := by
      intro m; induction m with
      | zero => rfl
      | succ m' ih => simp [iterateN, ih, hfix]
    rw [hit k] at hk
    exact hne hk.symm
  have hno_2cyc : ∀ x y, G.src x = v → G.src y = v → ρ.rot.toFun x = y → ρ.rot.toFun y ≠ x := by
    intro x y hx hy hxy hyx
    have hother : ∃ z, G.src z = v ∧ z ≠ x ∧ z ≠ y := by
      rcases (hstar x).mp hx with rfl | rfl | rfl <;>
      rcases (hstar y).mp hy with rfl | rfl | rfl
      · exact False.elim (hno_fix _ hx hxy)
      · exact ⟨c, hc, hac.symm, hbc.symm⟩
      · exact ⟨b, hb, hab.symm, hbc⟩
      · exact ⟨c, hc, hbc.symm, hac.symm⟩
      · exact False.elim (hno_fix _ hx hxy)
      · exact ⟨a, ha, hab, hac⟩
      · exact ⟨b, hb, hbc, hab.symm⟩
      · exact ⟨a, ha, hac, hab⟩
      · exact False.elim (hno_fix _ hx hxy)
    obtain ⟨z, hz, hzx, hzy⟩ := hother
    obtain ⟨k, hk⟩ := ρ.star_transitive x z (hx.trans hz.symm)
    have hit : ∀ m, iterateN ρ.rot.toFun m x = x ∨ iterateN ρ.rot.toFun m x = y := by
      intro m; induction m with
      | zero => exact Or.inl rfl
      | succ m' ih =>
        rcases ih with h | h <;> simp only [iterateN, h]
        · exact Or.inr hxy
        · exact Or.inl hyx
    rcases hit k with h | h <;> rw [h] at hk
    · exact hzx hk.symm
    · exact hzy hk.symm
  rcases hmem a ha with h | h | h
  · exact False.elim (hno_fix a ha h)
  · left
    have hrb : ρ.rot.toFun b = c := by
      rcases hmem b hb with h' | h' | h'
      · exact False.elim (hno_2cyc a b ha hb h h')
      · exact False.elim (hno_fix b hb h')
      · exact h'
    have hrc : ρ.rot.toFun c = a := by
      rcases hmem c hc with h' | h' | h'
      · exact h'
      · exact False.elim (hno_2cyc b c hb hc hrb h')
      · exact False.elim (hno_fix c hc h')
    exact ⟨h, hrb, hrc⟩
  · right
    have hrc : ρ.rot.toFun c = b := by
      rcases hmem c hc with h' | h' | h'
      · exact False.elim (hno_2cyc a c ha hc h h')
      · exact h'
      · exact False.elim (hno_fix c hc h')
    have hrb : ρ.rot.toFun b = a := by
      rcases hmem b hb with h' | h' | h'
      · exact h'
      · exact False.elim (hno_fix b hb h')
      · exact False.elim (hno_2cyc c b hc hb hrc h')
    exact ⟨h, hrc, hrb⟩

/-- Build a 12-dart rotation function from 4 star triples and 4 orientation bits. -/
private def rotOfStars4
    (a0 b0 c0 a1 b1 c1 a2 b2 c2 a3 b3 c3 : Fin 12)
    (s0 s1 s2 s3 : Bool) (d : Fin 12) : Fin 12 :=
  if d = a0 then (if s0 then b0 else c0)
  else if d = b0 then (if s0 then c0 else a0)
  else if d = c0 then (if s0 then a0 else b0)
  else if d = a1 then (if s1 then b1 else c1)
  else if d = b1 then (if s1 then c1 else a1)
  else if d = c1 then (if s1 then a1 else b1)
  else if d = a2 then (if s2 then b2 else c2)
  else if d = b2 then (if s2 then c2 else a2)
  else if d = c2 then (if s2 then a2 else b2)
  else if d = a3 then (if s3 then b3 else c3)
  else if d = b3 then (if s3 then c3 else a3)
  else (if s3 then a3 else b3)

private theorem fin12_ext {f g : Fin 12 → Fin 12}
    (h0 : f ⟨0, by omega⟩ = g ⟨0, by omega⟩)
    (h1 : f ⟨1, by omega⟩ = g ⟨1, by omega⟩)
    (h2 : f ⟨2, by omega⟩ = g ⟨2, by omega⟩)
    (h3 : f ⟨3, by omega⟩ = g ⟨3, by omega⟩)
    (h4 : f ⟨4, by omega⟩ = g ⟨4, by omega⟩)
    (h5 : f ⟨5, by omega⟩ = g ⟨5, by omega⟩)
    (h6 : f ⟨6, by omega⟩ = g ⟨6, by omega⟩)
    (h7 : f ⟨7, by omega⟩ = g ⟨7, by omega⟩)
    (h8 : f ⟨8, by omega⟩ = g ⟨8, by omega⟩)
    (h9 : f ⟨9, by omega⟩ = g ⟨9, by omega⟩)
    (h10 : f ⟨10, by omega⟩ = g ⟨10, by omega⟩)
    (h11 : f ⟨11, by omega⟩ = g ⟨11, by omega⟩) : f = g := by
  funext ⟨d, hd⟩
  match d with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3
  | 4 => exact h4 | 5 => exact h5 | 6 => exact h6 | 7 => exact h7
  | 8 => exact h8 | 9 => exact h9 | 10 => exact h10 | 11 => exact h11

private def k4RotOfBits (s0 s1 s2 s3 : Bool) : Fin 12 → Fin 12 :=
  rotOfStars4
    ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
    ⟨6, by omega⟩ ⟨4, by omega⟩ ⟨3, by omega⟩
    ⟨7, by omega⟩ ⟨9, by omega⟩ ⟨5, by omega⟩
    ⟨8, by omega⟩ ⟨11, by omega⟩ ⟨10, by omega⟩
    s0 s1 s2 s3

private theorem part4a :
    ∃ ρ₁ ρ₂ : PlanarRotationSystem graphK4,
      ρ₁.rot.toFun = k4RotPosFun ∧ ρ₂.rot.toFun = k4RotNegFun ∧
      ∀ ρ : PlanarRotationSystem graphK4,
        ρ.rot.toFun = k4RotPosFun ∨ ρ.rot.toFun = k4RotNegFun := by
  let hρ1 : PlanarRotationSystem graphK4 :=
    ⟨⟨⟨k4RotPosFun, k4RotNegFun,
        fun ⟨d, _⟩ => by match d with | 0|1|2|3|4|5|6|7|8|9|10|11 => rfl,
        fun ⟨d, _⟩ => by match d with | 0|1|2|3|4|5|6|7|8|9|10|11 => rfl⟩,
      by decide,
      fun d₁ d₂ h => by
        have hdec : (List.finRange 12).all (fun a => (List.finRange 12).all (fun b =>
            !decide (graphK4.src a = graphK4.src b) ||
            (List.finRange 3).any (fun k => decide (iterateN k4RotPosFun k.val a = b)))) = true := by
          decide
        have ha := (List.all_eq_true.mp hdec) d₁ (List.mem_finRange d₁)
        have hb := (List.all_eq_true.mp ha) d₂ (List.mem_finRange d₂)
        simp only [h, decide_true, Bool.not_true, Bool.false_or, List.any_eq_true, decide_eq_true_eq] at hb
        obtain ⟨k, _, hk⟩ := hb
        exact ⟨k.val, hk⟩⟩, by decide⟩
  let hρ2 : PlanarRotationSystem graphK4 :=
    ⟨⟨⟨k4RotNegFun, k4RotPosFun,
        fun ⟨d, _⟩ => by match d with | 0|1|2|3|4|5|6|7|8|9|10|11 => rfl,
        fun ⟨d, _⟩ => by match d with | 0|1|2|3|4|5|6|7|8|9|10|11 => rfl⟩,
      by decide,
      fun d₁ d₂ h => by
        have hdec : (List.finRange 12).all (fun a => (List.finRange 12).all (fun b =>
            !decide (graphK4.src a = graphK4.src b) ||
            (List.finRange 3).any (fun k => decide (iterateN k4RotNegFun k.val a = b)))) = true := by
          decide
        have ha := (List.all_eq_true.mp hdec) d₁ (List.mem_finRange d₁)
        have hb := (List.all_eq_true.mp ha) d₂ (List.mem_finRange d₂)
        simp only [h, decide_true, Bool.not_true, Bool.false_or, List.any_eq_true, decide_eq_true_eq] at hb
        obtain ⟨k, _, hk⟩ := hb
        exact ⟨k.val, hk⟩⟩, by decide⟩
  refine ⟨hρ1, hρ2, rfl, rfl, fun ρ => ?_⟩
  have hs0 := rot_star3 ρ.toRotationSystem ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩
    (by decide) (by decide) (by decide) (by decide)
  have hs1 := rot_star3 ρ.toRotationSystem ⟨1, by decide⟩ ⟨6, by decide⟩ ⟨4, by decide⟩ ⟨3, by decide⟩
    (by decide) (by decide) (by decide) (by decide)
  have hs2 := rot_star3 ρ.toRotationSystem ⟨2, by decide⟩ ⟨7, by decide⟩ ⟨9, by decide⟩ ⟨5, by decide⟩
    (by decide) (by decide) (by decide) (by decide)
  have hs3 := rot_star3 ρ.toRotationSystem ⟨3, by decide⟩ ⟨8, by decide⟩ ⟨11, by decide⟩ ⟨10, by decide⟩
    (by decide) (by decide) (by decide) (by decide)
  have hbits : ∃ s0 s1 s2 s3 : Bool, ρ.rot.toFun = k4RotOfBits s0 s1 s2 s3 := by
    refine ⟨decide (ρ.rot.toFun ⟨0, by decide⟩ = ⟨1, by decide⟩),
            decide (ρ.rot.toFun ⟨6, by decide⟩ = ⟨4, by decide⟩),
            decide (ρ.rot.toFun ⟨7, by decide⟩ = ⟨9, by decide⟩),
            decide (ρ.rot.toFun ⟨8, by decide⟩ = ⟨11, by decide⟩), ?_⟩
    rcases hs0 with ⟨h0a, h0b, h0c⟩ | ⟨h0a, h0b, h0c⟩ <;>
    rcases hs1 with ⟨h1a, h1b, h1c⟩ | ⟨h1a, h1b, h1c⟩ <;>
    rcases hs2 with ⟨h2a, h2b, h2c⟩ | ⟨h2a, h2b, h2c⟩ <;>
    rcases hs3 with ⟨h3a, h3b, h3c⟩ | ⟨h3a, h3b, h3c⟩ <;>
    (simp only [h0a, h1a, h2a, h3a]; apply fin12_ext <;> assumption)
  obtain ⟨s0, s1, s2, s3, hfun⟩ := hbits
  have heul := ρ.euler_planar
  have hF : cycleCount (fun d => k4RotOfBits s0 s1 s2 s3 (graphK4.alpha.toFun d)) = 4 := by
    have hV : graphK4.numActiveVerts = 4 := by decide
    have hC : graphK4.numActiveComps = 1 := by decide
    have hE : graphK4.numEdges = 6 := rfl
    unfold RotationSystem.numFaces RotationSystem.facePerm FinPerm.comp at heul
    dsimp only at heul
    rw [hV, hC, hfun] at heul
    change 4 + cycleCount (fun d => k4RotOfBits s0 s1 s2 s3 (graphK4.alpha.toFun d)) =
      graphK4.numEdges + 2 * 1 at heul
    omega
  have hcheck : ∀ b0 b1 b2 b3 : Bool,
      cycleCount (fun d => k4RotOfBits b0 b1 b2 b3 (graphK4.alpha.toFun d)) = 4 →
      (b0 = true ∧ b1 = true ∧ b2 = true ∧ b3 = true) ∨
      (b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = false) := by decide
  rcases hcheck s0 s1 s2 s3 hF with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · left; rw [hfun]; apply fin12_ext <;> rfl
  · right; rw [hfun]; apply fin12_ext <;> rfl

/-! ### Section 5: Parts 4b, 4c, 4d (`complexObs`, `complexOri`, `complexNonOri`) and `OMA.solution` -/

private def obsRotOfBits (s0 s1 s2 s3 : Bool) : Fin 12 → Fin 12 :=
  rotOfStars4
    ⟨6, by omega⟩ ⟨9, by omega⟩ ⟨11, by omega⟩
    ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨4, by omega⟩
    ⟨3, by omega⟩ ⟨7, by omega⟩ ⟨10, by omega⟩
    ⟨1, by omega⟩ ⟨5, by omega⟩ ⟨8, by omega⟩
    s0 s1 s2 s3

private theorem part4b :
    Nonempty (PlanarRotationSystem (vertexLink complexObs ⟨0, Nat.zero_lt_one⟩)) ∧
    ¬ Nonempty (ThreeThickening complexObs) := by
  let G := vertexLink complexObs ⟨0, Nat.zero_lt_one⟩
  have hρ : PlanarRotationSystem G :=
    ⟨⟨⟨obsRotOfBits true true false false, obsRotOfBits false false true true,
        fun ⟨d, _⟩ => by match d with | 0|1|2|3|4|5|6|7|8|9|10|11 => rfl,
        fun ⟨d, _⟩ => by match d with | 0|1|2|3|4|5|6|7|8|9|10|11 => rfl⟩,
      by decide,
      fun d₁ d₂ h => by
        have hdec : (List.finRange 12).all (fun a => (List.finRange 12).all (fun b =>
            !decide (G.src a = G.src b) ||
            (List.finRange 3).any (fun k => decide (iterateN (obsRotOfBits true true false false) k.val a = b)))) = true := by
          decide
        have ha := (List.all_eq_true.mp hdec) d₁ (List.mem_finRange d₁)
        have hb := (List.all_eq_true.mp ha) d₂ (List.mem_finRange d₂)
        simp only [h, decide_true, Bool.not_true, Bool.false_or, List.any_eq_true, decide_eq_true_eq] at hb
        obtain ⟨k, _, hk⟩ := hb
        exact ⟨k.val, hk⟩⟩, by decide⟩
  refine ⟨⟨hρ⟩, ?_⟩
  rintro ⟨T⟩
  let ρ := T.vertRot ⟨0, Nat.zero_lt_one⟩
  have hs0 := rot_star3 ρ.toRotationSystem ⟨0, by decide⟩ ⟨6, by decide⟩ ⟨9, by decide⟩ ⟨11, by decide⟩
    (by decide) (by decide) (by decide) (by decide)
  have hs1 := rot_star3 ρ.toRotationSystem ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨4, by decide⟩
    (by decide) (by decide) (by decide) (by decide)
  have hs2 := rot_star3 ρ.toRotationSystem ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨7, by decide⟩ ⟨10, by decide⟩
    (by decide) (by decide) (by decide) (by decide)
  have hs3 := rot_star3 ρ.toRotationSystem ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨5, by decide⟩ ⟨8, by decide⟩
    (by decide) (by decide) (by decide) (by decide)
  have hbits : ∃ s0 s1 s2 s3 : Bool, ρ.rot.toFun = obsRotOfBits s0 s1 s2 s3 := by
    refine ⟨decide (ρ.rot.toFun ⟨6, by decide⟩ = ⟨9, by decide⟩),
            decide (ρ.rot.toFun ⟨0, by decide⟩ = ⟨2, by decide⟩),
            decide (ρ.rot.toFun ⟨3, by decide⟩ = ⟨7, by decide⟩),
            decide (ρ.rot.toFun ⟨1, by decide⟩ = ⟨5, by decide⟩), ?_⟩
    rcases hs0 with ⟨h0a, h0b, h0c⟩ | ⟨h0a, h0b, h0c⟩ <;>
    rcases hs1 with ⟨h1a, h1b, h1c⟩ | ⟨h1a, h1b, h1c⟩ <;>
    rcases hs2 with ⟨h2a, h2b, h2c⟩ | ⟨h2a, h2b, h2c⟩ <;>
    rcases hs3 with ⟨h3a, h3b, h3c⟩ | ⟨h3a, h3b, h3c⟩ <;>
    (simp only [h0a, h1a, h2a, h3a]; apply fin12_ext <;> assumption)
  obtain ⟨s0, s1, s2, s3, hfun⟩ := hbits
  have heul := ρ.euler_planar
  have hF : cycleCount (fun d => obsRotOfBits s0 s1 s2 s3 (G.alpha.toFun d)) = 4 := by
    have hV : (vertexLink complexObs ⟨0, Nat.zero_lt_one⟩).numActiveVerts = 4 := by decide
    have hC : (vertexLink complexObs ⟨0, Nat.zero_lt_one⟩).numActiveComps = 1 := by decide
    have hE : (vertexLink complexObs ⟨0, Nat.zero_lt_one⟩).numEdges = 6 := by decide
    unfold RotationSystem.numFaces RotationSystem.facePerm FinPerm.comp at heul
    dsimp only at heul
    rw [hV, hC, hfun] at heul
    change 4 + cycleCount (fun d => obsRotOfBits s0 s1 s2 s3 (G.alpha.toFun d)) =
      (vertexLink complexObs ⟨0, Nat.zero_lt_one⟩).numEdges + 2 * 1 at heul
    omega
  have hcheck : ∀ b0 b1 b2 b3 : Bool,
      cycleCount (fun d => obsRotOfBits b0 b1 b2 b3 (G.alpha.toFun d)) = 4 →
      (b0 = true ∧ b1 = true ∧ b2 = false ∧ b3 = false) ∨
      (b0 = false ∧ b1 = false ∧ b2 = true ∧ b3 = true) := by decide
  have hw0 : T.edgeSign ⟨0, by decide⟩ = .pos := by
    have := T.cocycle ⟨0, by decide⟩
    simpa [faceSignProd, complexObs, Sign.mul] using this
  rcases hcheck s0 s1 s2 s3 hF with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · -- In `obsRotOfBits true true false false`, `rot 6 = 9`, corresponding to `t1 = 0, t2 = 2` on edge 0
    have hcomp := T.edge_compat ⟨0, by decide⟩ ⟨6, by decide⟩ ⟨9, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change ρ.rot.toFun ⟨6, by decide⟩ = ⟨9, by decide⟩; rw [hfun]; rfl)
    rw [hw0] at hcomp
    change ρ.rot.toFun ⟨2, by decide⟩ = ⟨0, by decide⟩ at hcomp
    rw [hfun] at hcomp
    have hval := congrArg Fin.val hcomp
    cases hval
  · -- In `obsRotOfBits false false true true`, `rot 6 = 11`, corresponding to `t1 = 0, t2 = 4` on edge 0
    have hcomp := T.edge_compat ⟨0, by decide⟩ ⟨6, by decide⟩ ⟨11, by decide⟩ ⟨0, by decide⟩ ⟨4, by decide⟩
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change ρ.rot.toFun ⟨6, by decide⟩ = ⟨11, by decide⟩; rw [hfun]; rfl)
    rw [hw0] at hcomp
    change ρ.rot.toFun ⟨4, by decide⟩ = ⟨0, by decide⟩ at hcomp
    rw [hfun] at hcomp
    have hval := congrArg Fin.val hcomp
    cases hval

private def oriRotPos : Fin 12 → Fin 12 :=
  rotOfStars4
    ⟨4, by omega⟩ ⟨6, by omega⟩ ⟨11, by omega⟩
    ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨9, by omega⟩
    ⟨5, by omega⟩ ⟨7, by omega⟩ ⟨8, by omega⟩
    ⟨1, by omega⟩ ⟨3, by omega⟩ ⟨10, by omega⟩
    false true true false

private def oriRotNeg : Fin 12 → Fin 12 :=
  rotOfStars4
    ⟨4, by omega⟩ ⟨6, by omega⟩ ⟨11, by omega⟩
    ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨9, by omega⟩
    ⟨5, by omega⟩ ⟨7, by omega⟩ ⟨8, by omega⟩
    ⟨1, by omega⟩ ⟨3, by omega⟩ ⟨10, by omega⟩
    true false false true

private def oriRotSys : PlanarRotationSystem (vertexLink complexOri ⟨0, Nat.zero_lt_one⟩) :=
  ⟨⟨⟨oriRotPos, oriRotNeg,
      fun ⟨d, _⟩ => by match d with | 0|1|2|3|4|5|6|7|8|9|10|11 => rfl,
      fun ⟨d, _⟩ => by match d with | 0|1|2|3|4|5|6|7|8|9|10|11 => rfl⟩,
    by decide,
    fun d₁ d₂ h => by
      have hdec : (List.finRange 12).all (fun a => (List.finRange 12).all (fun b =>
          !decide ((vertexLink complexOri ⟨0, Nat.zero_lt_one⟩).src a =
                   (vertexLink complexOri ⟨0, Nat.zero_lt_one⟩).src b) ||
          (List.finRange 3).any (fun k => decide (iterateN oriRotPos k.val a = b)))) = true := by
        decide
      have ha := (List.all_eq_true.mp hdec) d₁ (List.mem_finRange d₁)
      have hb := (List.all_eq_true.mp ha) d₂ (List.mem_finRange d₂)
      simp only [h, decide_true, Bool.not_true, Bool.false_or, List.any_eq_true, decide_eq_true_eq] at hb
      obtain ⟨k, _, hk⟩ := hb
      exact ⟨k.val, hk⟩⟩, by decide⟩

private theorem part4c :
    ∃ T : ThreeThickening complexOri, IsOrientableThickening T := by
  let T : ThreeThickening complexOri :=
    { vertRot := fun v => by
        have hv : v = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by have := v.isLt; simp [complexOri] at this; omega)
        subst hv; exact oriRotSys
      edgeSign := fun _ => .pos
      cocycle := by decide
      edge_compat := by
        intro e d₁ d₂ t₁ t₂ h1 h2 h3 h4 h5 h6 hrot
        have hdec : (List.finRange complexOri.numEdges).all (fun e : Fin complexOri.numEdges =>
          (List.finRange 12).all (fun d₁ : Fin 12 =>
            (List.finRange 12).all (fun t₁ : Fin 12 =>
              (List.finRange 12).all (fun t₂ : Fin 12 =>
                let d₂ := oriRotPos d₁
                !(decide (linkDartOfFin complexOri (complexOri.src e) d₁ = ⟨(linkDartOfFin complexOri (complexOri.tgt e) t₁).step, .pos⟩) &&
                  decide (linkDartOfFin complexOri (complexOri.tgt e) t₁ = ⟨(linkDartOfFin complexOri (complexOri.tgt e) t₁).step, .neg⟩) &&
                  decide ((linkDartOfFin complexOri (complexOri.tgt e) t₁).step.entry.1 = e) &&
                  decide (linkDartOfFin complexOri (complexOri.src e) d₂ = ⟨(linkDartOfFin complexOri (complexOri.tgt e) t₂).step, .pos⟩) &&
                  decide (linkDartOfFin complexOri (complexOri.tgt e) t₂ = ⟨(linkDartOfFin complexOri (complexOri.tgt e) t₂).step, .neg⟩) &&
                  decide ((linkDartOfFin complexOri (complexOri.tgt e) t₂).step.entry.1 = e)) ||
                decide (oriRotPos t₂ = t₁))))) = true := by decide
        have hrot' : oriRotPos d₁ = d₂ := hrot
        subst hrot'
        have h0 := (List.all_eq_true.mp hdec) e (List.mem_finRange e)
        have h0 := (List.all_eq_true.mp h0) d₁ (List.mem_finRange d₁)
        have h0 := (List.all_eq_true.mp h0) t₁ (List.mem_finRange t₁)
        have h0 := (List.all_eq_true.mp h0) t₂ (List.mem_finRange t₂)
        dsimp only at h0
        rw [decide_eq_true h1, decide_eq_true h2, decide_eq_true h3,
            decide_eq_true h4, decide_eq_true h5, decide_eq_true h6] at h0
        have hres : oriRotPos t₂ = t₁ := by
          simp only [Bool.and_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h0
          exact h0
        exact hres }
  exact ⟨T, ⟨fun _ => .pos, fun _ => rfl⟩⟩

private def nonOriRotOfBits (s0 s1 s2 s3 : Bool) : Fin 12 → Fin 12 :=
  rotOfStars4
    ⟨0, by omega⟩ ⟨5, by omega⟩ ⟨7, by omega⟩
    ⟨2, by omega⟩ ⟨10, by omega⟩ ⟨11, by omega⟩
    ⟨3, by omega⟩ ⟨4, by omega⟩ ⟨6, by omega⟩
    ⟨1, by omega⟩ ⟨8, by omega⟩ ⟨9, by omega⟩
    s0 s1 s2 s3

private def nonOriRotSys : PlanarRotationSystem (vertexLink complexNonOri ⟨0, Nat.zero_lt_one⟩) :=
  ⟨⟨⟨nonOriRotOfBits false true false false, nonOriRotOfBits true false true true,
      fun ⟨d, _⟩ => by match d with | 0|1|2|3|4|5|6|7|8|9|10|11 => rfl,
      fun ⟨d, _⟩ => by match d with | 0|1|2|3|4|5|6|7|8|9|10|11 => rfl⟩,
    by decide,
    fun d₁ d₂ h => by
      have hdec : (List.finRange 12).all (fun a => (List.finRange 12).all (fun b =>
          !decide ((vertexLink complexNonOri ⟨0, Nat.zero_lt_one⟩).src a =
                   (vertexLink complexNonOri ⟨0, Nat.zero_lt_one⟩).src b) ||
          (List.finRange 3).any (fun k => decide (iterateN (nonOriRotOfBits false true false false) k.val a = b)))) = true := by
        decide
      have ha := (List.all_eq_true.mp hdec) d₁ (List.mem_finRange d₁)
      have hb := (List.all_eq_true.mp ha) d₂ (List.mem_finRange d₂)
      simp only [h, decide_true, Bool.not_true, Bool.false_or, List.any_eq_true, decide_eq_true_eq] at hb
      obtain ⟨k, _, hk⟩ := hb
      exact ⟨k.val, hk⟩⟩, by decide⟩

private theorem part4d :
    Nonempty (ThreeThickening complexNonOri) ∧
    ∀ T : ThreeThickening complexNonOri, ¬ IsOrientableThickening T := by
  let G := vertexLink complexNonOri ⟨0, Nat.zero_lt_one⟩
  let T0 : ThreeThickening complexNonOri :=
    { vertRot := fun v => by
        have hv : v = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by have := v.isLt; simp [complexNonOri] at this; omega)
        subst hv; exact nonOriRotSys
      edgeSign := fun _ => .neg
      cocycle := by decide
      edge_compat := by
        intro e d₁ d₂ t₁ t₂ h1 h2 h3 h4 h5 h6 hrot
        have hdec : (List.finRange complexNonOri.numEdges).all (fun e : Fin complexNonOri.numEdges =>
          (List.finRange 12).all (fun d₁ : Fin 12 =>
            (List.finRange 12).all (fun t₁ : Fin 12 =>
              (List.finRange 12).all (fun t₂ : Fin 12 =>
                let d₂ := nonOriRotOfBits false true false false d₁
                !(decide (linkDartOfFin complexNonOri (complexNonOri.src e) d₁ = ⟨(linkDartOfFin complexNonOri (complexNonOri.tgt e) t₁).step, .pos⟩) &&
                  decide (linkDartOfFin complexNonOri (complexNonOri.tgt e) t₁ = ⟨(linkDartOfFin complexNonOri (complexNonOri.tgt e) t₁).step, .neg⟩) &&
                  decide ((linkDartOfFin complexNonOri (complexNonOri.tgt e) t₁).step.entry.1 = e) &&
                  decide (linkDartOfFin complexNonOri (complexNonOri.src e) d₂ = ⟨(linkDartOfFin complexNonOri (complexNonOri.tgt e) t₂).step, .pos⟩) &&
                  decide (linkDartOfFin complexNonOri (complexNonOri.tgt e) t₂ = ⟨(linkDartOfFin complexNonOri (complexNonOri.tgt e) t₂).step, .neg⟩) &&
                  decide ((linkDartOfFin complexNonOri (complexNonOri.tgt e) t₂).step.entry.1 = e)) ||
                decide (nonOriRotOfBits false true false false t₁ = t₂))))) = true := by decide
        have hrot' : nonOriRotOfBits false true false false d₁ = d₂ := hrot
        subst hrot'
        have h0 := (List.all_eq_true.mp hdec) e (List.mem_finRange e)
        have h0 := (List.all_eq_true.mp h0) d₁ (List.mem_finRange d₁)
        have h0 := (List.all_eq_true.mp h0) t₁ (List.mem_finRange t₁)
        have h0 := (List.all_eq_true.mp h0) t₂ (List.mem_finRange t₂)
        dsimp only at h0
        rw [decide_eq_true h1, decide_eq_true h2, decide_eq_true h3,
            decide_eq_true h4, decide_eq_true h5, decide_eq_true h6] at h0
        have hres : nonOriRotOfBits false true false false t₁ = t₂ := by
          simp only [Bool.and_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h0
          exact h0
        exact hres }
  refine ⟨⟨T0⟩, ?_⟩
  intro T ⟨ε, hε⟩
  have hw0 : T.edgeSign ⟨0, by decide⟩ = .pos := by
    rw [hε ⟨0, by decide⟩]; exact sign_mul_self _
  let ρ := T.vertRot ⟨0, Nat.zero_lt_one⟩
  have hs0 := rot_star3 ρ.toRotationSystem ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨5, by decide⟩ ⟨7, by decide⟩
    (by decide) (by decide) (by decide) (by decide)
  have hs1 := rot_star3 ρ.toRotationSystem ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨10, by decide⟩ ⟨11, by decide⟩
    (by decide) (by decide) (by decide) (by decide)
  have hs2 := rot_star3 ρ.toRotationSystem ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ ⟨6, by decide⟩
    (by decide) (by decide) (by decide) (by decide)
  have hs3 := rot_star3 ρ.toRotationSystem ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨8, by decide⟩ ⟨9, by decide⟩
    (by decide) (by decide) (by decide) (by decide)
  have hbits : ∃ s0 s1 s2 s3 : Bool, ρ.rot.toFun = nonOriRotOfBits s0 s1 s2 s3 := by
    refine ⟨decide (ρ.rot.toFun ⟨0, by decide⟩ = ⟨5, by decide⟩),
            decide (ρ.rot.toFun ⟨2, by decide⟩ = ⟨10, by decide⟩),
            decide (ρ.rot.toFun ⟨3, by decide⟩ = ⟨4, by decide⟩),
            decide (ρ.rot.toFun ⟨1, by decide⟩ = ⟨8, by decide⟩), ?_⟩
    rcases hs0 with ⟨h0a, h0b, h0c⟩ | ⟨h0a, h0b, h0c⟩ <;>
    rcases hs1 with ⟨h1a, h1b, h1c⟩ | ⟨h1a, h1b, h1c⟩ <;>
    rcases hs2 with ⟨h2a, h2b, h2c⟩ | ⟨h2a, h2b, h2c⟩ <;>
    rcases hs3 with ⟨h3a, h3b, h3c⟩ | ⟨h3a, h3b, h3c⟩ <;>
    (simp only [h0a, h1a, h2a, h3a]; apply fin12_ext <;> assumption)
  obtain ⟨s0, s1, s2, s3, hfun⟩ := hbits
  have heul := ρ.euler_planar
  have hF : cycleCount (fun d => nonOriRotOfBits s0 s1 s2 s3 (G.alpha.toFun d)) = 4 := by
    have hV : (vertexLink complexNonOri ⟨0, Nat.zero_lt_one⟩).numActiveVerts = 4 := by decide
    have hC : (vertexLink complexNonOri ⟨0, Nat.zero_lt_one⟩).numActiveComps = 1 := by decide
    have hE : (vertexLink complexNonOri ⟨0, Nat.zero_lt_one⟩).numEdges = 6 := by decide
    unfold RotationSystem.numFaces RotationSystem.facePerm FinPerm.comp at heul
    dsimp only at heul
    rw [hV, hC, hfun] at heul
    change 4 + cycleCount (fun d => nonOriRotOfBits s0 s1 s2 s3 (G.alpha.toFun d)) =
      (vertexLink complexNonOri ⟨0, Nat.zero_lt_one⟩).numEdges + 2 * 1 at heul
    omega
  have hcheck : ∀ b0 b1 b2 b3 : Bool,
      cycleCount (fun d => nonOriRotOfBits b0 b1 b2 b3 (G.alpha.toFun d)) = 4 →
      (b0 = false ∧ b1 = true ∧ b2 = false ∧ b3 = false) ∨
      (b0 = true ∧ b1 = false ∧ b2 = true ∧ b3 = true) := by decide
  rcases hcheck s0 s1 s2 s3 hF with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · -- In `nonOriRotOfBits false true false false`, `rot 0 = 7`, corresponding to `t1 = 11, t2 = 2` on edge 0
    have hcomp := T.edge_compat ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨7, by decide⟩ ⟨11, by decide⟩ ⟨2, by decide⟩
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change ρ.rot.toFun ⟨0, by decide⟩ = ⟨7, by decide⟩; rw [hfun]; rfl)
    rw [hw0] at hcomp
    change ρ.rot.toFun ⟨2, by decide⟩ = ⟨11, by decide⟩ at hcomp
    rw [hfun] at hcomp
    have hval := congrArg Fin.val hcomp
    cases hval
  · -- In `nonOriRotOfBits true false true true`, `rot 0 = 5`, corresponding to `t1 = 11, t2 = 10` on edge 0
    have hcomp := T.edge_compat ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨5, by decide⟩ ⟨11, by decide⟩ ⟨10, by decide⟩
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by change ρ.rot.toFun ⟨0, by decide⟩ = ⟨5, by decide⟩; rw [hfun]; rfl)
    rw [hw0] at hcomp
    change ρ.rot.toFun ⟨10, by decide⟩ = ⟨11, by decide⟩ at hcomp
    rw [hfun] at hcomp
    have hval := congrArg Fin.val hcomp
    cases hval

end OMA_mo_488125_Proof

theorem OMA.solution : type_of% @OMA.S_mo_488125.main :=
  ⟨OMA_mo_488125_Proof.part1,
   OMA_mo_488125_Proof.part2a,
   OMA_mo_488125_Proof.part2b,
   OMA_mo_488125_Proof.part3a,
   OMA_mo_488125_Proof.part3b,
   OMA_mo_488125_Proof.part3c,
   OMA_mo_488125_Proof.part4a,
   OMA_mo_488125_Proof.part4b,
   OMA_mo_488125_Proof.part4c,
   OMA_mo_488125_Proof.part4d⟩
