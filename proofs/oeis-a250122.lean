import OMAStatements.S_oeis_a250122

open OMA.S_oeis_a250122

namespace OMA.A250122

private abbrev V := ℤ × ℤ × Bool × Fin 3

private def o : V := (0, 0, false, 0)

private def dx (d : Fin 3) : ℤ := if d = 1 then 1 else 0
private def dy (d : Fin 3) : ℤ := if d = 2 then 1 else 0

private def cross : V → V
  | (x, y, false, d) => (x + dx d, y + dy d, true, d)
  | (x, y, true, d) => (x - dx d, y - dy d, false, d)

private def forward (d : Fin 3) : Fin 3 :=
  if d = 0 then 1 else if d = 1 then 2 else 0

private def backward (d : Fin 3) : Fin 3 :=
  if d = 0 then 2 else if d = 1 then 0 else 1

private def turn : V → V
  | (x, y, c, d) => (x, y, c, forward d)

private def unturn : V → V
  | (x, y, c, d) => (x, y, c, backward d)

private def A : Equiv.Perm V where
  toFun := cross
  invFun := cross
  left_inv := by
    rintro ⟨x, y, c, d⟩
    cases c <;> simp [cross]
  right_inv := by
    rintro ⟨x, y, c, d⟩
    cases c <;> simp [cross]

private def B : Equiv.Perm V where
  toFun := turn
  invFun := unturn
  left_inv := by
    rintro ⟨x, y, c, d⟩
    fin_cases d <;> rfl
  right_inv := by
    rintro ⟨x, y, c, d⟩
    fin_cases d <;> rfl

private theorem A_apply (v : V) : A v = cross v := rfl
private theorem B_apply (v : V) : B v = turn v := rfl
private theorem B_inv_apply (v : V) : B⁻¹ v = unturn v := rfl

private def R := A * B
private def X := A * R ^ (3 : ℕ)
private def Y := R * X * R⁻¹

private theorem A_sq : A ^ (2 : ℕ) = 1 := by
  apply Equiv.Perm.ext
  exact A.left_inv

private theorem B_cube : B ^ (3 : ℕ) = 1 := by
  apply Equiv.Perm.ext
  rintro ⟨x, y, c, d⟩
  fin_cases d <;> rfl

private theorem R_six : R ^ (6 : ℕ) = 1 := by
  apply Equiv.Perm.ext
  rintro ⟨x, y, c, d⟩
  cases c <;> fin_cases d <;>
    simp [R, pow_succ, Equiv.Perm.mul_apply, A_apply, B_apply, cross, turn,
      forward, dx, dy]

private def a := FreeGroup.of (0 : Fin 2)
private def b := FreeGroup.of (1 : Fin 2)
private def rels : Set (FreeGroup (Fin 2)) := {a ^ 2, b ^ 3, (a * b) ^ 6}
private abbrev N := Subgroup.normalClosure rels
private abbrev G := FreeGroup (Fin 2) ⧸ N
private def s : G := QuotientGroup.mk' N a
private def t : G := QuotientGroup.mk' N b
private def r : G := s * t
private def xg : G := s * r ^ (3 : ℕ)
private def yg : G := r * xg * r⁻¹

private theorem rel_one {g : FreeGroup (Fin 2)} (h : g ∈ rels) :
    QuotientGroup.mk' N g = 1 := (QuotientGroup.eq_one_iff g).2
      (Subgroup.subset_normalClosure h)

private theorem s_sq : s ^ (2 : ℕ) = 1 := by
  simpa only [s, map_pow] using rel_one (g := a ^ (2 : ℕ)) (by simp [rels])

private theorem t_cube : t ^ (3 : ℕ) = 1 := by
  simpa only [t, map_pow] using rel_one (g := b ^ (3 : ℕ)) (by simp [rels])

private theorem r_six : r ^ (6 : ℕ) = 1 := by
  simpa only [r, s, t, map_pow, map_mul] using
    rel_one (g := (a * b) ^ (6 : ℕ)) (by simp [rels])

private def freeAction : FreeGroup (Fin 2) →* Equiv.Perm V :=
  FreeGroup.lift fun j => if j = 0 then A else B

private theorem freeAction_a : freeAction a = A := by
  simp [freeAction, a]

private theorem freeAction_b : freeAction b = B := by
  simp [freeAction, b]

private theorem action_kernel : N ≤ freeAction.ker := by
  apply Subgroup.normalClosure_le_normal
  intro g hg
  change freeAction g = 1
  simp only [rels, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with h | h | h <;> rw [h] <;> simp only [map_pow]
  · rw [freeAction_a, A_sq]
  · rw [freeAction_b, B_cube]
  · rw [map_mul, freeAction_a, freeAction_b]
    exact R_six

private def action : G →* Equiv.Perm V := QuotientGroup.lift N freeAction action_kernel

private theorem action_s : action s = A :=
  (QuotientGroup.lift_mk' N action_kernel a).trans freeAction_a

private theorem action_t : action t = B :=
  (QuotientGroup.lift_mk' N action_kernel b).trans freeAction_b

private theorem action_r : action r = R := by simp [r, R, action_s, action_t]
private theorem action_x : action xg = X := by simp [xg, X, action_s, action_r]
private theorem action_y : action yg = Y := by simp [yg, Y, action_r, action_x]

private theorem s_inv : s⁻¹ = s := by
  apply inv_eq_of_mul_eq_one_right
  simpa only [pow_two] using s_sq

private theorem s_mul_r : s * r = t := by
  rw [r, ← mul_assoc, ← pow_two, s_sq, one_mul]

private theorem r_inv : r⁻¹ = r ^ (5 : ℕ) := by
  apply inv_eq_of_mul_eq_one_right
  simpa only [pow_succ'] using r_six

private theorem r_three_inv : (r ^ (3 : ℕ))⁻¹ = r ^ (3 : ℕ) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_add]
  exact r_six

private theorem conj_three : r * (r * yg * r⁻¹) * r⁻¹ = xg⁻¹ := by
  calc
    _ = r ^ (3 : ℕ) * xg * (r ^ (3 : ℕ))⁻¹ := by simp only [yg, pow_succ, pow_zero, one_mul]; group
    _ = r ^ (3 : ℕ) * s := by unfold xg; group
    _ = xg⁻¹ := by rw [xg, mul_inv_rev, s_inv, r_three_inv]

private theorem triangle : xg * yg⁻¹ * (r * yg * r⁻¹) = 1 := by
  calc
    _ = (s * r) * (s⁻¹ * r) * (s * r) := by unfold yg xg; group
    _ = t ^ (3 : ℕ) := by rw [s_inv, s_mul_r]; simp only [pow_succ, pow_zero, one_mul]
    _ = 1 := t_cube

private theorem conj_y : r * yg * r⁻¹ = yg * xg⁻¹ := by
  calc
    _ = (xg * yg⁻¹)⁻¹ * (xg * yg⁻¹ * (r * yg * r⁻¹)) := by group
    _ = _ := by rw [triangle]; group

private theorem xy_comm : Commute xg yg := by
  have h : yg * (r * yg * r⁻¹)⁻¹ * (r * (r * yg * r⁻¹) * r⁻¹) = 1 := by
    calc
      _ = r * (xg * yg⁻¹ * (r * yg * r⁻¹)) * r⁻¹ := by unfold yg; group
      _ = 1 := by rw [triangle]; group
  rw [conj_three, conj_y] at h
  change xg * yg = yg * xg
  symm
  calc
    _ = yg * (yg * xg⁻¹)⁻¹ * xg⁻¹ * (xg * yg) := by group
    _ = _ := by rw [h, one_mul]

private def K : Subgroup G where
  carrier := {g | ∃ m n : ℤ, g = xg ^ m * yg ^ n}
  one_mem' := ⟨0, 0, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨m, n, rfl⟩ ⟨p, q, rfl⟩
    refine ⟨m + p, n + q, ?_⟩
    simp only [zpow_add]
    rw [mul_assoc (xg ^ m), ← mul_assoc (yg ^ n), (xy_comm.zpow_zpow p n).eq.symm,
      mul_assoc (xg ^ p), ← mul_assoc (xg ^ m)]
  inv_mem' := by
    rintro _ ⟨m, n, rfl⟩
    refine ⟨-m, -n, ?_⟩
    simp only [zpow_neg, mul_inv_rev]
    exact (xy_comm.zpow_zpow m n).inv_inv.eq.symm

private theorem x_mem : xg ∈ K := ⟨1, 0, by simp⟩
private theorem y_mem : yg ∈ K := ⟨0, 1, by simp⟩

private theorem conj_mem {g : G} (h : g ∈ K) : r * g * r⁻¹ ∈ K := by
  rcases h with ⟨m, n, rfl⟩
  change (MulAut.conj r) (xg ^ m * yg ^ n) ∈ K
  rw [map_mul, map_zpow, map_zpow, MulAut.conj_apply, MulAut.conj_apply, conj_y]
  exact K.mul_mem (K.zpow_mem y_mem m)
    (K.zpow_mem (K.mul_mem y_mem (K.inv_mem x_mem)) n)

private theorem conj_pow_mem (k : ℕ) {g : G} (h : g ∈ K) :
    r ^ k * g * (r ^ k)⁻¹ ∈ K := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ']
    convert conj_mem ih using 1
    group

private theorem conj_inv_pow_mem (k : ℕ) {g : G} (h : g ∈ K) :
    (r ^ k)⁻¹ * g * r ^ k ∈ K := by
  have he : (r ^ k)⁻¹ = r ^ (5 * k) := by rw [← inv_pow, r_inv, ← pow_mul]
  simpa only [← he, inv_inv] using conj_pow_mem (5 * k) h

private theorem normal_mul {g h : G}
    (hg : ∃ k : ℕ, ∃ u ∈ K, g = r ^ k * u)
    (hh : ∃ k : ℕ, ∃ u ∈ K, h = r ^ k * u) :
    ∃ k : ℕ, ∃ u ∈ K, g * h = r ^ k * u := by
  rcases hg with ⟨k, u, hu, rfl⟩
  rcases hh with ⟨l, v, hv, rfl⟩
  refine ⟨k + l, ((r ^ l)⁻¹ * u * r ^ l) * v, K.mul_mem (conj_inv_pow_mem l hu) hv, ?_⟩
  rw [pow_add]
  group

private theorem normal_s : ∃ k : ℕ, ∃ u ∈ K, s = r ^ k * u := by
  refine ⟨3, xg⁻¹, K.inv_mem x_mem, ?_⟩
  rw [xg, mul_inv_rev, s_inv]
  group

private theorem normal_t : ∃ k : ℕ, ∃ u ∈ K, t = r ^ k * u := by
  rw [← s_mul_r]
  exact normal_mul normal_s ⟨1, 1, K.one_mem, by simp⟩

private theorem t_inv : t⁻¹ = t * t := by
  apply inv_eq_of_mul_eq_one_right
  simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using t_cube

private theorem normal_form (g : G) : ∃ k : Fin 6, ∃ m n : ℤ, g = r ^ k.val * (xg ^ m * yg ^ n) := by
  obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective N g
  have h : ∃ k : ℕ, ∃ u ∈ K, QuotientGroup.mk' N w = r ^ k * u := by
    induction w using FreeGroup.induction_on with
    | C1 => exact ⟨0, 1, K.one_mem, by simp⟩
    | of j =>
      fin_cases j
      · exact normal_s
      · exact normal_t
    | inv_of j _ =>
      rw [map_inv]
      fin_cases j
      · change ∃ k : ℕ, ∃ u ∈ K, s⁻¹ = r ^ k * u
        rw [s_inv]
        exact normal_s
      · change ∃ k : ℕ, ∃ u ∈ K, t⁻¹ = r ^ k * u
        rw [t_inv]
        exact normal_mul normal_t normal_t
    | mul u v hu hv =>
      rw [map_mul]
      exact normal_mul hu hv
  obtain ⟨k, u, ⟨m, n, rfl⟩, hk⟩ := h
  refine ⟨⟨k % 6, Nat.mod_lt _ (by decide)⟩, m, n, ?_⟩
  rw [hk]
  congr 1
  conv_lhs => rw [← Nat.mod_add_div k 6, pow_add, pow_mul, r_six, one_pow, mul_one]

private def shift (a b : ℤ) : Equiv.Perm V where
  toFun v := (a + v.1, b + v.2.1, v.2.2)
  invFun v := (-a + v.1, -b + v.2.1, v.2.2)
  left_inv := by
    rintro ⟨i, j, c, d⟩
    simp [← add_assoc]
  right_inv := by
    rintro ⟨i, j, c, d⟩
    simp [← add_assoc]

private theorem shift_mul (a b c d : ℤ) :
    shift a b * shift c d = shift (a + c) (b + d) := by
  apply Equiv.Perm.ext
  intro v
  simp [Equiv.Perm.mul_apply, shift, add_assoc]

private theorem A_shift (i j : ℤ) : Commute A (shift i j) := by
  apply Equiv.Perm.ext
  rintro ⟨u, v, c, d⟩
  cases c <;> simp [Equiv.Perm.mul_apply, A_apply, shift, cross, add_assoc, add_sub_assoc]

private theorem B_shift (i j : ℤ) : Commute B (shift i j) := by
  apply Equiv.Perm.ext
  rintro ⟨u, v, c, d⟩
  rfl

private theorem R_shift (i j : ℤ) : Commute R (shift i j) :=
  (A_shift i j).mul_left (B_shift i j)

private theorem X_shift (i j : ℤ) : Commute X (shift i j) :=
  (A_shift i j).mul_left ((R_shift i j).pow_left 3)

private theorem Y_shift (i j : ℤ) : Commute Y (shift i j) :=
  ((R_shift i j).mul_left (X_shift i j)).mul_left (R_shift i j).inv_left

private theorem pow_at (p : Equiv.Perm V) (a b : ℤ)
    (hc : ∀ i j, Commute p (shift i j)) (hp : p o = shift a b o) (n : ℤ) :
    (p ^ n) o = shift (n * a) (n * b) o := by
  have hi : p⁻¹ o = shift (-a) (-b) o := by
    apply p.injective
    rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply, ← Equiv.Perm.mul_apply,
      (hc _ _).eq, Equiv.Perm.mul_apply, hp, ← Equiv.Perm.mul_apply, shift_mul]
    simp [shift]
  induction n using Int.induction_on with
  | zero => simp [shift]
  | succ n ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, hp, ← Equiv.Perm.mul_apply,
      ((hc _ _).zpow_left _).eq, Equiv.Perm.mul_apply, ih, ← Equiv.Perm.mul_apply, shift_mul]
    simp [add_mul, add_comm]
  | pred n ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply, hi, ← Equiv.Perm.mul_apply,
      ((hc _ _).zpow_left _).eq, Equiv.Perm.mul_apply, ih, ← Equiv.Perm.mul_apply, shift_mul]
    simp [sub_eq_add_neg, add_mul, add_comm]

private theorem X_at (m : ℤ) : (X ^ m) o = shift m (-m) o := by
  simpa using pow_at X 1 (-1) X_shift (by decide) m

private theorem Y_at (n : ℤ) : (Y ^ n) o = shift n 0 o := by
  simpa using pow_at Y 1 0 Y_shift (by decide) n

private def code (k : Fin 6) : Bool × Fin 3 := ((R ^ k.val) o).2.2

private theorem code_inj : Function.Injective code := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

private theorem code_surj : Function.Surjective code := by
  rintro ⟨c, d⟩
  cases c <;> fin_cases d
  · exact ⟨0, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨5, rfl⟩

private def point (g : G) : V := action g o

private theorem point_form (k : Fin 6) (m n : ℤ) :
    point (r ^ k.val * (xg ^ m * yg ^ n)) =
      shift (m + n) (-m) ((R ^ k.val) o) := by
  have hxy : (X ^ m) ((Y ^ n) o) = shift (m + n) (-m) o := by
    rw [Y_at, ← Equiv.Perm.mul_apply, ((X_shift _ _).zpow_left _).eq,
      Equiv.Perm.mul_apply, X_at, ← Equiv.Perm.mul_apply, shift_mul, zero_add, add_comm n m]
  simp only [point, map_mul, map_pow, map_zpow, action_r, action_x, action_y,
    Equiv.Perm.mul_apply, hxy]
  rw [← Equiv.Perm.mul_apply, ((R_shift _ _).pow_left _).eq, Equiv.Perm.mul_apply]

private theorem point_inj : Function.Injective point := by
  intro g h he
  obtain ⟨k, m, n, rfl⟩ := normal_form g
  obtain ⟨l, p, q, rfl⟩ := normal_form h
  rw [point_form, point_form] at he
  have hs := congrArg (fun v : V => v.2.2) he
  have hk : k = l := code_inj hs
  subst l
  have h₁ := congrArg (fun v : V => v.1) he
  have h₂ := congrArg (fun v : V => v.2.1) he
  change m + n + ((R ^ k.val) o).1 = p + q + ((R ^ k.val) o).1 at h₁
  change -m + ((R ^ k.val) o).2.1 = -p + ((R ^ k.val) o).2.1 at h₂
  have hm : m = p := by omega
  have hn : n = q := by omega
  rw [hm, hn]

private theorem point_surj : Function.Surjective point := by
  rintro ⟨i, j, c, d⟩
  obtain ⟨k, hk⟩ := code_surj (c, d)
  let v := (R ^ k.val) o
  let m := v.2.1 - j
  let n := i - v.1 - m
  refine ⟨r ^ k.val * (xg ^ m * yg ^ n), ?_⟩
  rw [point_form]
  change (m + n + v.1, -m + v.2.1, v.2.2) = (i, j, c, d)
  have hi : m + n + v.1 = i := by dsimp [n]; omega
  have hj : -m + v.2.1 = j := by dsimp [m]; omega
  rw [hi, hj]
  exact congrArg (fun z : Bool × Fin 3 => (i, j, z)) hk

private def orbit (g : G) : V := point g⁻¹

private theorem orbit_inj : Function.Injective orbit := by
  intro g h e
  exact inv_injective (point_inj e)

private theorem orbit_surj : Function.Surjective orbit := by
  intro v
  obtain ⟨g, hg⟩ := point_surj v
  exact ⟨g⁻¹, by simpa [orbit] using hg⟩

private theorem orbit_one : orbit 1 = o := by simp [orbit, point]

private theorem adj_iff (u v : V) :
    truncatedTiling.Adj u v ↔ v = cross u ∨ v = turn u ∨ v = unturn u := by
  rcases u with ⟨i, j, c, d⟩
  rcases v with ⟨p, q, e, f⟩
  rw [truncatedTiling, SimpleGraph.fromRel_adj]
  cases c <;> cases e <;> fin_cases d <;> fin_cases f <;>
    simp [tilingEdge, cross, turn, unturn, forward, backward, dx, dy, Prod.mk.injEq] <;> omega

private def gen : Set G := {s, t, t⁻¹}

private theorem orbit_s (g : G) : orbit (g * s) = cross (orbit g) := by
  simp [orbit, point, mul_inv_rev, s_inv, action_s, Equiv.Perm.mul_apply, A_apply]

private theorem orbit_t (g : G) : orbit (g * t) = unturn (orbit g) := by
  simp [orbit, point, mul_inv_rev, action_t, Equiv.Perm.mul_apply, B_inv_apply]

private theorem orbit_tinv (g : G) : orbit (g * t⁻¹) = turn (orbit g) := by
  simp [orbit, point, mul_inv_rev, action_t, Equiv.Perm.mul_apply, B_apply]

private theorem adj_step (g h : G) :
    truncatedTiling.Adj (orbit g) (orbit h) ↔ ∃ z ∈ gen, g * z = h := by
  rw [adj_iff, ← orbit_s, ← orbit_t, ← orbit_tinv]
  simp only [orbit_inj.eq_iff]
  constructor
  · rintro (e | e | e)
    · exact ⟨s, by simp [gen], e.symm⟩
    · exact ⟨t⁻¹, by simp [gen], e.symm⟩
    · exact ⟨t, by simp [gen], e.symm⟩
  · rintro ⟨z, hz, he⟩
    simp only [gen, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact Or.inl he.symm
    · exact Or.inr (Or.inr he.symm)
    · exact Or.inr (Or.inl he.symm)

private theorem walk_word {u v : V} (p : truncatedTiling.Walk u v) :
    ∀ g h : G, orbit g = u → orbit h = v →
    ∃ w : List G, w.length = p.length ∧ (∀ z ∈ w, z ∈ gen) ∧ g * w.prod = h := by
  induction p with
  | nil =>
    intro g h hg hh
    refine ⟨[], rfl, by simp, ?_⟩
    simpa using orbit_inj (hg.trans hh.symm)
  | @cons u v w e p ih =>
    intro g h hg hh
    obtain ⟨j, hj⟩ := orbit_surj v
    obtain ⟨z, hz, hgj⟩ := (adj_step g j).mp (by rwa [hg, hj])
    obtain ⟨xs, hl, hxs, hp⟩ := ih j h hj hh
    refine ⟨z :: xs, by simp [hl], ?_, ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hz
      · exact hxs _ ha
    · simpa only [List.prod_cons, ← mul_assoc, hgj] using hp

private theorem word_walk (w : List G) :
    ∀ g h : G, (∀ z ∈ w, z ∈ gen) → g * w.prod = h →
      ∃ p : truncatedTiling.Walk (orbit g) (orbit h), p.length = w.length := by
  induction w with
  | nil =>
    intro g h _ he
    have hg : g = h := by simpa using he
    cases hg
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | cons z zs ih =>
    intro g h hw he
    have hz : z ∈ gen := hw _ (by simp)
    have hzs : ∀ j ∈ zs, j ∈ gen := fun j hj => hw j (List.mem_cons_of_mem _ hj)
    obtain ⟨p, hp⟩ := ih (g * z) h hzs (by simpa only [List.prod_cons, mul_assoc] using he)
    exact ⟨p.cons ((adj_step g (g * z)).mpr ⟨z, hz, rfl⟩), by simp [hp]⟩

private def walks (v : V) : Set ℕ :=
  {n | ∃ w : truncatedTiling.Walk o v, w.length = n}

private def words (g : G) : Set ℕ :=
  {n | ∃ w : List G, w.length = n ∧ (∀ z ∈ w, z ∈ gen) ∧ w.prod = g}

private theorem lengths_eq (g : G) : walks (orbit g) = words g := by
  ext n
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨w, hw, hwg, hprod⟩ := walk_word p 1 g orbit_one rfl
    exact ⟨w, hw.trans hp, hwg, by simpa using hprod⟩
  · rintro ⟨w, hw, hwg, hprod⟩
    obtain ⟨p, hp⟩ := word_walk w 1 g hwg (by simpa using hprod)
    revert p
    rw [orbit_one]
    intro p hp
    exact ⟨p, hp.trans hw⟩

private theorem word_count (n : ℕ) :
    Set.ncard {v | IsLeast (walks v) n} = Set.ncard {g | IsLeast (words g) n} := by
  symm
  apply Set.ncard_congr (fun g _ => orbit g)
  · intro g hg
    change IsLeast (walks (orbit g)) n
    rwa [lengths_eq]
  · intro g h _ _ e
    exact orbit_inj e
  · intro v hv
    obtain ⟨g, rfl⟩ := orbit_surj v
    refine ⟨g, ?_, rfl⟩
    change IsLeast (words g) n
    rwa [← lengths_eq]
private def neighbors (v : V) : List V := [cross v, turn v, unturn v]

private def key (v : V) : ℕ :=
  6 * Nat.pair (Equiv.intEquivNat v.1) (Equiv.intEquivNat v.2.1) +
    3 * v.2.2.1.toNat + v.2.2.2.val

private def mark (seen : ℕ) (v : V) : ℕ := seen ||| (1 <<< key v)

private def fresh : List V → ℕ → List V
  | [], _ => []
  | v :: vs, seen =>
    if seen.testBit (key v) then fresh vs seen
    else v :: fresh vs (mark seen v)

private def onward (prev curr : List V) : List V :=
  fresh (curr.flatMap neighbors) ((prev ++ curr).foldl mark 0)

private def shells : ℕ → List V × List V
  | 0 => ([], [o])
  | n + 1 => ((shells n).2, onward (shells n).1 (shells n).2)

private def counts : ℕ → List V → List V → List ℕ
  | 0, _, _ => []
  | n + 1, prev, curr => curr.length :: counts n curr (onward prev curr)

private def terms : List ℕ :=
  [1, 3, 4, 6, 8, 12, 14, 15, 18, 21, 22, 24, 28, 30, 30, 33, 38, 39,
    38, 42, 48, 48, 46, 51, 58, 57, 54, 60, 68, 66, 62, 69, 78, 75, 70,
    78, 88, 84, 78, 87, 98, 93, 86, 96, 108, 102, 94, 105, 118, 111,
    102, 114, 128, 120, 110, 123, 138, 129]
private def layer (n : ℕ) (v : V) : Prop := IsLeast (walks v) n

private theorem layer_zero (v : V) : layer 0 v ↔ v = o := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := h.1
    cases w with
    | nil => rfl
    | cons h w => simp at hw
  · rintro rfl
    exact ⟨⟨SimpleGraph.Walk.nil, rfl⟩, fun _ _ => Nat.zero_le _⟩

private theorem last_step {u v : V} (p : truncatedTiling.Walk u v) (n : ℕ)
    (h : p.length = n + 1) :
    ∃ z, ∃ q : truncatedTiling.Walk u z, q.length = n ∧ truncatedTiling.Adj z v := by
  induction p using SimpleGraph.Walk.concatRec with
  | Hnil => simp at h
  | Hconcat q e _ =>
    rw [SimpleGraph.Walk.length_concat, Nat.add_right_cancel_iff] at h
    exact ⟨_, q, h, e⟩

private theorem layer_step (n : ℕ) (v : V) :
    layer (n + 1) v ↔
      (∃ u, layer n u ∧ truncatedTiling.Adj u v) ∧
        ¬(∃ j, n = j + 1 ∧ layer j v) ∧ ¬layer n v := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := h.1
    obtain ⟨u, q, hq, huv⟩ := last_step p n hp
    refine ⟨⟨u, ⟨⟨q, hq⟩, ?_⟩, huv⟩, ?_, ?_⟩
    · rintro m ⟨w, hw⟩
      have hh := h.2 (show m + 1 ∈ walks v from
        ⟨w.concat huv, by simp [hw]⟩)
      omega
    · rintro ⟨j, hj, hjv⟩
      have hh := h.2 hjv.1
      omega
    · intro hn
      have hh := h.2 hn.1
      omega
  · classical
    rintro ⟨⟨u, hu, huv⟩, hprev, hcurr⟩
    obtain ⟨q, hq⟩ := hu.1
    have hex : ∃ k, k ∈ walks v := ⟨n + 1, q.concat huv, by simp [hq]⟩
    let k := Nat.find hex
    have hk : layer k v := ⟨Nat.find_spec hex, fun _ hm => Nat.find_min' hex hm⟩
    have hupper : k ≤ n + 1 := hk.2 ⟨q.concat huv, by simp [hq]⟩
    obtain ⟨p, hp⟩ := hk.1
    have hlower : n ≤ k + 1 := hu.2 ⟨p.concat huv.symm, by simp [hp]⟩
    have hne : k ≠ n := by
      rintro rfl
      exact hcurr hk
    have hne' : n ≠ k + 1 := fun e => hprev ⟨k, e, hk⟩
    have he : k = n + 1 := by omega
    simpa only [he] using hk

private theorem key_inj : Function.Injective key := by
  rintro ⟨x, y, c, d⟩ ⟨u, v, e, f⟩ he
  change 6 * Nat.pair (Equiv.intEquivNat x) (Equiv.intEquivNat y) + 3 * c.toNat + d.val =
    6 * Nat.pair (Equiv.intEquivNat u) (Equiv.intEquivNat v) + 3 * e.toNat + f.val at he
  have hd := d.isLt
  have hf := f.isLt
  have hp : Nat.pair (Equiv.intEquivNat x) (Equiv.intEquivNat y) =
      Nat.pair (Equiv.intEquivNat u) (Equiv.intEquivNat v) := by
    cases c <;> cases e <;> simp only [Bool.toNat_false, Bool.toNat_true] at he <;> omega
  obtain ⟨hx, hy⟩ := Nat.pair_eq_pair.mp hp
  have hce : c = e := by
    cases c <;> cases e <;> simp_all <;> omega
  have hdf : d = f := by
    apply Fin.ext
    rw [hce, hp] at he
    omega
  rw [Equiv.intEquivNat.injective hx, Equiv.intEquivNat.injective hy, hce, hdf]

private theorem mark_bit (seen : ℕ) (u v : V) :
    (mark seen u).testBit (key v) = (seen.testBit (key v) || decide (u = v)) := by
  rw [mark, Nat.testBit_lor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  simp only [key_inj.eq_iff]

private theorem foldl_mark (xs : List V) (seen : ℕ) (v : V) :
    (xs.foldl mark seen).testBit (key v) = true ↔ seen.testBit (key v) = true ∨ v ∈ xs := by
  induction xs generalizing seen with
  | nil => simp
  | cons u us ih =>
    rw [List.foldl_cons, ih, mark_bit, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
    simp only [eq_comm (a := u), or_assoc]

private theorem fresh_mem (xs : List V) (seen : ℕ) (v : V) :
    v ∈ fresh xs seen ↔ v ∈ xs ∧ seen.testBit (key v) = false := by
  induction xs generalizing seen with
  | nil => simp [fresh]
  | cons u us ih =>
    by_cases h : seen.testBit (key u) = true <;> by_cases he : v = u
    · subst v
      simp [fresh, h, ih]
    · simp [fresh, h, ih, he]
    · subst v
      simp [fresh, h]
    · simp [fresh, h, ih, he, mark_bit, Ne.symm he]

private theorem fresh_nodup (xs : List V) (seen : ℕ) : (fresh xs seen).Nodup := by
  induction xs generalizing seen with
  | nil => simp [fresh]
  | cons u us ih =>
    by_cases h : seen.testBit (key u) = true <;>
      simp [fresh, h, ih, fresh_mem, mark_bit]

private theorem onward_mem (prev curr : List V) (v : V) :
    v ∈ onward prev curr ↔
      (∃ u ∈ curr, truncatedTiling.Adj u v) ∧ v ∉ prev ∧ v ∉ curr := by
  simp [onward, fresh_mem, Bool.eq_false_iff, foldl_mark, neighbors, adj_iff]

private theorem shells_mem (n : ℕ) (v : V) :
    (v ∈ (shells n).1 ↔ ∃ j, n = j + 1 ∧ layer j v) ∧
    (v ∈ (shells n).2 ↔ layer n v) := by
  induction n generalizing v with
  | zero => simp [shells, layer_zero]
  | succ n ih =>
    constructor
    · simpa [shells] using (ih v).2
    · simp only [shells, onward_mem, fun u => (ih u).1, fun u => (ih u).2]
      exact (layer_step n v).symm

private theorem shells_nodup (n : ℕ) : (shells n).2.Nodup := by
  cases n
  · simp [shells]
  · apply fresh_nodup

private theorem layer_count (n : ℕ) :
    Set.ncard {v | layer n v} = (shells n).2.length := by
  have he : {v | layer n v} = ↑(shells n).2.toFinset := by
    ext v
    simpa only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset] using
      (shells_mem n v).2.symm
  rw [he, Set.ncard_coe_finset, List.toFinset_card_of_nodup (shells_nodup n)]

private theorem counts_get (len n i : ℕ) (h : i < len) :
    (counts len (shells n).1 (shells n).2)[i]? =
      some (shells (n + i)).2.length := by
  induction len generalizing n i with
  | zero => omega
  | succ len ih =>
    cases i with
    | zero => simp [counts]
    | succ i =>
      simp only [counts, List.getElem?_cons_succ]
      have he := ih (n + 1) i (by omega)
      rw [show n + 1 + i = n + (i + 1) by omega] at he
      exact he

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem counts_correct : counts 58 [] [o] = terms := by decide +kernel

private theorem term_count (i : Fin terms.length) :
    Set.ncard {v | IsLeast (walks v) i.val} = terms.get i := by
  change Set.ncard {v | layer i.val v} = terms.get i
  rw [layer_count]
  have hi : i.val < 58 := i.isLt
  have hc := counts_get 58 0 i.val hi
  rw [Nat.zero_add] at hc
  change (counts 58 [] [o])[i.val]? = some (shells i.val).2.length at hc
  rw [counts_correct] at hc
  have ht : terms[i.val]? = some (terms.get i) := by
    simp [List.get_eq_getElem, i.isLt]
  rw [ht] at hc
  exact Option.some.inj hc.symm

end OMA.A250122

theorem OMA.solution : type_of% @OMA.S_oeis_a250122.main := by
  exact ⟨OMA.A250122.word_count, OMA.A250122.term_count⟩
