import OMAStatements.S_mo_266447

open OMA.S_mo_266447

namespace OMA.S_mo_266447_Proof

/-! ### Section 1: Basic Ring, Module, and Finite Sum Lemmas -/

private theorem mod_add_zero {A : RingData} (M : ModData A) (x : M.Carrier) :
    M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

private theorem mod_add_right_neg {A : RingData} (M : ModData A) (x : M.Carrier) :
    M.add x (M.neg x) = M.zero := by
  rw [M.add_comm, M.add_left_neg]

private theorem mod_add_left_cancel {A : RingData} (M : ModData A) {a b c : M.Carrier}
    (h : M.add a b = M.add a c) : b = c := by
  have h1 := congrArg (M.add (M.neg a)) h
  rw [← M.add_assoc, ← M.add_assoc, M.add_left_neg, M.zero_add, M.zero_add] at h1
  exact h1

private theorem mod_neg_zero {A : RingData} (M : ModData A) :
    M.neg M.zero = M.zero := by
  have h := M.add_left_neg M.zero
  rw [mod_add_zero] at h
  exact h

private theorem mod_neg_add {A : RingData} (M : ModData A) (x y : M.Carrier) :
    M.neg (M.add x y) = M.add (M.neg x) (M.neg y) := by
  apply mod_add_left_cancel M (a := M.add x y)
  rw [mod_add_right_neg]
  rw [M.add_assoc, ← M.add_assoc y, M.add_comm y (M.neg x), M.add_assoc (M.neg x),
      mod_add_right_neg, mod_add_zero, mod_add_right_neg]

private theorem mod_eq_of_sub_zero {A : RingData} (M : ModData A) {x y : M.Carrier}
    (h : M.add x (M.neg y) = M.zero) : x = y := by
  have h1 := congrArg (fun t => M.add t y) h
  rw [M.add_assoc, M.add_left_neg, mod_add_zero, M.zero_add] at h1
  exact h1

private theorem mod_smul_zero {A : RingData} (M : ModData A) (a : A.Carrier) :
    M.smul a M.zero = M.zero := by
  apply mod_add_left_cancel M (a := M.smul a M.zero)
  rw [← M.smul_add, M.zero_add, mod_add_zero]

private theorem mod_zero_smul {A : RingData} (M : ModData A) (x : M.Carrier) :
    M.smul A.zero x = M.zero := by
  apply mod_add_left_cancel M (a := M.smul A.zero x)
  rw [← M.add_smul, A.zero_add, mod_add_zero]

private theorem mod_smul_neg {A : RingData} (M : ModData A) (a : A.Carrier) (x : M.Carrier) :
    M.smul a (M.neg x) = M.neg (M.smul a x) := by
  apply mod_add_left_cancel M (a := M.smul a x)
  rw [← M.smul_add, mod_add_right_neg, mod_smul_zero, mod_add_right_neg]

private theorem mod_neg_smul {A : RingData} (M : ModData A) (a : A.Carrier) (x : M.Carrier) :
    M.smul (A.neg a) x = M.neg (M.smul a x) := by
  apply mod_add_left_cancel M (a := M.smul a x)
  rw [← M.add_smul, A.add_comm, A.add_left_neg, mod_zero_smul, mod_add_right_neg]

private theorem ring_neg_mul (A : RingData) (a b : A.Carrier) :
    A.mul (A.neg a) b = A.neg (A.mul a b) :=
  mod_neg_smul (regMod A) a b

private theorem modHom_ext {A : RingData} {M N : ModData A} {f g : ModHom M N}
    (h : ∀ x, f.fn x = g.fn x) : f = g := by
  cases f; cases g; congr 1; funext x; exact h x

private theorem modHom_map_zero {A : RingData} {M N : ModData A} (f : ModHom M N) :
    f.fn M.zero = N.zero := by
  apply mod_add_left_cancel N (a := f.fn M.zero)
  rw [← f.map_add, M.zero_add, mod_add_zero]

private theorem finSum_congr {A : RingData} (M : ModData A) :
    ∀ {n : Nat} {f g : Fin n → M.Carrier}, (∀ i, f i = g i) → finSum M n f = finSum M n g
  | 0, _, _, _ => rfl
  | k + 1, _, _, h => by
    simp only [finSum]
    rw [finSum_congr M (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨k, Nat.lt_succ_self k⟩]

private theorem finSum_zero {A : RingData} (M : ModData A) :
    ∀ (n : Nat), finSum M n (fun _ => M.zero) = M.zero
  | 0 => rfl
  | k + 1 => by
    simp only [finSum]
    rw [finSum_zero M k, M.zero_add]

private theorem finSum_add {A : RingData} (M : ModData A) :
    ∀ (n : Nat) (f g : Fin n → M.Carrier),
      finSum M n (fun i => M.add (f i) (g i)) = M.add (finSum M n f) (finSum M n g)
  | 0, _, _ => (M.zero_add M.zero).symm
  | k + 1, f, g => by
    simp only [finSum]
    rw [finSum_add M k]
    rw [M.add_assoc,
        ← M.add_assoc (finSum M k (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)),
        M.add_comm (finSum M k (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (f ⟨k, Nat.lt_succ_self k⟩),
        M.add_assoc (f ⟨k, Nat.lt_succ_self k⟩), ← M.add_assoc]

private theorem finSum_neg {A : RingData} (M : ModData A) :
    ∀ (n : Nat) (f : Fin n → M.Carrier),
      finSum M n (fun i => M.neg (f i)) = M.neg (finSum M n f)
  | 0, _ => (mod_neg_zero M).symm
  | k + 1, f => by
    simp only [finSum]
    rw [finSum_neg M k, mod_neg_add]

private theorem finSum_map {A : RingData} {M N : ModData A} (φ : M.Carrier → N.Carrier)
    (hzero : φ M.zero = N.zero) (hadd : ∀ x y, φ (M.add x y) = N.add (φ x) (φ y)) :
    ∀ (n : Nat) (f : Fin n → M.Carrier),
      φ (finSum M n f) = finSum N n (fun i => φ (f i))
  | 0, _ => hzero
  | k + 1, f => by
    simp only [finSum]
    rw [hadd, finSum_map φ hzero hadd k]

private theorem finSum_smul {A : RingData} (M : ModData A) (a : A.Carrier)
    (n : Nat) (f : Fin n → M.Carrier) :
    M.smul a (finSum M n f) = finSum M n (fun i => M.smul a (f i)) :=
  finSum_map (M.smul a) (mod_smul_zero M a) (M.smul_add a) n f

private theorem finSum_smul_right {A : RingData} (M : ModData A) (x : M.Carrier)
    (n : Nat) (f : Fin n → A.Carrier) :
    M.smul (finSum (regMod A) n f) x = finSum M n (fun i => M.smul (f i) x) :=
  finSum_map (M := regMod A) (N := M) (fun a => M.smul a x) (mod_zero_smul M x) (fun a b => M.add_smul a b x) n f

private theorem finSum_restrict {R : CommRingData} (A : RAlgebra R) (M : ModData A.ring) :
    ∀ (n : Nat) (f : Fin n → M.Carrier), finSum (restrictMod A M) n f = finSum M n f
  | 0, _ => rfl
  | k + 1, f => by
    simp only [finSum]
    rw [finSum_restrict A M k]

private theorem div_lt_of_fin_mul {m n : Nat} (k : Fin (m * n)) : k.val / n < m :=
  Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.isLt (Nat.mul_comm m n))

private theorem finSum_swap {A : RingData} (M : ModData A) :
    ∀ (m n : Nat) (f : Fin m → Fin n → M.Carrier),
      finSum M m (fun i => finSum M n (fun j => f i j)) =
      finSum M n (fun j => finSum M m (fun i => f i j))
  | 0, n, _ => (finSum_zero M n).symm
  | k + 1, n, f => by
    simp only [finSum]
    rw [finSum_swap M k n, ← finSum_add M n]

private theorem finSum_append {A : RingData} (M : ModData A) :
    ∀ (m n : Nat) (f : Fin m → M.Carrier) (g : Fin n → M.Carrier),
      finSum M (m + n) (fun i => if h : i.val < m then f ⟨i.val, h⟩ else g ⟨i.val - m, by omega⟩) =
      M.add (finSum M m f) (finSum M n g)
  | m, 0, f, _ => by
    simp only [finSum, Nat.add_zero, mod_add_zero]
    apply finSum_congr M
    intro i
    rw [dif_pos i.isLt]
  | m, k + 1, f, g => by
    simp only [finSum]
    rw [← M.add_assoc, ← finSum_append M m k f (fun j => g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)]
    have h1 :
        finSum M (m + k) (fun i => if h : i.val < m then f ⟨i.val, h⟩ else g ⟨i.val - m, by omega⟩) =
        finSum M (m + k) (fun i => if h : i.val < m then f ⟨i.val, h⟩ else g ⟨i.val - m, by omega⟩) := rfl
    have hnot : ¬ (m + k < m) := by omega
    have h2 : (if h : m + k < m then f ⟨m + k, h⟩ else g ⟨(m + k) - m, by omega⟩) = g ⟨k, Nat.lt_succ_self k⟩ := by
      rw [dif_neg hnot]
      congr 1
      exact Fin.ext (by dsimp; omega)
    exact congrArg (M.add _) h2

private theorem finSum_eq_zero_of_len_zero {A : RingData} (M : ModData A) {k : Nat} (hk : k = 0)
    (f : Fin k → M.Carrier) : finSum M k f = M.zero := by
  subst hk; rfl

private theorem finSum_congr_len {A : RingData} (M : ModData A) {p q : Nat} (hpq : p = q)
    {f : Fin p → M.Carrier} {g : Fin q → M.Carrier}
    (h : ∀ (i : Fin p), f i = g ⟨i.val, hpq ▸ i.isLt⟩) :
    finSum M p f = finSum M q g := by
  subst hpq; exact finSum_congr M h

private theorem finSum_mul_flatten {A : RingData} (M : ModData A) :
    ∀ (m n : Nat) (f : Fin m → Fin n → M.Carrier),
      finSum M m (fun i => finSum M n (fun j => f i j)) =
      finSum M (m * n) (fun k =>
        if hn : 0 < n then
          f ⟨k.val / n, div_lt_of_fin_mul k⟩
            ⟨k.val % n, Nat.mod_lt k.val hn⟩
        else M.zero)
  | m, 0, f => by
    simp only [Nat.mul_zero, finSum]
    exact finSum_zero M m
  | 0, n + 1, _ =>
    (finSum_eq_zero_of_len_zero M (Nat.zero_mul (n + 1)) _).symm
  | k + 1, n + 1, f => by
    have hpos : 0 < n + 1 := Nat.zero_lt_succ n
    have hmul : (k + 1) * (n + 1) = k * (n + 1) + (n + 1) := Nat.succ_mul k (n + 1)
    change M.add
      (finSum M k (fun i => finSum M (n + 1) (fun j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j)))
      (finSum M (n + 1) (fun j => f ⟨k, Nat.lt_succ_self k⟩ j)) = _
    rw [finSum_mul_flatten M k (n + 1) (fun i j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j)]
    rw [← finSum_append M (k * (n + 1)) (n + 1)]
    apply finSum_congr_len M hmul.symm
    intro t
    dsimp only
    rw [dif_pos hpos]
    by_cases hlt : t.val < k * (n + 1)
    · rw [dif_pos hlt, dif_pos hpos]
    · rw [dif_neg hlt]
      have hdiv : t.val / (n + 1) = k := by
        have htlt : t.val < k * (n + 1) + (n + 1) := t.isLt
        have h1 : k ≤ t.val / (n + 1) := by
          rw [Nat.le_div_iff_mul_le hpos]
          omega
        have h2 : t.val / (n + 1) < k + 1 := by
          rw [Nat.div_lt_iff_lt_mul hpos]
          rw [Nat.succ_mul]
          exact htlt
        omega
      have hmod : t.val % (n + 1) = t.val - k * (n + 1) := by
        have hdm := Nat.div_add_mod t.val (n + 1)
        rw [hdiv, Nat.mul_comm (n + 1) k] at hdm
        omega
      congr 1
      · exact Fin.ext hdiv.symm
      · exact Fin.ext hmod.symm

private theorem exists_fin_choice {α : Type} :
    ∀ (n : Nat) (P : Fin n → α → Prop),
      (∀ i : Fin n, ∃ a : α, P i a) →
      ∃ f : Fin n → α, ∀ i : Fin n, P i (f i)
  | 0, _, _ => ⟨(fun i => nomatch i), (fun i => nomatch i)⟩
  | k + 1, P, h => by
    rcases exists_fin_choice k (fun i => P ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) with ⟨f0, hf0⟩
    rcases h ⟨k, Nat.lt_succ_self k⟩ with ⟨ak, hak⟩
    refine ⟨fun i => if hi : i.val < k then f0 ⟨i.val, hi⟩ else ak, fun i => ?_⟩
    dsimp only
    by_cases hi : i.val < k
    · rw [dif_pos hi]
      exact hf0 ⟨i.val, hi⟩
    · rw [dif_neg hi]
      have hik : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
      rw [hik]
      exact hak

private theorem rblinear_map_neg_left {R : CommRingData} {A : RAlgebra R}
    {N : ModData R.toRingData} (B : RBilinear A N) (x y : A.ring.Carrier) :
    B.fn (A.ring.neg x) y = N.neg (B.fn x y) := by
  apply mod_add_left_cancel N (a := B.fn x y)
  rw [← B.map_add_left, A.ring.add_comm, A.ring.add_left_neg]
  have hz : B.fn A.ring.zero y = N.zero := by
    apply mod_add_left_cancel N (a := B.fn A.ring.zero y)
    rw [← B.map_add_left, A.ring.zero_add, mod_add_zero]
  rw [hz, mod_add_right_neg]

/-! ### Section 2: Part 1 — Azumaya Implies Separable -/

private theorem proof_part1 (R : CommRingData) (A : RAlgebra R) (hAz : IsAzumaya A) :
    IsFGProjective (restrictMod A (regMod A.ring)) ∧ IsSeparable A := by
  rcases hAz with ⟨hfg, ⟨m, q, g, hsum1⟩, hsurj, hinj⟩
  refine ⟨hfg, ?_⟩
  let τ : A.ring.Carrier → R.Carrier :=
    fun z => finSum (regMod R.toRingData) m (fun j => (g j).fn (A.ring.mul z (q j)))
  have hτ_add : ∀ z1 z2, τ (A.ring.add z1 z2) = R.add (τ z1) (τ z2) := by
    intro z1 z2
    dsimp only [τ]
    change _ = (regMod R.toRingData).add _ _
    rw [← finSum_add (regMod R.toRingData) m]
    apply finSum_congr (regMod R.toRingData)
    intro j
    rw [A.ring.right_distrib, (g j).map_add]
  have hτ_smul : ∀ r z, τ (A.ring.mul (A.algMap r) z) = R.mul r (τ z) := by
    intro r z
    dsimp only [τ]
    change _ = (regMod R.toRingData).smul r _
    rw [finSum_smul (regMod R.toRingData) r m]
    apply finSum_congr (regMod R.toRingData)
    intro j
    rw [A.ring.mul_assoc]
    exact (g j).map_smul r (A.ring.mul z (q j))
  have hτ_one : τ A.ring.one = R.one := by
    dsimp only [τ]
    have hcongr : finSum (regMod R.toRingData) m (fun j => (g j).fn (A.ring.mul A.ring.one (q j))) =
        finSum (regMod R.toRingData) m (fun j => (g j).fn (q j)) :=
      finSum_congr (regMod R.toRingData) (fun j => by rw [A.ring.one_mul])
    rw [hcongr, hsum1]
  let ψ : ModHom (restrictMod A (regMod A.ring)) (restrictMod A (regMod A.ring)) := {
    fn := fun z => A.algMap (τ z)
    map_add := fun z1 z2 => by rw [hτ_add, A.map_add]
    map_smul := fun r z => by rw [hτ_smul, A.map_mul]
  }
  rcases hsurj ψ with ⟨s, u, v, hψ⟩
  refine ⟨s, u, v, ?_, ?_⟩
  · have h1 := hψ A.ring.one
    dsimp only [ψ] at h1
    rw [hτ_one, A.map_one] at h1
    have hcongr : finSum (regMod A.ring) s (fun k => A.ring.mul (u k) (v k)) =
        finSum (regMod A.ring) s (fun k => A.ring.mul (A.ring.mul (u k) A.ring.one) (v k)) :=
      finSum_congr (regMod A.ring) (fun k => by rw [A.ring.mul_one])
    rw [hcongr, h1]
  · intro N B a
    let u' : Fin (s + s) → A.ring.Carrier :=
      fun i => if h : i.val < s then A.ring.mul a (u ⟨i.val, h⟩) else A.ring.neg (u ⟨i.val - s, by omega⟩)
    let v' : Fin (s + s) → A.ring.Carrier :=
      fun i => if h : i.val < s then v ⟨i.val, h⟩ else A.ring.mul (v ⟨i.val - s, by omega⟩) a
    have hvanish : ∀ z : A.ring.Carrier,
        finSum (regMod A.ring) (s + s) (fun i => A.ring.mul (A.ring.mul (u' i) z) (v' i)) = A.ring.zero := by
      intro z
      have hsplit :
          finSum (regMod A.ring) (s + s) (fun i => A.ring.mul (A.ring.mul (u' i) z) (v' i)) =
          A.ring.add
            (finSum (regMod A.ring) s (fun k => A.ring.mul (A.ring.mul (A.ring.mul a (u k)) z) (v k)))
            (finSum (regMod A.ring) s (fun k => A.ring.mul (A.ring.mul (A.ring.neg (u k)) z) (A.ring.mul (v k) a))) := by
        change _ = (regMod A.ring).add _ _
        rw [← finSum_append (regMod A.ring) s s]
        apply finSum_congr (regMod A.ring)
        intro i
        dsimp only [u', v']
        by_cases h : i.val < s
        · rw [dif_pos h, dif_pos h, dif_pos h]
        · rw [dif_neg h, dif_neg h, dif_neg h]
      rw [hsplit]
      have hψz : finSum (regMod A.ring) s (fun k => A.ring.mul (A.ring.mul (u k) z) (v k)) = A.algMap (τ z) := hψ z
      have hL :
          finSum (regMod A.ring) s (fun k => A.ring.mul (A.ring.mul (A.ring.mul a (u k)) z) (v k)) =
          A.ring.mul a (A.algMap (τ z)) := by
        change _ = (regMod A.ring).smul a _
        rw [← hψz, finSum_smul (regMod A.ring) a s]
        apply finSum_congr (regMod A.ring)
        intro k
        dsimp only [regMod]
        rw [A.ring.mul_assoc a (u k) z, A.ring.mul_assoc a]
      have hR :
          finSum (regMod A.ring) s (fun k => A.ring.mul (A.ring.mul (A.ring.neg (u k)) z) (A.ring.mul (v k) a)) =
          A.ring.neg (A.ring.mul (A.algMap (τ z)) a) := by
        rw [← hψz]
        have hmr :
            A.ring.mul (finSum (regMod A.ring) s (fun k => A.ring.mul (A.ring.mul (u k) z) (v k))) a =
            finSum (regMod A.ring) s (fun k => A.ring.mul (A.ring.mul (A.ring.mul (u k) z) (v k)) a) :=
          finSum_smul_right (regMod A.ring) a s _
        change _ = (regMod A.ring).neg _
        rw [hmr, ← finSum_neg (regMod A.ring) s]
        apply finSum_congr (regMod A.ring)
        intro k
        dsimp only [regMod]
        rw [ring_neg_mul, ring_neg_mul, ← A.ring.mul_assoc]
      rw [hL, hR, A.map_central (τ z) a]
      exact mod_add_right_neg (regMod A.ring) _
    have hB0 := hinj (s + s) u' v' hvanish N B
    have hBsplit :
        finSum N (s + s) (fun i => B.fn (u' i) (v' i)) =
        N.add
          (finSum N s (fun k => B.fn (A.ring.mul a (u k)) (v k)))
          (N.neg (finSum N s (fun k => B.fn (u k) (A.ring.mul (v k) a)))) := by
      rw [← finSum_neg N s, ← finSum_append N s s]
      apply finSum_congr N
      intro i
      dsimp only [u', v']
      by_cases h : i.val < s
      · rw [dif_pos h, dif_pos h, dif_pos h]
      · rw [dif_neg h, dif_neg h, dif_neg h, rblinear_map_neg_left]
    rw [hBsplit] at hB0
    exact mod_eq_of_sub_zero N hB0

/-! ### Section 3: Part 2 — Preservation and Reflection of F.G. Projective Modules -/

private theorem proof_part2 (R : CommRingData) (A : RAlgebra R)
    (hfgA : IsFGProjective (restrictMod A (regMod A.ring)))
    (hsepA : IsSeparable A)
    (M : ModData A.ring) :
    IsFGProjective M ↔ IsFGProjective (restrictMod A M) := by
  constructor
  · rintro ⟨m, u, lam, hM⟩
    rcases hfgA with ⟨n, e, f, hA⟩
    by_cases hn : 0 < n
    · refine ⟨m * n,
        fun k => M.smul (e ⟨k.val % n, Nat.mod_lt k.val hn⟩)
                        (u ⟨k.val / n, div_lt_of_fin_mul k⟩),
        fun k => {
          fn := fun x => (f ⟨k.val % n, Nat.mod_lt k.val hn⟩).fn
                           ((lam ⟨k.val / n, div_lt_of_fin_mul k⟩).fn x)
          map_add := fun x y => by rw [(lam _).map_add, (f _).map_add]
          map_smul := fun r x => by
            dsimp only [restrictMod]
            rw [(lam _).map_smul]
            exact (f _).map_smul r _
        }, ?_⟩
      intro x
      have hflat := finSum_mul_flatten (restrictMod A M) m n
        (fun i j => M.smul (A.algMap ((f j).fn ((lam i).fn x))) (M.smul (e j) (u i)))
      have hcongr :
          finSum (restrictMod A M) (m * n)
            (fun k => M.smul (A.algMap ((f ⟨k.val % n, Nat.mod_lt k.val hn⟩).fn
              ((lam ⟨k.val / n, div_lt_of_fin_mul k⟩).fn x)))
              (M.smul (e ⟨k.val % n, Nat.mod_lt k.val hn⟩)
                (u ⟨k.val / n, div_lt_of_fin_mul k⟩))) =
          finSum (restrictMod A M) m
            (fun i => finSum (restrictMod A M) n
              (fun j => M.smul (A.algMap ((f j).fn ((lam i).fn x))) (M.smul (e j) (u i)))) := by
        rw [hflat]
        apply finSum_congr (restrictMod A M)
        intro k
        rw [dif_pos hn]
      rw [hcongr]
      have hinner : ∀ i : Fin m,
          finSum (restrictMod A M) n
            (fun j => M.smul (A.algMap ((f j).fn ((lam i).fn x))) (M.smul (e j) (u i))) =
          M.smul ((lam i).fn x) (u i) := by
        intro i
        have hstep :
            finSum (restrictMod A M) n
              (fun j => M.smul (A.algMap ((f j).fn ((lam i).fn x))) (M.smul (e j) (u i))) =
            finSum M n
              (fun j => M.smul (A.ring.mul (A.algMap ((f j).fn ((lam i).fn x))) (e j)) (u i)) := by
          rw [finSum_restrict]
          exact finSum_congr M (fun j => (M.mul_smul _ _ _).symm)
        rw [hstep, ← finSum_smul_right M (u i) n, ← finSum_restrict A (regMod A.ring), hA ((lam i).fn x)]
      have houter :
          finSum (restrictMod A M) m
            (fun i => finSum (restrictMod A M) n
              (fun j => M.smul (A.algMap ((f j).fn ((lam i).fn x))) (M.smul (e j) (u i)))) =
          finSum M m (fun i => M.smul ((lam i).fn x) (u i)) := by
        rw [finSum_restrict]
        exact finSum_congr M hinner
      rw [houter, hM x]
    · have hn0 : n = 0 := by omega
      subst hn0
      refine ⟨0, (fun i => nomatch i), (fun i => nomatch i), fun x => ?_⟩
      have h10 : A.ring.one = A.ring.zero := (hA A.ring.one).symm
      calc
        finSum (restrictMod A M) 0 _ = M.zero := rfl
        _ = M.smul A.ring.zero x := (mod_zero_smul M x).symm
        _ = M.smul A.ring.one x := by rw [← h10]
        _ = x := M.one_smul x
  · rintro ⟨m, u, lam, hM⟩
    rcases hsepA with ⟨r, x, y, hxy, hsep⟩
    refine ⟨m, u, fun j => {
      fn := fun z => finSum (regMod A.ring) r
        (fun k => A.ring.mul (A.algMap ((lam j).fn (M.smul (y k) z))) (x k))
      map_add := fun z1 z2 => by
        rw [← finSum_add (regMod A.ring) r]
        apply finSum_congr (regMod A.ring)
        intro k
        dsimp only [regMod]
        rw [M.smul_add, (lam j).map_add, A.map_add, A.ring.right_distrib]
      map_smul := fun a z => by
        rw [finSum_smul (regMod A.ring) a r]
        let B : RBilinear A (restrictMod A (regMod A.ring)) := {
          fn := fun p q => A.ring.mul (A.algMap ((lam j).fn (M.smul q z))) p
          map_add_left := fun p1 p2 q => A.ring.left_distrib _ p1 p2
          map_add_right := fun p q1 q2 => by
            rw [M.add_smul, (lam j).map_add, A.map_add, A.ring.right_distrib]
          map_smul_left := fun s p q => by
            dsimp only [restrictMod, regMod]
            rw [← A.ring.mul_assoc, ← A.map_central s, A.ring.mul_assoc]
          map_smul_right := fun s p q => by
            dsimp only [restrictMod, regMod]
            rw [M.mul_smul]
            have hs := (lam j).map_smul s (M.smul q z)
            dsimp only [restrictMod, regMod] at hs
            rw [hs, A.map_mul, A.ring.mul_assoc]
        }
        have hs := hsep (restrictMod A (regMod A.ring)) B a
        rw [finSum_restrict, finSum_restrict] at hs
        dsimp only [B] at hs
        have hLHS :
            finSum (regMod A.ring) r
              (fun k => A.ring.mul (A.algMap ((lam j).fn (M.smul (y k) (M.smul a z)))) (x k)) =
            finSum (regMod A.ring) r
              (fun k => A.ring.mul (A.algMap ((lam j).fn (M.smul (A.ring.mul (y k) a) z))) (x k)) :=
          finSum_congr (regMod A.ring) (fun k => by rw [M.mul_smul])
        have hRHS :
            finSum (regMod A.ring) r
              (fun k => A.ring.mul a (A.ring.mul (A.algMap ((lam j).fn (M.smul (y k) z))) (x k))) =
            finSum (regMod A.ring) r
              (fun k => A.ring.mul (A.algMap ((lam j).fn (M.smul (y k) z))) (A.ring.mul a (x k))) :=
          finSum_congr (regMod A.ring) (fun k => by
            rw [← A.ring.mul_assoc, ← A.map_central, A.ring.mul_assoc])
        rw [hLHS, hRHS, hs]
    }, ?_⟩
    intro z
    have hstep1 :
        finSum M m (fun j =>
          M.smul (finSum (regMod A.ring) r (fun k => A.ring.mul (A.algMap ((lam j).fn (M.smul (y k) z))) (x k))) (u j)) =
        finSum M m (fun j =>
          finSum M r (fun k =>
            M.smul (x k) (M.smul (A.algMap ((lam j).fn (M.smul (y k) z))) (u j)))) := by
      apply finSum_congr M
      intro j
      rw [finSum_smul_right M (u j) r]
      apply finSum_congr M
      intro k
      rw [A.map_central, M.mul_smul]
    rw [hstep1, finSum_swap M m r]
    have hstep2 :
        finSum M r (fun k =>
          finSum M m (fun j => M.smul (x k) (M.smul (A.algMap ((lam j).fn (M.smul (y k) z))) (u j)))) =
        finSum M r (fun k => M.smul (A.ring.mul (x k) (y k)) z) := by
      apply finSum_congr M
      intro k
      rw [← finSum_smul M (x k) m, ← finSum_restrict A M, hM (M.smul (y k) z), M.mul_smul]
    rw [hstep2, ← finSum_smul_right M z r, hxy, M.one_smul]

/-! ### Section 4: Part 3 — Exactness, Retract `M → Hom_R(A, π_* M) → M`, and Bounded F.G. Projectives -/

private theorem cast_smul_hom {A : RingData} {M : ChainComplex A} {p q : Int} (h : p = q)
    (a : A.Carrier) (x : (M.obj p).Carrier) :
    cast (congrArg (fun k => (M.obj k).Carrier) h) ((M.obj p).smul a x) =
    (M.obj q).smul a (cast (congrArg (fun k => (M.obj k).Carrier) h) x) := by
  subst h; rfl

private theorem cast_finSum_hom {A : RingData} {M : ChainComplex A} {p q : Int} (h : p = q)
    (n : Nat) (f : Fin n → (M.obj p).Carrier) :
    cast (congrArg (fun k => (M.obj k).Carrier) h) (finSum (M.obj p) n f) =
    finSum (M.obj q) n (fun i => cast (congrArg (fun k => (M.obj k).Carrier) h) (f i)) := by
  subst h; rfl

private theorem homMod_fgProj {R : CommRingData} (A : RAlgebra R)
    (hfgA : IsFGProjective (restrictMod A (regMod A.ring)))
    (hsepA : IsSeparable A)
    (Q : ModData R.toRingData) (hQ : IsFGProjective Q) :
    IsFGProjective (homMod A Q) := by
  rw [proof_part2 R A hfgA hsepA (homMod A Q)]
  rcases hfgA with ⟨n, e, f, hA⟩
  rcases hQ with ⟨m, u, lam, hQdb⟩
  by_cases hn : 0 < n
  · let U : Fin (m * n) → (homMod A Q).Carrier := fun k => {
      fn := fun a => Q.smul ((f ⟨k.val % n, Nat.mod_lt k.val hn⟩).fn a)
                            (u ⟨k.val / n, div_lt_of_fin_mul k⟩)
      map_add := fun a1 a2 => by rw [(f _).map_add, Q.add_smul]
      map_smul := fun r a => by rw [(f _).map_smul, Q.mul_smul]
    }
    let Lam : Fin (m * n) → ModHom (restrictMod A (homMod A Q)) (regMod R.toRingData) := fun k => {
      fn := fun φ => (lam ⟨k.val / n, div_lt_of_fin_mul k⟩).fn
                       (φ.fn (e ⟨k.val % n, Nat.mod_lt k.val hn⟩))
      map_add := fun φ ψ => (lam _).map_add _ _
      map_smul := fun r φ => by
        change (lam _).fn (φ.fn (A.ring.mul (e _) (A.algMap r))) =
               R.mul r ((lam _).fn (φ.fn (e _)))
        rw [← A.map_central, φ.map_smul, (lam _).map_smul]
    }
    refine ⟨m * n, U, Lam, ?_⟩
    intro φ
    apply modHom_ext
    intro a
    have heval : ∀ (t : Nat) (F : Fin t → (homMod A Q).Carrier),
        (finSum (restrictMod A (homMod A Q)) t F).fn a =
        finSum Q t (fun i => (F i).fn a) :=
      finSum_map (M := restrictMod A (homMod A Q)) (N := Q)
        (fun ψ => ψ.fn a) rfl (fun _ _ => rfl)
    rw [heval]
    have hterm : ∀ k : Fin (m * n),
        ((restrictMod A (homMod A Q)).smul ((Lam k).fn φ) (U k)).fn a =
        Q.smul ((f ⟨k.val % n, Nat.mod_lt k.val hn⟩).fn a)
          (Q.smul ((lam ⟨k.val / n, div_lt_of_fin_mul k⟩).fn
            (φ.fn (e ⟨k.val % n, Nat.mod_lt k.val hn⟩)))
            (u ⟨k.val / n, div_lt_of_fin_mul k⟩)) := by
      intro k
      change Q.smul ((f _).fn (A.ring.mul a (A.algMap _))) (u _) = _
      rw [← A.map_central, (f _).map_smul, ← Q.mul_smul, R.mul_comm, Q.mul_smul]
    rw [finSum_congr Q hterm]
    have hflat := finSum_mul_flatten Q m n
      (fun i j => Q.smul ((f j).fn a) (Q.smul ((lam i).fn (φ.fn (e j))) (u i)))
    have hcongr :
        finSum Q (m * n)
          (fun k => Q.smul ((f ⟨k.val % n, Nat.mod_lt k.val hn⟩).fn a)
            (Q.smul ((lam ⟨k.val / n, div_lt_of_fin_mul k⟩).fn
              (φ.fn (e ⟨k.val % n, Nat.mod_lt k.val hn⟩)))
              (u ⟨k.val / n, div_lt_of_fin_mul k⟩))) =
        finSum Q m (fun i => finSum Q n (fun j => Q.smul ((f j).fn a) (Q.smul ((lam i).fn (φ.fn (e j))) (u i)))) := by
      rw [hflat]
      apply finSum_congr Q
      intro k
      rw [dif_pos hn]
    rw [hcongr, finSum_swap Q m n]
    have hinner : ∀ j : Fin n,
        finSum Q m (fun i => Q.smul ((f j).fn a) (Q.smul ((lam i).fn (φ.fn (e j))) (u i))) =
        φ.fn (A.ring.mul (A.algMap ((f j).fn a)) (e j)) := by
      intro j
      rw [← finSum_smul Q ((f j).fn a) m, hQdb (φ.fn (e j)), ← φ.map_smul]
    rw [finSum_congr Q hinner]
    rw [← finSum_map (M := restrictMod A (regMod A.ring)) (N := Q) φ.fn (modHom_map_zero φ) φ.map_add n,
        hA a]
  · have hn0 : n = 0 := by omega
    subst hn0
    refine ⟨0, (fun i => nomatch i), (fun i => nomatch i), fun φ => ?_⟩
    apply modHom_ext
    intro a
    change Q.zero = φ.fn a
    have ha0 : a = A.ring.zero := (hA a).symm
    rw [ha0, modHom_map_zero φ]

private def etaChainMap {R : CommRingData} (A : RAlgebra R) (M : ChainComplex A.ring) :
    ChainMap M (homComplex A (restrictComplex A M)) where
  f := fun n => {
    fn := fun x => {
      fn := fun b => (M.obj n).smul b x
      map_add := fun b1 b2 => (M.obj n).add_smul b1 b2 x
      map_smul := fun r b => (M.obj n).mul_smul (A.algMap r) b x
    }
    map_add := fun x y => modHom_ext fun b => (M.obj n).smul_add b x y
    map_smul := fun a x => modHom_ext fun b => ((M.obj n).mul_smul b a x).symm
  }
  comm := fun n x => modHom_ext fun b => (M.d n).map_smul b x

private def rhoChainMap {R : CommRingData} (A : RAlgebra R)
    {r : Nat} (x y : Fin r → A.ring.Carrier)
    (hsep : ∀ (N : ModData R.toRingData) (B : RBilinear A N) (a : A.ring.Carrier),
      finSum N r (fun k => B.fn (A.ring.mul a (x k)) (y k)) =
      finSum N r (fun k => B.fn (x k) (A.ring.mul (y k) a)))
    (M : ChainComplex A.ring) :
    ChainMap (homComplex A (restrictComplex A M)) M where
  f := fun n => {
    fn := fun φ => finSum (M.obj n) r (fun k => (M.obj n).smul (x k) (φ.fn (y k)))
    map_add := fun φ ψ => by
      rw [← finSum_add (M.obj n) r]
      apply finSum_congr (M.obj n)
      intro k
      exact (M.obj n).smul_add (x k) (φ.fn (y k)) (ψ.fn (y k))
    map_smul := fun a φ => by
      let B : RBilinear A (restrictMod A (M.obj n)) := {
        fn := fun p q => (M.obj n).smul p (φ.fn q)
        map_add_left := fun p1 p2 q => (M.obj n).add_smul p1 p2 (φ.fn q)
        map_add_right := fun p q1 q2 => by
          change (M.obj n).smul p (φ.fn ((restrictMod A (regMod A.ring)).add q1 q2)) = _
          rw [φ.map_add]
          exact (M.obj n).smul_add p (φ.fn q1) (φ.fn q2)
        map_smul_left := fun s p q => (M.obj n).mul_smul (A.algMap s) p (φ.fn q)
        map_smul_right := fun s p q => by
          have hφ := φ.map_smul s q
          change (M.obj n).smul p (φ.fn (A.ring.mul (A.algMap s) q)) =
                 (M.obj n).smul (A.algMap s) ((M.obj n).smul p (φ.fn q))
          dsimp only [restrictComplex, restrictMod, regMod] at hφ
          rw [hφ, ← (M.obj n).mul_smul, ← A.map_central, (M.obj n).mul_smul]
      }
      have hs := hsep (restrictMod A (M.obj n)) B a
      dsimp only [B] at hs
      rw [finSum_restrict, finSum_restrict] at hs
      rw [finSum_smul (M.obj n) a r]
      change finSum (M.obj n) r (fun k => (M.obj n).smul (x k) (φ.fn (A.ring.mul (y k) a))) = _
      rw [← hs]
      apply finSum_congr (M.obj n)
      intro k
      exact (M.obj n).mul_smul a (x k) (φ.fn (y k))
  }
  comm := fun n φ => by
    change (M.d n).fn (finSum (M.obj n) r (fun k => (M.obj n).smul (x k) (φ.fn (y k)))) =
           finSum (M.obj (n - 1)) r (fun k => (M.obj (n - 1)).smul (x k) ((M.d n).fn (φ.fn (y k))))
    rw [finSum_map (M.d n).fn (modHom_map_zero (M.d n)) (M.d n).map_add r]
    apply finSum_congr (M.obj (n - 1))
    intro k
    exact (M.d n).map_smul (x k) (φ.fn (y k))

private theorem cast_homMod_apply {R : CommRingData} (A : RAlgebra R)
    {N : ChainComplex R.toRingData} {p q : Int} (h : p = q)
    (ξ : ((homComplex A N).obj p).Carrier) (a : A.ring.Carrier) :
    (cast (congrArg (fun k => ((homComplex A N).obj k).Carrier) h) ξ).fn a =
    cast (congrArg (fun k => (N.obj k).Carrier) h) (ξ.fn a) := by
  subst h; rfl

private theorem homChainMap_quasiIso {R : CommRingData} (A : RAlgebra R)
    (hfgA : IsFGProjective (restrictMod A (regMod A.ring)))
    (Q N : ChainComplex R.toRingData) (g : ChainMap Q N) (hg : IsQuasiIso g) :
    IsQuasiIso (homChainMap A g) := by
  rcases hfgA with ⟨d, e, f, hA⟩
  intro n
  rcases hg n with ⟨hsurj, hinj⟩
  constructor
  · intro ψ hψ
    have hcyc : ∀ j : Fin d, (N.d n).fn (ψ.fn (e j)) = (N.obj (n - 1)).zero := by
      intro j
      have hj := congrArg (fun (ξ : ModHom (restrictMod A (regMod A.ring)) (N.obj (n - 1))) => ξ.fn (e j)) hψ
      exact hj
    have hex : ∀ j : Fin d, ∃ p : (Q.obj n).Carrier × (N.obj (n + 1)).Carrier,
        (Q.d n).fn p.1 = (Q.obj (n - 1)).zero ∧
        (N.obj n).add ((g.f n).fn p.1) ((N.obj n).neg (ψ.fn (e j))) =
          cast (by rw [Int.add_sub_cancel]) ((N.d (n + 1)).fn p.2) := by
      intro j
      rcases hsurj (ψ.fn (e j)) (hcyc j) with ⟨xj, bj, hxj, hbj⟩
      exact ⟨(xj, bj), hxj, hbj⟩
    rcases exists_fin_choice d _ hex with ⟨p, hp⟩
    let φ : ((homComplex A Q).obj n).Carrier := {
      fn := fun a => finSum (Q.obj n) d (fun j => (Q.obj n).smul ((f j).fn a) (p j).1)
      map_add := fun a1 a2 => by
        rw [← finSum_add (Q.obj n) d]
        apply finSum_congr (Q.obj n)
        intro j
        rw [(f j).map_add, (Q.obj n).add_smul]
      map_smul := fun r a => by
        rw [finSum_smul (Q.obj n) r d]
        apply finSum_congr (Q.obj n)
        intro j
        rw [(f j).map_smul, (Q.obj n).mul_smul]
    }
    let β : ((homComplex A N).obj (n + 1)).Carrier := {
      fn := fun a => finSum (N.obj (n + 1)) d (fun j => (N.obj (n + 1)).smul ((f j).fn a) (p j).2)
      map_add := fun a1 a2 => by
        rw [← finSum_add (N.obj (n + 1)) d]
        apply finSum_congr (N.obj (n + 1))
        intro j
        rw [(f j).map_add, (N.obj (n + 1)).add_smul]
      map_smul := fun r a => by
        rw [finSum_smul (N.obj (n + 1)) r d]
        apply finSum_congr (N.obj (n + 1))
        intro j
        rw [(f j).map_smul, (N.obj (n + 1)).mul_smul]
    }
    refine ⟨φ, β, ?_, ?_⟩
    · apply modHom_ext
      intro a
      change (Q.d n).fn (finSum (Q.obj n) d (fun j => (Q.obj n).smul ((f j).fn a) (p j).1)) =
             (Q.obj (n - 1)).zero
      rw [finSum_map (Q.d n).fn (modHom_map_zero (Q.d n)) (Q.d n).map_add d]
      rw [finSum_congr (Q.obj (n - 1)) (g := fun _ => (Q.obj (n - 1)).zero), finSum_zero]
      intro j
      rw [(Q.d n).map_smul, (hp j).1, mod_smul_zero]
    · apply modHom_ext
      intro a
      change (N.obj n).add ((g.f n).fn (φ.fn a)) ((N.obj n).neg (ψ.fn a)) =
             (cast (congrArg (fun k => ((homComplex A N).obj k).Carrier) (Int.add_sub_cancel n 1))
               (((homComplex A N).d (n + 1)).fn β)).fn a
      rw [cast_homMod_apply A (Int.add_sub_cancel n 1)]
      change (N.obj n).add
               ((g.f n).fn (finSum (Q.obj n) d (fun j => (Q.obj n).smul ((f j).fn a) (p j).1)))
               ((N.obj n).neg (ψ.fn a)) =
             cast (by rw [Int.add_sub_cancel])
               ((N.d (n + 1)).fn (finSum (N.obj (n + 1)) d (fun j => (N.obj (n + 1)).smul ((f j).fn a) (p j).2)))
      have hψa : ψ.fn a = finSum (N.obj n) d (fun j => (N.obj n).smul ((f j).fn a) (ψ.fn (e j))) := by
        calc
          ψ.fn a = ψ.fn (finSum (restrictMod A (regMod A.ring)) d
                   (fun j => A.ring.mul (A.algMap ((f j).fn a)) (e j))) := by rw [hA a]
          _ = finSum (N.obj n) d (fun j => ψ.fn (A.ring.mul (A.algMap ((f j).fn a)) (e j))) :=
              finSum_map ψ.fn (modHom_map_zero ψ) ψ.map_add d _
          _ = finSum (N.obj n) d (fun j => (N.obj n).smul ((f j).fn a) (ψ.fn (e j))) :=
              finSum_congr (N.obj n) (fun j => ψ.map_smul ((f j).fn a) (e j))
      rw [finSum_map (g.f n).fn (modHom_map_zero (g.f n)) (g.f n).map_add d,
          hψa, ← finSum_neg (N.obj n) d, ← finSum_add (N.obj n) d]
      rw [finSum_map (N.d (n + 1)).fn (modHom_map_zero (N.d (n + 1))) (N.d (n + 1)).map_add d,
          cast_finSum_hom (Int.add_sub_cancel n 1) d]
      apply finSum_congr (N.obj n)
      intro j
      rw [(g.f n).map_smul, ← mod_smul_neg, ← (N.obj n).smul_add, (hp j).2,
          (N.d (n + 1)).map_smul, cast_smul_hom (Int.add_sub_cancel n 1)]
  · intro φ β hφ hβ
    have hcyc : ∀ j : Fin d, (Q.d n).fn (φ.fn (e j)) = (Q.obj (n - 1)).zero := by
      intro j
      exact congrArg (fun (ξ : ModHom (restrictMod A (regMod A.ring)) (Q.obj (n - 1))) => ξ.fn (e j)) hφ
    have hbd : ∀ j : Fin d,
        (g.f n).fn (φ.fn (e j)) = cast (by rw [Int.add_sub_cancel]) ((N.d (n + 1)).fn (β.fn (e j))) := by
      intro j
      have hj := congrArg (fun (ξ : ((homComplex A N).obj n).Carrier) => ξ.fn (e j)) hβ
      rw [cast_homMod_apply A (Int.add_sub_cancel n 1)] at hj
      exact hj
    have hex : ∀ j : Fin d, ∃ cj : (Q.obj (n + 1)).Carrier,
        φ.fn (e j) = cast (by rw [Int.add_sub_cancel]) ((Q.d (n + 1)).fn cj) :=
      fun j => hinj (φ.fn (e j)) (β.fn (e j)) (hcyc j) (hbd j)
    rcases exists_fin_choice d _ hex with ⟨c, hc⟩
    let γ : ((homComplex A Q).obj (n + 1)).Carrier := {
      fn := fun a => finSum (Q.obj (n + 1)) d (fun j => (Q.obj (n + 1)).smul ((f j).fn a) (c j))
      map_add := fun a1 a2 => by
        rw [← finSum_add (Q.obj (n + 1)) d]
        apply finSum_congr (Q.obj (n + 1))
        intro j
        rw [(f j).map_add, (Q.obj (n + 1)).add_smul]
      map_smul := fun r a => by
        rw [finSum_smul (Q.obj (n + 1)) r d]
        apply finSum_congr (Q.obj (n + 1))
        intro j
        rw [(f j).map_smul, (Q.obj (n + 1)).mul_smul]
    }
    refine ⟨γ, ?_⟩
    apply modHom_ext
    intro a
    rw [cast_homMod_apply A (Int.add_sub_cancel n 1)]
    change φ.fn a =
           cast (by rw [Int.add_sub_cancel])
             ((Q.d (n + 1)).fn (finSum (Q.obj (n + 1)) d (fun j => (Q.obj (n + 1)).smul ((f j).fn a) (c j))))
    have hφa : φ.fn a = finSum (Q.obj n) d (fun j => (Q.obj n).smul ((f j).fn a) (φ.fn (e j))) := by
      calc
        φ.fn a = φ.fn (finSum (restrictMod A (regMod A.ring)) d
                 (fun j => A.ring.mul (A.algMap ((f j).fn a)) (e j))) := by rw [hA a]
        _ = finSum (Q.obj n) d (fun j => φ.fn (A.ring.mul (A.algMap ((f j).fn a)) (e j))) :=
            finSum_map φ.fn (modHom_map_zero φ) φ.map_add d _
        _ = finSum (Q.obj n) d (fun j => (Q.obj n).smul ((f j).fn a) (φ.fn (e j))) :=
            finSum_congr (Q.obj n) (fun j => φ.map_smul ((f j).fn a) (e j))
    rw [hφa, finSum_map (Q.d (n + 1)).fn (modHom_map_zero (Q.d (n + 1))) (Q.d (n + 1)).map_add d,
        cast_finSum_hom (Int.add_sub_cancel n 1) d]
    apply finSum_congr (Q.obj n)
    intro j
    rw [hc j, (Q.d (n + 1)).map_smul, cast_smul_hom (Int.add_sub_cancel n 1)]

private theorem proof_part3 (R : CommRingData) (A : RAlgebra R)
    (hfgA : IsFGProjective (restrictMod A (regMod A.ring)))
    (hsepA : IsSeparable A) :
    (∀ (M N : ChainComplex A.ring) (f : ChainMap M N),
      IsQuasiIso f ↔ IsQuasiIso (restrictChainMap A f)) ∧
    (∀ (P : ChainComplex A.ring),
      IsBoundedFGProj P ↔ IsBoundedFGProj (restrictComplex A P)) ∧
    (∀ (M : ChainComplex A.ring),
      ∃ (η : ChainMap M (homComplex A (restrictComplex A M)))
        (ρ : ChainMap (homComplex A (restrictComplex A M)) M),
        ∀ (n : Int) (x : (M.obj n).Carrier), (ρ.f n).fn ((η.f n).fn x) = x) ∧
    (∀ (Q N : ChainComplex R.toRingData) (g : ChainMap Q N),
      IsQuasiIso g → IsQuasiIso (homChainMap A g)) ∧
    (∀ (Q : ChainComplex R.toRingData),
      IsBoundedFGProj Q → IsBoundedFGProj (homComplex A Q)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro M N f
    exact Iff.rfl
  · intro P
    constructor
    · rintro ⟨hbnd, hproj⟩
      exact ⟨hbnd, fun n => (proof_part2 R A hfgA hsepA (P.obj n)).mp (hproj n)⟩
    · rintro ⟨hbnd, hproj⟩
      exact ⟨hbnd, fun n => (proof_part2 R A hfgA hsepA (P.obj n)).mpr (hproj n)⟩
  · intro M
    rcases hsepA with ⟨r, x, y, hxy, hsep⟩
    refine ⟨etaChainMap A M, rhoChainMap A x y hsep M, fun n z => ?_⟩
    change finSum (M.obj n) r (fun k => (M.obj n).smul (x k) ((M.obj n).smul (y k) z)) = z
    have hcongr :
        finSum (M.obj n) r (fun k => (M.obj n).smul (x k) ((M.obj n).smul (y k) z)) =
        finSum (M.obj n) r (fun k => (M.obj n).smul (A.ring.mul (x k) (y k)) z) :=
      finSum_congr (M.obj n) (fun k => ((M.obj n).mul_smul (x k) (y k) z).symm)
    rw [hcongr, ← finSum_smul_right (M.obj n) z r, hxy, (M.obj n).one_smul]
  · intro Q N g hg
    exact homChainMap_quasiIso A hfgA Q N g hg
  · intro Q hQ
    rcases hQ with ⟨⟨a, b, hbnd⟩, hproj⟩
    refine ⟨⟨a, b, fun n hn φ => ?_⟩, fun n => homMod_fgProj A hfgA hsepA (Q.obj n) (hproj n)⟩
    apply modHom_ext
    intro c
    exact hbnd n hn (φ.fn c)

/-! ### Section 5: Part 4 — Preservation and Reflection of Compact Objects in `K(Mod)` -/

private def concatLists {I : Type} : (d : Nat) → (Fin d → List I) → List I
  | 0, _ => []
  | k + 1, L => concatLists k (fun j => L ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) ++ L ⟨k, Nat.lt_succ_self k⟩

private theorem not_mem_concatLists {I : Type} :
    ∀ (d : Nat) (L : Fin d → List I) (i : I),
      i ∉ concatLists d L → ∀ j : Fin d, i ∉ L j
  | 0, _, _, _, j => nomatch j
  | k + 1, L, i, hi, j => by
    simp only [concatLists] at hi
    by_cases hjk : j.val < k
    · exact not_mem_concatLists k (fun t => L ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩) i
        (fun h => hi (List.mem_append_left _ h)) ⟨j.val, hjk⟩
    · have hj : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := j.isLt; dsimp; omega)
      rw [hj]
      exact fun h => hi (List.mem_append_right _ h)

private theorem directSum_finSum_val {A : RingData} {I : Type} (F : I → ModData A)
    (i : I) (r : Nat) (v : Fin r → (directSumMod I F).Carrier) :
    (finSum (directSumMod I F) r v).val i = finSum (F i) r (fun k => (v k).val i) :=
  finSum_map (M := directSumMod I F) (N := F i) (fun u => u.val i) rfl (fun _ _ => rfl) r v

private theorem proof_part4 (R : CommRingData) (A : RAlgebra R)
    (hfgA : IsFGProjective (restrictMod A (regMod A.ring)))
    (hsepA : IsSeparable A)
    (M : ChainComplex A.ring) :
    IsCompactInK M ↔ IsCompactInK (restrictComplex A M) := by
  constructor
  · -- M compact in K(A) → π_* M compact in K(R)
    intro hM I L g
    rcases hfgA with ⟨d, e, f, hA⟩
    -- Build Ψ : homComplex A (directSumComplex I L) → directSumComplex I (fun i => homComplex A (L i))
    let Ψ : ChainMap (homComplex A (directSumComplex I L))
                     (directSumComplex I (fun i => homComplex A (L i))) := {
      f := fun n => {
        fn := fun φ =>
          ⟨fun i => {
            fn := fun b => (φ.fn b).val i
            map_add := fun b1 b2 => by rw [φ.map_add]; rfl
            map_smul := fun r b => by rw [φ.map_smul]; rfl
          }, by
            have hex : ∀ j : Fin d, ∃ Sj : List I, ∀ i : I, i ∉ Sj → (φ.fn (e j)).val i = ((L i).obj n).zero :=
              fun j => (φ.fn (e j)).property
            rcases exists_fin_choice d _ hex with ⟨S, hS⟩
            refine ⟨concatLists d S, fun i hi => ?_⟩
            apply modHom_ext
            intro b
            have hbi : (φ.fn b).val i =
                finSum ((L i).obj n) d (fun j => ((L i).obj n).smul ((f j).fn b) ((φ.fn (e j)).val i)) := by
              calc
                (φ.fn b).val i = (φ.fn (finSum (restrictMod A (regMod A.ring)) d
                    (fun j => A.ring.mul (A.algMap ((f j).fn b)) (e j)))).val i := by rw [hA b]
                _ = (finSum (directSumMod I (fun i => (L i).obj n)) d
                      (fun j => φ.fn (A.ring.mul (A.algMap ((f j).fn b)) (e j)))).val i :=
                    congrArg (fun u => u.val i)
                      (finSum_map (M := restrictMod A (regMod A.ring))
                        (N := directSumMod I (fun i => (L i).obj n))
                        φ.fn (modHom_map_zero φ) φ.map_add d _)
                _ = finSum ((L i).obj n) d
                      (fun j => (φ.fn (A.ring.mul (A.algMap ((f j).fn b)) (e j))).val i) :=
                    directSum_finSum_val (fun i => (L i).obj n) i d _
                _ = finSum ((L i).obj n) d
                      (fun j => ((L i).obj n).smul ((f j).fn b) ((φ.fn (e j)).val i)) :=
                    finSum_congr ((L i).obj n) (fun j => congrArg (fun u => u.val i) (φ.map_smul ((f j).fn b) (e j)))
            change (φ.fn b).val i = ((L i).obj n).zero
            rw [hbi, finSum_congr ((L i).obj n) (g := fun _ => ((L i).obj n).zero), finSum_zero]
            intro j
            rw [hS j i (not_mem_concatLists d S i hi j), mod_smul_zero]⟩
        map_add := fun φ ψ => Subtype.ext (funext fun i => modHom_ext fun b => rfl)
        map_smul := fun a φ => Subtype.ext (funext fun i => modHom_ext fun b => rfl)
      }
      comm := fun n φ => Subtype.ext (funext fun i => modHom_ext fun b => rfl)
    }
    -- Compose M → homComplex A (restrictComplex A M) → homComplex A (directSumComplex I L) → directSumComplex I (homComplex A (L i))
    let fAdj : ChainMap M (directSumComplex I (fun i => homComplex A (L i))) := {
      f := fun n => {
        fn := fun x => (Ψ.f n).fn (((homChainMap A g).f n).fn (((etaChainMap A M).f n).fn x))
        map_add := fun x y => by
          rw [((etaChainMap A M).f n).map_add, ((homChainMap A g).f n).map_add, (Ψ.f n).map_add]
        map_smul := fun a x => by
          rw [((etaChainMap A M).f n).map_smul, ((homChainMap A g).f n).map_smul, (Ψ.f n).map_smul]
      }
      comm := fun n x => by
        rw [Ψ.comm, (homChainMap A g).comm, (etaChainMap A M).comm]
    }
    rcases hM I (fun i => homComplex A (L i)) fAdj with ⟨S, G, hGsupp, ⟨H⟩⟩
    -- Evaluate G and H at 1_A
    let ev1 : (n : Int) → (directSumMod I (fun i => homMod A ((L i).obj n))).Carrier →
        (directSumMod I (fun i => (L i).obj n)).Carrier :=
      fun n u =>
        ⟨fun i => (u.val i).fn A.ring.one, by
          rcases u.property with ⟨Su, hSu⟩
          refine ⟨Su, fun i hi => ?_⟩
          dsimp only
          rw [hSu i hi]
          rfl⟩
    let g' : ChainMap (restrictComplex A M) (directSumComplex I L) := {
      f := fun n => {
        fn := fun x => ev1 n ((G.f n).fn x)
        map_add := fun x y => Subtype.ext (funext fun i => by
          dsimp only [ev1, restrictComplex, directSumComplex, directSumMod]
          exact congrArg (fun u => (u.val i).fn A.ring.one) ((G.f n).map_add x y))
        map_smul := fun r x => Subtype.ext (funext fun i => by
          dsimp only [ev1, restrictComplex, directSumComplex, directSumMod]
          have hs := (G.f n).map_smul (A.algMap r) x
          have hsi := congrArg (fun u => (u.val i).fn A.ring.one) hs
          dsimp only [directSumComplex, directSumMod, homComplex, homMod] at hsi ⊢
          rw [hsi, A.ring.one_mul]
          have h1 : A.algMap r = A.ring.mul (A.algMap r) A.ring.one := (A.ring.mul_one _).symm
          rw [h1]
          exact (((G.f n).fn x).val i).map_smul r A.ring.one)
      }
      comm := fun n x => Subtype.ext (funext fun i => by
        dsimp only [ev1]
        have hc := congrArg (fun u => (u.val i).fn A.ring.one) (G.comm n x)
        exact hc)
    }
    refine ⟨S, g', ?_, ⟨{
      h := fun n => {
        fn := fun x => ev1 (n + 1) ((H.h n).fn x)
        map_add := fun x y => Subtype.ext (funext fun i => by
          dsimp only [ev1, restrictComplex, directSumComplex, directSumMod]
          exact congrArg (fun u => (u.val i).fn A.ring.one) ((H.h n).map_add x y))
        map_smul := fun r x => Subtype.ext (funext fun i => by
          dsimp only [ev1, restrictComplex, directSumComplex, directSumMod]
          have hs := (H.h n).map_smul (A.algMap r) x
          have hsi := congrArg (fun u => (u.val i).fn A.ring.one) hs
          dsimp only [directSumComplex, directSumMod, homComplex, homMod] at hsi ⊢
          rw [hsi, A.ring.one_mul]
          have h1 : A.algMap r = A.ring.mul (A.algMap r) A.ring.one := (A.ring.mul_one _).symm
          rw [h1]
          exact (((H.h n).fn x).val i).map_smul r A.ring.one)
      }
      homotopy := fun n x => by
        let xm : (M.obj n).Carrier := x
        have hh := H.homotopy n xm
        apply Subtype.ext
        funext i
        have hhi := congrArg (fun u => (u.val i).fn A.ring.one) hh
        have hev_cast : ∀ {p q : Int} (hpq : p = q)
            (u : (directSumMod I (fun i => homMod A ((L i).obj p))).Carrier),
            ((cast (congrArg (fun k => ((directSumComplex I (fun i => homComplex A (L i))).obj k).Carrier) hpq) u).val i).fn A.ring.one =
            (cast (congrArg (fun k => ((directSumComplex I L).obj k).Carrier) hpq) (ev1 p u)).val i := by
          intro p q hpq
          subst hpq
          intro u
          rfl
        have hf1 : (((fAdj.f n).fn xm).val i).fn A.ring.one = ((g.f n).fn x).val i :=
          congrArg (fun t => ((g.f n).fn t).val i) ((M.obj n).one_smul xm)
        have hc1 := hev_cast (Int.add_sub_cancel n 1)
          (((directSumComplex I (fun i => homComplex A (L i))).d (n + 1)).fn ((H.h n).fn xm))
        have hc2 := hev_cast (Int.sub_add_cancel n 1)
          ((H.h (n - 1)).fn ((M.d n).fn xm))
        have hL :
            (((directSumComplex I L).obj n).add ((g.f n).fn x) (((directSumComplex I L).obj n).neg ((g'.f n).fn x))).val i =
            ((L i).obj n).add
              ((((fAdj.f n).fn xm).val i).fn A.ring.one)
              (((L i).obj n).neg ((((G.f n).fn xm).val i).fn A.ring.one)) := by
          change ((L i).obj n).add (((g.f n).fn x).val i) (((L i).obj n).neg ((((G.f n).fn xm).val i).fn A.ring.one)) = _
          rw [hf1]
        have hR :
            ((L i).obj n).add
              (((cast (congrArg (fun k => ((directSumComplex I (fun i => homComplex A (L i))).obj k).Carrier) (Int.add_sub_cancel n 1))
                (((directSumComplex I (fun i => homComplex A (L i))).d (n + 1)).fn ((H.h n).fn xm))).val i).fn A.ring.one)
              (((cast (congrArg (fun k => ((directSumComplex I (fun i => homComplex A (L i))).obj k).Carrier) (Int.sub_add_cancel n 1))
                ((H.h (n - 1)).fn ((M.d n).fn xm))).val i).fn A.ring.one) =
            ((L i).obj n).add
              ((cast (congrArg (fun k => ((directSumComplex I L).obj k).Carrier) (Int.add_sub_cancel n 1))
                (ev1 ((n + 1) - 1) (((directSumComplex I (fun i => homComplex A (L i))).d (n + 1)).fn ((H.h n).fn xm)))).val i)
              ((cast (congrArg (fun k => ((directSumComplex I L).obj k).Carrier) (Int.sub_add_cancel n 1))
                (ev1 ((n - 1) + 1) ((H.h (n - 1)).fn ((M.d n).fn xm)))).val i) := by
          rw [hc1, hc2]
        exact hL.trans (hhi.trans hR)
    }⟩⟩
    · intro n x i hi
      dsimp only [g', ev1]
      rw [hGsupp n x i hi]
      rfl
  · -- π_* M compact in K(R) → M compact in K(A)
    intro hM I F f
    rcases hsepA with ⟨r, x, y, hxy, hsep⟩
    let F' : I → ChainComplex R.toRingData := fun i => restrictComplex A (F i)
    -- Canonical identification of restrictComplex A (directSumComplex I F) with directSumComplex I F'
    let fR : ChainMap (restrictComplex A M) (directSumComplex I F') := {
      f := fun n => {
        fn := (f.f n).fn
        map_add := (f.f n).map_add
        map_smul := fun s z => (f.f n).map_smul (A.algMap s) z
      }
      comm := f.comm
    }
    rcases hM I F' fR with ⟨S, g, hgsupp, ⟨h⟩⟩
    -- Average g and h with the separability idempotent (x, y)
    let avg : ∀ (N1 N2 : ModData A.ring) (φ : ModHom (restrictMod A N1) (restrictMod A N2)),
        ModHom N1 N2 := fun N1 N2 φ => {
      fn := fun z => finSum N2 r (fun k => N2.smul (x k) (φ.fn (N1.smul (y k) z)))
      map_add := fun z1 z2 => by
        rw [← finSum_add N2 r]
        apply finSum_congr N2
        intro k
        rw [N1.smul_add, φ.map_add, N2.smul_add]
      map_smul := fun a z => by
        let B : RBilinear A (restrictMod A N2) := {
          fn := fun p q => N2.smul p (φ.fn (N1.smul q z))
          map_add_left := fun p1 p2 q => N2.add_smul p1 p2 _
          map_add_right := fun p q1 q2 => by rw [N1.add_smul, φ.map_add, N2.smul_add]
          map_smul_left := fun s p q => N2.mul_smul (A.algMap s) p _
          map_smul_right := fun s p q => by
            change N2.smul p (φ.fn (N1.smul (A.ring.mul (A.algMap s) q) z)) =
                   N2.smul (A.algMap s) (N2.smul p (φ.fn (N1.smul q z)))
            rw [N1.mul_smul]
            have hφ := φ.map_smul s (N1.smul q z)
            dsimp only [restrictMod] at hφ
            rw [hφ, ← N2.mul_smul, ← A.map_central, N2.mul_smul]
        }
        have hs := hsep (restrictMod A N2) B a
        dsimp only [B] at hs
        rw [finSum_restrict, finSum_restrict] at hs
        rw [finSum_smul N2 a r]
        have hLHS :
            finSum N2 r (fun k => N2.smul (x k) (φ.fn (N1.smul (y k) (N1.smul a z)))) =
            finSum N2 r (fun k => N2.smul (x k) (φ.fn (N1.smul (A.ring.mul (y k) a) z))) :=
          finSum_congr N2 (fun k => by rw [N1.mul_smul])
        rw [hLHS, ← hs]
        apply finSum_congr N2
        intro k
        exact N2.mul_smul a (x k) _
    }
    let gBar : ChainMap M (directSumComplex I F) := {
      f := fun n => avg (M.obj n) ((directSumComplex I F).obj n) (g.f n)
      comm := fun n z => by
        dsimp only [avg]
        rw [finSum_map ((directSumComplex I F).d n).fn
              (modHom_map_zero ((directSumComplex I F).d n))
              ((directSumComplex I F).d n).map_add r]
        apply finSum_congr ((directSumComplex I F).obj (n - 1))
        intro k
        rw [((directSumComplex I F).d n).map_smul]
        have hgc : ((directSumComplex I F).d n).fn ((g.f n).fn ((M.obj n).smul (y k) z)) =
            (g.f (n - 1)).fn ((M.d n).fn ((M.obj n).smul (y k) z)) :=
          g.comm n ((M.obj n).smul (y k) z)
        rw [hgc, (M.d n).map_smul]
    }
    refine ⟨S, gBar, ?_, ⟨{
      h := fun n => avg (M.obj n) ((directSumComplex I F).obj (n + 1)) (h.h n)
      homotopy := fun n z => by
        dsimp only [avg, gBar]
        have hfAvg : (f.f n).fn z =
            finSum ((directSumComplex I F).obj n) r
              (fun k => ((directSumComplex I F).obj n).smul (x k) ((fR.f n).fn ((M.obj n).smul (y k) z))) := by
          have hc :
              finSum ((directSumComplex I F).obj n) r
                (fun k => ((directSumComplex I F).obj n).smul (x k) ((fR.f n).fn ((M.obj n).smul (y k) z))) =
              finSum ((directSumComplex I F).obj n) r
                (fun k => ((directSumComplex I F).obj n).smul (A.ring.mul (x k) (y k)) ((f.f n).fn z)) :=
            finSum_congr ((directSumComplex I F).obj n) (fun k => by
              change ((directSumComplex I F).obj n).smul (x k) ((f.f n).fn ((M.obj n).smul (y k) z)) = _
              rw [(f.f n).map_smul, ← ((directSumComplex I F).obj n).mul_smul])
          rw [hc, ← finSum_smul_right ((directSumComplex I F).obj n) ((f.f n).fn z) r,
              hxy, ((directSumComplex I F).obj n).one_smul]
        rw [hfAvg, ← finSum_neg ((directSumComplex I F).obj n) r,
            ← finSum_add ((directSumComplex I F).obj n) r]
        rw [finSum_map ((directSumComplex I F).d (n + 1)).fn
              (modHom_map_zero ((directSumComplex I F).d (n + 1)))
              ((directSumComplex I F).d (n + 1)).map_add r,
            cast_finSum_hom (M := directSumComplex I F) (Int.add_sub_cancel n 1) r,
            cast_finSum_hom (M := directSumComplex I F) (Int.sub_add_cancel n 1) r,
            ← finSum_add ((directSumComplex I F).obj n) r]
        apply finSum_congr ((directSumComplex I F).obj n)
        intro k
        rw [← mod_smul_neg, ← ((directSumComplex I F).obj n).smul_add,
            ((directSumComplex I F).d (n + 1)).map_smul,
            cast_smul_hom (M := directSumComplex I F) (Int.add_sub_cancel n 1),
            cast_smul_hom (M := directSumComplex I F) (Int.sub_add_cancel n 1),
            ← ((directSumComplex I F).obj n).smul_add, ← (M.d n).map_smul]
        exact congrArg (((directSumComplex I F).obj n).smul (x k)) (h.homotopy n ((M.obj n).smul (y k) z))
    }⟩⟩
    · intro n z i hi
      dsimp only [gBar, avg]
      have hval := directSum_finSum_val (fun i => (F i).obj n) i r
        (fun k => (directSumMod I (fun i => (F i).obj n)).smul (x k) ((g.f n).fn ((M.obj n).smul (y k) z)))
      calc
        ((finSum ((directSumComplex I F).obj n) r
          (fun k => ((directSumComplex I F).obj n).smul (x k) ((g.f n).fn ((M.obj n).smul (y k) z)))).val i)
          = finSum ((F i).obj n) r
              (fun k => ((F i).obj n).smul (x k) (((g.f n).fn ((M.obj n).smul (y k) z)).val i)) := hval
        _ = finSum ((F i).obj n) r (fun _ => ((F i).obj n).zero) :=
            finSum_congr ((F i).obj n) (fun k => by
              rw [hgsupp n ((M.obj n).smul (y k) z) i hi]
              exact mod_smul_zero ((F i).obj n) (x k))
        _ = ((F i).obj n).zero := finSum_zero ((F i).obj n) r

end OMA.S_mo_266447_Proof

theorem OMA.solution : type_of% @OMA.S_mo_266447.main :=
  ⟨OMA.S_mo_266447_Proof.proof_part1,
   OMA.S_mo_266447_Proof.proof_part2,
   OMA.S_mo_266447_Proof.proof_part3,
   OMA.S_mo_266447_Proof.proof_part4⟩
