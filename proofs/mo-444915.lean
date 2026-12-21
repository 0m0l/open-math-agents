import OMAStatements.S_mo_444915

namespace OMA.S_mo_444915

/-!
## Helper lemmas for `FinGrp`, `ProfiniteSys`, and `Elem`
-/

private lemma finGrp_mul_left_cancel (G : FinGrp) {a b c : Fin G.card}
    (h : G.mul a b = G.mul a c) : b = c := by
  have h1 := congrArg (G.mul (G.inv a)) h
  rw [← G.mul_assoc, ← G.mul_assoc, G.inv_mul, G.one_mul, G.one_mul] at h1
  exact h1

private lemma finGrp_mul_right_cancel (G : FinGrp) {a b c : Fin G.card}
    (h : G.mul a c = G.mul b c) : a = b := by
  have h1 := congrArg (fun z => G.mul z (G.inv c)) h
  rw [G.mul_assoc, G.mul_assoc, G.mul_inv, G.mul_one, G.mul_one] at h1
  exact h1

private lemma finGrp_inv_one (G : FinGrp) : G.inv G.one = G.one := by
  apply finGrp_mul_right_cancel G (c := G.one)
  rw [G.inv_mul, G.one_mul]

private lemma finGrp_inv_inv (G : FinGrp) (a : Fin G.card) : G.inv (G.inv a) = a := by
  apply finGrp_mul_right_cancel G (c := G.inv a)
  rw [G.inv_mul, G.mul_inv]

private lemma finGrp_inv_mul_rev (G : FinGrp) (a b : Fin G.card) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  apply finGrp_mul_right_cancel G (c := G.mul a b)
  rw [G.inv_mul, G.mul_assoc, ← G.mul_assoc (G.inv a) a b, G.inv_mul, G.one_mul, G.inv_mul]

private lemma finGrp_conj_one (G : FinGrp) (h : Fin G.card) : G.conj h G.one = G.one := by
  dsimp [FinGrp.conj]
  rw [G.mul_one, G.mul_inv]

private lemma finGrp_one_conj (G : FinGrp) (g : Fin G.card) : G.conj G.one g = g := by
  dsimp [FinGrp.conj]
  rw [G.one_mul, finGrp_inv_one, G.mul_one]

private lemma finGrp_conj_mul (G : FinGrp) (h₁ h₂ g : Fin G.card) :
    G.conj (G.mul h₁ h₂) g = G.conj h₁ (G.conj h₂ g) := by
  dsimp [FinGrp.conj]
  rw [finGrp_inv_mul_rev]
  simp only [G.mul_assoc]

private lemma finGrp_conj_inv_cancel (G : FinGrp) (h g : Fin G.card) :
    G.conj (G.inv h) (G.conj h g) = g := by
  rw [← finGrp_conj_mul, G.inv_mul, finGrp_one_conj]

private lemma finGrp_conj_eq_iff (G : FinGrp) (h g : Fin G.card) :
    G.conj h g = g ↔ G.mul h g = G.mul g h := by
  constructor
  · intro hc
    dsimp [FinGrp.conj] at hc
    have h1 := congrArg (fun z => G.mul z h) hc
    rw [G.mul_assoc, G.inv_mul, G.mul_one] at h1
    exact h1
  · intro hc
    dsimp [FinGrp.conj]
    rw [hc, G.mul_assoc, G.mul_inv, G.mul_one]

private def finGrpPow (G : FinGrp) (a : Fin G.card) : Nat → Fin G.card
  | 0 => G.one
  | r + 1 => G.mul a (finGrpPow G a r)

private lemma finGrpPow_add (G : FinGrp) (a : Fin G.card) (r s : Nat) :
    finGrpPow G a (r + s) = G.mul (finGrpPow G a r) (finGrpPow G a s) := by
  induction r with
  | zero => simp [finGrpPow, G.one_mul]
  | succ r ih =>
    rw [Nat.succ_add]
    dsimp [finGrpPow]
    rw [ih, G.mul_assoc]

private lemma finGrpPow_comm (G : FinGrp) (a : Fin G.card) (r : Nat) :
    G.mul (finGrpPow G a r) a = G.mul a (finGrpPow G a r) := by
  induction r with
  | zero => simp [finGrpPow, G.one_mul, G.mul_one]
  | succ r ih =>
    dsimp [finGrpPow]
    rw [G.mul_assoc, ih]

private lemma finGrpPow_mul (G : FinGrp) (a : Fin G.card) (r s : Nat) :
    finGrpPow G a (r * s) = finGrpPow G (finGrpPow G a r) s := by
  induction s with
  | zero => simp [finGrpPow]
  | succ s ih =>
    rw [Nat.mul_succ, finGrpPow_add, ih]
    dsimp [finGrpPow]
    exact finGrpPow_comm G (finGrpPow G a r) s

private lemma elemPow_val (S : ProfiniteSys) (x : Elem S) (r n : Nat) :
    (elemPow S x r).val n = finGrpPow (S.grp n) (x.val n) r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    dsimp [elemPow, elemMul, finGrpPow]
    rw [ih]

private lemma elem_ext {S : ProfiniteSys} {x y : Elem S} (h : ∀ n, x.val n = y.val n) : x = y := by
  cases x; cases y
  congr
  funext n
  exact h n

private lemma fact_pos : ∀ n : Nat, 1 ≤ fact n
  | 0 => Nat.le_refl 1
  | n + 1 => by
    dsimp [fact]
    have h := fact_pos n
    exact Nat.mul_pos (Nat.succ_pos n) h

private lemma dvd_fact {d n : Nat} (hd : 1 ≤ d) (hle : d ≤ n) : d ∣ fact n := by
  induction n with
  | zero => omega
  | succ n ih =>
    dsimp [fact]
    by_cases h : d = n + 1
    · subst h; exact Nat.dvd_mul_right (n + 1) (fact n)
    · obtain ⟨q, hq⟩ := ih (by omega)
      exact ⟨(n + 1) * q, by rw [hq, Nat.mul_left_comm]⟩

/-!
## Iterated projections in `ProfiniteSys`
-/

private def projIter (S : ProfiniteSys) : ∀ (m d : Nat), Fin (S.grp (m + d)).card → Fin (S.grp m).card
  | _, 0, x => x
  | m, d + 1, x => projIter S m d (S.proj (m + d) x)

private lemma projIter_mul (S : ProfiniteSys) (m d : Nat) (a b : Fin (S.grp (m + d)).card) :
    projIter S m d ((S.grp (m + d)).mul a b) =
      (S.grp m).mul (projIter S m d a) (projIter S m d b) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    dsimp [projIter]
    have hmul : S.proj (m + d) ((S.grp (m + (d + 1))).mul a b) =
        (S.grp (m + d)).mul (S.proj (m + d) a) (S.proj (m + d) b) := S.proj_mul (m + d) a b
    rw [hmul, ih]

private lemma projIter_one (S : ProfiniteSys) (m d : Nat) :
    projIter S m d (S.grp (m + d)).one = (S.grp m).one := by
  apply finGrp_mul_right_cancel (S.grp m) (c := projIter S m d (S.grp (m + d)).one)
  rw [← projIter_mul, (S.grp (m + d)).one_mul, (S.grp m).one_mul]

private lemma projIter_inv (S : ProfiniteSys) (m d : Nat) (a : Fin (S.grp (m + d)).card) :
    projIter S m d ((S.grp (m + d)).inv a) = (S.grp m).inv (projIter S m d a) := by
  apply finGrp_mul_right_cancel (S.grp m) (c := projIter S m d a)
  rw [← projIter_mul, (S.grp (m + d)).inv_mul, projIter_one, (S.grp m).inv_mul]

private lemma projIter_conj (S : ProfiniteSys) (m d : Nat) (h g : Fin (S.grp (m + d)).card) :
    projIter S m d ((S.grp (m + d)).conj h g) =
      (S.grp m).conj (projIter S m d h) (projIter S m d g) := by
  dsimp [FinGrp.conj]
  rw [projIter_mul, projIter_mul, projIter_inv]

private lemma projIter_pow (S : ProfiniteSys) (m d : Nat) (a : Fin (S.grp (m + d)).card) (r : Nat) :
    projIter S m d (finGrpPow (S.grp (m + d)) a r) = finGrpPow (S.grp m) (projIter S m d a) r := by
  induction r with
  | zero => exact projIter_one S m d
  | succ r ih =>
    dsimp [finGrpPow]
    rw [projIter_mul, ih]

private lemma projIter_surj (S : ProfiniteSys) (m d : Nat) (y : Fin (S.grp m).card) :
    ∃ x : Fin (S.grp (m + d)).card, projIter S m d x = y := by
  induction d with
  | zero => exact ⟨y, rfl⟩
  | succ d ih =>
    obtain ⟨z, hz⟩ := ih
    obtain ⟨x, hx⟩ := S.proj_surj (m + d) z
    exact ⟨x, by dsimp [projIter]; rw [hx, hz]⟩

private lemma projIter_elem (S : ProfiniteSys) (x : Elem S) (m d : Nat) :
    projIter S m d (x.val (m + d)) = x.val m := by
  induction d with
  | zero => rfl
  | succ d ih =>
    dsimp [projIter]
    have hc : S.proj (m + d) (x.val (m + (d + 1))) = x.val (m + d) := x.compat (m + d)
    rw [hc, ih]

/-- Cast-free projection `G_k → G_m` for `m ≤ k`. -/
private def projLe (S : ProfiniteSys) {m k : Nat} (h : m ≤ k) (x : Fin (S.grp k).card) : Fin (S.grp m).card :=
  projIter S m (k - m) ((Nat.add_sub_of_le h).symm ▸ x)

private lemma projLe_refl (S : ProfiniteSys) (m : Nat) (x : Fin (S.grp m).card) :
    projLe S (Nat.le_refl m) x = x := by
  dsimp [projLe]
  have hgen : ∀ {d : Nat} (hd : d = 0) (heq : m = m + d),
      projIter S m d (heq ▸ x) = x := by
    intro d hd heq; cases hd; rfl
  exact hgen (Nat.sub_self m) _

private lemma projLe_step (S : ProfiniteSys) {m k : Nat} (h : m ≤ k) (x : Fin (S.grp (k + 1)).card) :
    projLe S (Nat.le_trans h (Nat.le_succ k)) x = projLe S h (S.proj k x) := by
  dsimp [projLe]
  have hsub : k + 1 - m = (k - m) + 1 := by omega
  have hgen : ∀ {d1 d2 : Nat} (hd : d1 = d2 + 1) (h1 : k + 1 = m + d1) (h2 : k = m + d2),
      projIter S m d1 (h1 ▸ x) = projIter S m d2 (h2 ▸ S.proj k x) := by
    intro d1 d2 hd h1 h2
    cases hd
    dsimp [projIter]
    have hgen2 : ∀ {p1 p2 : Nat} (hp : p1 = p2) (u : Fin (S.grp (p1 + 1)).card),
        S.proj p2 (congrArg (· + 1) hp ▸ u) = hp ▸ S.proj p1 u := by
      intro p1 p2 hp u; cases hp; rfl
    rw [hgen2 h2 x]
  exact hgen hsub _ _

private lemma projLe_succ_left (S : ProfiniteSys) {m k : Nat} (h : m + 1 ≤ k) (x : Fin (S.grp k).card) :
    S.proj m (projLe S h x) = projLe S (Nat.le_trans (Nat.le_succ m) h) x := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hmk : m + 1 ≤ k
    · rw [projLe_step S hmk x, ih hmk, ← projLe_step S (Nat.le_trans (Nat.le_succ m) hmk) x]
    · have hmk' : m = k := by omega
      subst hmk'
      rw [projLe_refl, projLe_step S (Nat.le_refl m) x, projLe_refl]

private lemma projLe_trans (S : ProfiniteSys) {m k r : Nat} (h1 : m ≤ k) (h2 : k ≤ r)
    (x : Fin (S.grp r).card) :
    projLe S h1 (projLe S h2 x) = projLe S (Nat.le_trans h1 h2) x := by
  induction r with
  | zero =>
    have hk0 : k = 0 := by omega
    have hm0 : m = 0 := by omega
    subst hk0; subst hm0
    rw [projLe_refl, projLe_refl]
  | succ r ih =>
    by_cases hkr : k ≤ r
    · rw [projLe_step S hkr x, ih hkr, ← projLe_step S (Nat.le_trans h1 hkr) x]
    · have hkr' : k = r + 1 := by omega
      subst hkr'
      rw [projLe_refl]

/-- Lift an element `a : Fin (S.grp k).card` to a full element `x : Elem S` with `x.val k = a`. -/
private noncomputable def liftToElem (S : ProfiniteSys) (k : Nat) (a : Fin (S.grp k).card) : Elem S := by
  let up : ∀ d : Nat, Fin (S.grp (k + d)).card :=
    Nat.rec a (fun d prev => Classical.choose (S.proj_surj (k + d) prev))
  have hup_compat : ∀ d, S.proj (k + d) (up (d + 1)) = up d := fun d =>
    Classical.choose_spec (S.proj_surj (k + d) (up d))
  refine
    { val := fun n =>
        if h : n ≤ k then projLe S h a
        else Nat.add_sub_of_le (Nat.le_of_not_le h) ▸ up (n - k)
      compat := fun n => ?_ }
  by_cases h1 : n + 1 ≤ k
  · have h0 : n ≤ k := Nat.le_trans (Nat.le_succ n) h1
    simp only [h1, h0, ↓reduceDIte]
    exact projLe_succ_left S h1 a
  · by_cases h0 : n ≤ k
    · have hnk : n = k := by omega
      cases hnk
      simp only [h1, Nat.le_refl, ↓reduceDIte, projLe_refl]
      have hcast : ∀ {d : Nat} (hd : d = 1) (heq : k + d = k + 1),
          S.proj k (heq ▸ up d) = up 0 := by
        intro d hd heq; cases hd; exact hup_compat 0
      exact hcast (by omega) (Nat.add_sub_of_le (Nat.le_of_not_le h1))
    · simp only [h1, h0, ↓reduceDIte]
      have hgen : ∀ {d1 d2 : Nat} (hd : d1 = d2 + 1) (heq1 : k + d1 = n + 1) (heq2 : k + d2 = n),
          S.proj n (heq1 ▸ up d1) = heq2 ▸ up d2 := by
        intro d1 d2 hd heq1 heq2
        cases hd; cases heq2; exact hup_compat d2
      exact hgen (by omega) (Nat.add_sub_of_le (Nat.le_of_not_le h1)) (Nat.add_sub_of_le (Nat.le_of_not_le h0))

private lemma liftToElem_val_self (S : ProfiniteSys) (k : Nat) (a : Fin (S.grp k).card) :
    (liftToElem S k a).val k = a := by
  dsimp [liftToElem]
  simp only [Nat.le_refl, ↓reduceDIte, projLe_refl]

/-!
## Finite list counting and Orbit-Stabilizer for `FinGrp`
-/

private lemma mem_finRange (n : Nat) (x : Fin n) : x ∈ List.finRange n :=
  List.mem_finRange x

private lemma nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l₁, l₂, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ l₁, x ∈ l₂.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have ih := nodup_length_le_of_subset hnd.2 hsub'
    have hlen : (l₂.erase a).length + 1 = l₂.length := by
      rw [List.length_erase_of_mem ha]
      have hpos : 0 < l₂.length := List.length_pos_of_mem ha
      omega
    rw [List.length_cons]
    omega

private lemma nodup_map_of_inj_on {α β : Type} {l : List α} {f : α → β}
    (hnd : l.Nodup) (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2 (fun x hx y hy hxy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy)⟩
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨b, hb, hba⟩ := hmem
    have heq : b = a := hinj b (List.mem_cons_of_mem a hb) a (List.mem_cons_self ..) hba
    exact hnd.1 (heq ▸ hb)

private lemma length_filter_eq_of_bijection {α β : Type} [DecidableEq α] [DecidableEq β]
    (l₁ : List α) (l₂ : List β)
    (hl₁ : l₁.Nodup) (hl₂ : l₂.Nodup)
    (f : α → β) (g : β → α)
    (hf : ∀ a ∈ l₁, f a ∈ l₂) (hg : ∀ b ∈ l₂, g b ∈ l₁)
    (hfg : ∀ a ∈ l₁, g (f a) = a) (hgf : ∀ b ∈ l₂, f (g b) = b) :
    l₁.length = l₂.length := by
  have h1 : l₁.length ≤ l₂.length := by
    have hsub : ∀ x ∈ l₁.map f, x ∈ l₂ := by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      exact hf a ha
    have hnd : (l₁.map f).Nodup := nodup_map_of_inj_on hl₁ (fun a ha b hb hab => by
      rw [← hfg a ha, ← hfg b hb, hab])
    have hle := nodup_length_le_of_subset hnd hsub
    simpa using hle
  have h2 : l₂.length ≤ l₁.length := by
    have hsub : ∀ x ∈ l₂.map g, x ∈ l₁ := by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨b, hb, rfl⟩ := hx
      exact hg b hb
    have hnd : (l₂.map g).Nodup := nodup_map_of_inj_on hl₂ (fun a ha b hb hab => by
      rw [← hgf a ha, ← hgf b hb, hab])
    have hle := nodup_length_le_of_subset hnd hsub
    simpa using hle
  omega

private lemma length_eq_sum_fibers {α β : Type} [DecidableEq β]
    (l : List α) (B : List β) (hB : B.Nodup) (f : α → β) (hf : ∀ a ∈ l, f a ∈ B) :
    l.length = (B.map (fun b => (l.filter (fun a => decide (f a = b))).length)).sum := by
  induction l with
  | nil =>
    simp only [List.length_nil, List.filter_nil]
    clear hf hB
    induction B with
    | nil => rfl
    | cons b bs ih => rw [List.map_cons, List.sum_cons, ← ih, Nat.zero_add]
  | cons a l ih =>
    have hfa : f a ∈ B := hf a (List.mem_cons_self ..)
    have hfl : ∀ x ∈ l, f x ∈ B := fun x hx => hf x (List.mem_cons_of_mem a hx)
    rw [List.length_cons, ih hfl]
    -- Show adding `a` increases the sum of fiber lengths by 1
    have hadd : ∀ (L : List β), L.Nodup → f a ∈ L →
        (L.map (fun b => ((a :: l).filter (fun x => decide (f x = b))).length)).sum =
        (L.map (fun b => (l.filter (fun x => decide (f x = b))).length)).sum + 1 := by
      intro L hL hmem
      induction L with
      | nil => cases hmem
      | cons b bs ihL =>
        rw [List.nodup_cons] at hL
        simp only [List.map_cons, List.sum_cons]
        by_cases hfb : f a = b
        · rw [List.filter_cons, decide_eq_true hfb, if_pos rfl, List.length_cons]
          have hnotmem : ∀ c ∈ bs, f a ≠ c := fun c hc hEq => hL.1 ((hfb.symm.trans hEq) ▸ hc)
          have heq_bs : bs.map (fun c => ((a :: l).filter (fun x => decide (f x = c))).length) =
              bs.map (fun c => (l.filter (fun x => decide (f x = c))).length) := by
            apply List.map_congr_left
            intro c hc
            simp only [List.filter_cons, decide_eq_false (hnotmem c hc)]
            rfl
          rw [heq_bs]; omega
        · rw [List.filter_cons, decide_eq_false hfb]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hmem' : f a ∈ bs := by
            rcases List.mem_cons.mp hmem with rfl | h
            · exact False.elim (hfb rfl)
            · exact h
          rw [ihL hL.2 hmem']; omega
    exact (hadd B hB hfa).symm

private lemma sum_const_map {α : Type} (l : List α) (c : Nat) :
    (l.map (fun _ => c)).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons _ l ih => simp [ih, Nat.succ_mul, Nat.add_comm]

/-- Orbit-Stabilizer for conjugation in `FinGrp`:
    `G.card = |Cl_G(g)| * G.centCard g`. -/
private def conjClassList (G : FinGrp) (g : Fin G.card) : List (Fin G.card) :=
  (List.finRange G.card).filter (fun y => decide (∃ h : Fin G.card, G.conj h g = y))

private lemma mem_conjClassList (G : FinGrp) (g y : Fin G.card) :
    y ∈ conjClassList G g ↔ ∃ h : Fin G.card, G.conj h g = y := by
  simp [conjClassList, List.mem_finRange]

private lemma orbit_stabilizer (G : FinGrp) (g : Fin G.card) :
    G.card = (conjClassList G g).length * G.centCard g := by
  have h1 := length_eq_sum_fibers (List.finRange G.card) (conjClassList G g)
    ((List.nodup_finRange G.card).filter _) (fun h => G.conj h g)
    (fun h _ => (mem_conjClassList G g (G.conj h g)).mpr ⟨h, rfl⟩)
  rw [List.length_finRange] at h1
  have hfib : ∀ y ∈ conjClassList G g,
      ((List.finRange G.card).filter (fun h => decide (G.conj h g = y))).length = G.centCard g := by
    intro y hy
    obtain ⟨h₀, rfl⟩ := (mem_conjClassList G g y).mp hy
    apply length_filter_eq_of_bijection
      ((List.finRange G.card).filter (fun h => decide (G.conj h g = G.conj h₀ g)))
      ((List.finRange G.card).filter (fun h => decide (G.conj h g = g)))
      ((List.nodup_finRange G.card).filter _)
      ((List.nodup_finRange G.card).filter _)
      (fun h => G.mul (G.inv h₀) h)
      (fun h => G.mul h₀ h)
    · intro h hh
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hh ⊢
      rw [finGrp_conj_mul, hh, finGrp_conj_inv_cancel]
    · intro h hh
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hh ⊢
      rw [finGrp_conj_mul, hh]
    · intro h _; rw [← G.mul_assoc, G.mul_inv, G.one_mul]
    · intro h _; rw [← G.mul_assoc, G.inv_mul, G.one_mul]
  have hmap : (conjClassList G g).map
      (fun y => ((List.finRange G.card).filter (fun h => decide (G.conj h g = y))).length) =
      (conjClassList G g).map (fun _ => G.centCard g) :=
    List.map_congr_left hfib
  exact h1.trans (by rw [hmap, sum_const_map])

/-- Fiber size of a surjective homomorphism `projIter S m d`:
    `(S.grp (m + d)).card = (S.grp m).card * |ker(projIter S m d)|`. -/
private def kerList (S : ProfiniteSys) (m d : Nat) : List (Fin (S.grp (m + d)).card) :=
  (List.finRange (S.grp (m + d)).card).filter (fun x => decide (projIter S m d x = (S.grp m).one))

private lemma fiber_length_eq_ker (S : ProfiniteSys) (m d : Nat) (y : Fin (S.grp m).card) :
    ((List.finRange (S.grp (m + d)).card).filter (fun x => decide (projIter S m d x = y))).length =
    (kerList S m d).length := by
  obtain ⟨x₀, rfl⟩ := projIter_surj S m d y
  apply length_filter_eq_of_bijection
    ((List.finRange (S.grp (m + d)).card).filter (fun x => decide (projIter S m d x = projIter S m d x₀)))
    (kerList S m d)
    ((List.nodup_finRange _).filter _)
    ((List.nodup_finRange _).filter _)
    (fun x => (S.grp (m + d)).mul ((S.grp (m + d)).inv x₀) x)
    (fun x => (S.grp (m + d)).mul x₀ x)
  · intro x hx
    simp only [kerList, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hx ⊢
    rw [projIter_mul, projIter_inv, hx, (S.grp m).inv_mul]
  · intro x hx
    simp only [kerList, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hx ⊢
    rw [projIter_mul, hx, (S.grp m).mul_one]
  · intro x _; rw [← (S.grp (m + d)).mul_assoc, (S.grp (m + d)).mul_inv, (S.grp (m + d)).one_mul]
  · intro x _; rw [← (S.grp (m + d)).mul_assoc, (S.grp (m + d)).inv_mul, (S.grp (m + d)).one_mul]

private lemma card_eq_card_mul_ker (S : ProfiniteSys) (m d : Nat) :
    (S.grp (m + d)).card = (S.grp m).card * (kerList S m d).length := by
  have h1 := length_eq_sum_fibers (List.finRange (S.grp (m + d)).card)
    (List.finRange (S.grp m).card) (List.nodup_finRange _) (projIter S m d)
    (fun _ _ => List.mem_finRange _)
  rw [List.length_finRange] at h1
  have hmap : (List.finRange (S.grp m).card).map
      (fun y => ((List.finRange (S.grp (m + d)).card).filter (fun x => decide (projIter S m d x = y))).length) =
      (List.finRange (S.grp m).card).map (fun _ => (kerList S m d).length) :=
    List.map_congr_left (fun y _ => fiber_length_eq_ker S m d y)
  exact h1.trans (by rw [hmap, sum_const_map, List.length_finRange])

private lemma kerList_length_pos (S : ProfiniteSys) (m d : Nat) : 0 < (kerList S m d).length := by
  have hmem : (S.grp (m + d)).one ∈ kerList S m d := by
    simp only [kerList, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    exact projIter_one S m d
  exact List.length_pos_of_mem hmem

/-- Pigeonhole on `FinGrp`: if `g` has `centCard g = c`, then `g^(c!) = 1`. -/
private lemma pow_fact_centCard_eq_one (G : FinGrp) (g : Fin G.card) :
    finGrpPow G g (fact (G.centCard g)) = G.one := by
  let c := G.centCard g
  let C := (List.finRange G.card).filter (fun h => decide (G.conj h g = g))
  have hC_len : C.length = c := rfl
  let L := (List.finRange (c + 1)).map (fun i => finGrpPow G g i.val)
  have hL_len : L.length = c + 1 := by simp [L]
  have hL_sub : ∀ x ∈ L, x ∈ C := by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨i, _, rfl⟩ := hx
    simp only [C, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    exact (finGrp_conj_eq_iff G _ g).mpr (finGrpPow_comm G g i.val)
  have hnot_nd : ¬ L.Nodup := by
    intro hnd
    have hle := nodup_length_le_of_subset hnd hL_sub
    omega
  -- Extract two distinct indices i < j in Fin (c + 1) with g^i = g^j
  have hdup : ∃ i j : Fin (c + 1), i.val < j.val ∧ finGrpPow G g i.val = finGrpPow G g j.val := by
    have hnot_inj : ¬ (∀ i ∈ List.finRange (c + 1), ∀ j ∈ List.finRange (c + 1),
        finGrpPow G g i.val = finGrpPow G g j.val → i = j) := by
      intro hinj
      exact hnot_nd (nodup_map_of_inj_on (List.nodup_finRange (c + 1)) hinj)
    -- Classical extraction from ¬ ∀
    have hex : ∃ i j : Fin (c + 1), finGrpPow G g i.val = finGrpPow G g j.val ∧ i ≠ j := by
      apply Classical.byContradiction
      intro hno
      apply hnot_inj
      intro i _ j _ heq
      apply Classical.byContradiction
      intro hne
      exact hno ⟨i, j, heq, hne⟩
    obtain ⟨i, j, heq, hne⟩ := hex
    have hval_ne : i.val ≠ j.val := fun hv => hne (Fin.ext hv)
    by_cases hlt : i.val < j.val
    · exact ⟨i, j, hlt, heq⟩
    · exact ⟨j, i, by omega, heq.symm⟩
  obtain ⟨i, j, hlt, heq⟩ := hdup
  let d := j.val - i.val
  have hd_pos : 1 ≤ d := by omega
  have hd_le : d ≤ c := by omega
  have hpow_d : finGrpPow G g d = G.one := by
    have hj : j.val = i.val + d := by omega
    rw [hj, finGrpPow_add] at heq
    apply finGrp_mul_left_cancel G (a := finGrpPow G g i.val)
    rw [G.mul_one]
    exact heq.symm
  obtain ⟨q, hq⟩ := dvd_fact hd_pos hd_le
  rw [hq, finGrpPow_mul, hpow_d]
  clear hq hpow_d hd_le hd_pos heq hlt i j hnot_nd hL_sub hL_len L hC_len C c d
  induction q with
  | zero => rfl
  | succ q ih => dsimp [finGrpPow]; rw [ih, G.one_mul]

/-!
## Part 1: Open Conjugacy Class Rigidity & Torsion-Free Obstruction
-/

/-- Core fiber-rigidity lemma: if `π_{m+d, m}⁻¹(a) ⊆ Cl_{G_{m+d}}(g_{m+d})` for some `a ∈ Cl_{G_m}(g_m)`,
    then `|C_{G_{m+d}}(g_{m+d})| = |C_{G_m}(g_m)|`. -/
private lemma centCard_eq_of_fiber_in_conjClass (S : ProfiniteSys) (g : Elem S) (m d : Nat)
    (a : Fin (S.grp m).card)
    (hfib : ∀ x : Fin (S.grp (m + d)).card, projIter S m d x = a →
      ∃ h : Fin (S.grp (m + d)).card, (S.grp (m + d)).conj h (g.val (m + d)) = x) :
    (S.grp (m + d)).centCard (g.val (m + d)) = (S.grp m).centCard (g.val m) := by
  -- First, `a ∈ Cl_{G_m}(g_m)`
  obtain ⟨x₀, hx₀⟩ := projIter_surj S m d a
  obtain ⟨h₀, hh₀⟩ := hfib x₀ hx₀
  have ha_cl : ∃ hm : Fin (S.grp m).card, (S.grp m).conj hm (g.val m) = a := by
    refine ⟨projIter S m d h₀, ?_⟩
    rw [← projIter_elem S g m d, ← projIter_conj, hh₀, hx₀]
  -- Show Cl_{G_{m+d}}(g_{m+d}) = π⁻¹(Cl_{G_m}(g_m))
  have hcl_iff : ∀ x : Fin (S.grp (m + d)).card,
      x ∈ conjClassList (S.grp (m + d)) (g.val (m + d)) ↔
      projIter S m d x ∈ conjClassList (S.grp m) (g.val m) := by
    intro x
    rw [mem_conjClassList, mem_conjClassList]
    constructor
    · rintro ⟨h, rfl⟩
      refine ⟨projIter S m d h, ?_⟩
      rw [← projIter_elem S g m d, ← projIter_conj]
    · rintro ⟨hm, hhm⟩
      obtain ⟨hm₀, hhm₀⟩ := ha_cl
      -- hm * g_m * hm⁻¹ = projIter x, and hm₀ * g_m * hm₀⁻¹ = a
      -- So (hm₀ * hm⁻¹) * projIter x * (hm₀ * hm⁻¹)⁻¹ = a
      let u_m := (S.grp m).mul hm₀ ((S.grp m).inv hm)
      obtain ⟨u, hu⟩ := projIter_surj S m d u_m
      have hux : projIter S m d ((S.grp (m + d)).conj u x) = a := by
        rw [projIter_conj, hu, ← hhm]
        dsimp [u_m]
        rw [← finGrp_conj_mul, (S.grp m).mul_assoc, (S.grp m).inv_mul, (S.grp m).mul_one, hhm₀]
      obtain ⟨h, hh⟩ := hfib _ hux
      refine ⟨(S.grp (m + d)).mul ((S.grp (m + d)).inv u) h, ?_⟩
      rw [finGrp_conj_mul, hh, finGrp_conj_inv_cancel]
  -- Count |Cl_{G_{m+d}}(g_{m+d})| = |Cl_{G_m}(g_m)| * |ker|
  have hcl_len : (conjClassList (S.grp (m + d)) (g.val (m + d))).length =
      (conjClassList (S.grp m) (g.val m)).length * (kerList S m d).length := by
    have h1 := length_eq_sum_fibers
      (conjClassList (S.grp (m + d)) (g.val (m + d)))
      (conjClassList (S.grp m) (g.val m))
      ((List.nodup_finRange _).filter _)
      (projIter S m d)
      (fun x hx => (hcl_iff x).mp hx)
    rw [h1]
    have hfib_eq : ∀ y ∈ conjClassList (S.grp m) (g.val m),
        ((conjClassList (S.grp (m + d)) (g.val (m + d))).filter
          (fun x => decide (projIter S m d x = y))).length = (kerList S m d).length := by
      intro y hy
      rw [← fiber_length_eq_ker S m d y]
      congr 1
      dsimp [conjClassList]
      rw [List.filter_filter]
      apply List.filter_congr
      intro x _
      by_cases hxy : projIter S m d x = y
      · simp only [hxy, decide_true]
        have hxcl : x ∈ conjClassList (S.grp (m + d)) (g.val (m + d)) := (hcl_iff x).mpr (hxy ▸ hy)
        rw [mem_conjClassList] at hxcl
        exact decide_eq_true hxcl
      · simp [hxy]
    rw [List.map_congr_left hfib_eq, sum_const_map]
  -- Combine with orbit-stabilizer and card_eq_card_mul_ker
  have hos1 := orbit_stabilizer (S.grp (m + d)) (g.val (m + d))
  have hos0 := orbit_stabilizer (S.grp m) (g.val m)
  have hcard := card_eq_card_mul_ker S m d
  have hcl0_pos : 0 < (conjClassList (S.grp m) (g.val m)).length := by
    apply List.length_pos_of_mem
    rw [mem_conjClassList]
    exact ⟨(S.grp m).one, finGrp_one_conj _ _⟩
  have hker_pos : 0 < (kerList S m d).length := kerList_length_pos S m d
  have heq : (conjClassList (S.grp m) (g.val m)).length * (kerList S m d).length *
      (S.grp (m + d)).centCard (g.val (m + d)) =
      (conjClassList (S.grp m) (g.val m)).length * (kerList S m d).length *
      (S.grp m).centCard (g.val m) := by
    calc (conjClassList (S.grp m) (g.val m)).length * (kerList S m d).length *
          (S.grp (m + d)).centCard (g.val (m + d))
        = (conjClassList (S.grp (m + d)) (g.val (m + d))).length *
          (S.grp (m + d)).centCard (g.val (m + d)) := by rw [hcl_len]
      _ = (S.grp (m + d)).card := hos1.symm
      _ = (S.grp m).card * (kerList S m d).length := hcard
      _ = (conjClassList (S.grp m) (g.val m)).length * (S.grp m).centCard (g.val m) *
          (kerList S m d).length := congrArg (· * (kerList S m d).length) hos0
      _ = (conjClassList (S.grp m) (g.val m)).length * (kerList S m d).length *
          (S.grp m).centCard (g.val m) := by
            rw [Nat.mul_assoc, Nat.mul_comm ((S.grp m).centCard (g.val m)), ← Nat.mul_assoc]
  exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hcl0_pos hker_pos) heq

private lemma part1a_open_conj_rigidity (S : ProfiniteSys) (g : Elem S) (m : Nat)
    (hopen : HasOpenConjClass S g m) :
    (∀ k : Nat, m ≤ k → (S.grp k).centCard (g.val k) = (S.grp m).centCard (g.val m)) ∧
    elemPow S g (fact ((S.grp m).centCard (g.val m))) = elemOne S := by
  have hcent : ∀ k : Nat, m ≤ k → (S.grp k).centCard (g.val k) = (S.grp m).centCard (g.val m) := by
    intro k hmk
    have hk : k = m + (k - m) := by omega
    rw [hk]
    apply centCard_eq_of_fiber_in_conjClass S g m (k - m) (g.val m)
    intro x hx
    let y := liftToElem S (m + (k - m)) x
    have hy_val : y.val (m + (k - m)) = x := liftToElem_val_self S (m + (k - m)) x
    have hy_m : y.val m = g.val m := by
      rw [← projIter_elem S y m (k - m), hy_val, hx]
    obtain ⟨h, hh⟩ := hopen y hy_m
    refine ⟨h.val (m + (k - m)), ?_⟩
    have hval := congrArg (fun z : Elem S => z.val (m + (k - m))) hh
    rw [hy_val] at hval
    exact hval
  refine ⟨hcent, ?_⟩
  apply elem_ext
  intro k
  rw [elemPow_val]
  by_cases hmk : m ≤ k
  · rw [← hcent k hmk]
    exact pow_fact_centCard_eq_one (S.grp k) (g.val k)
  · have hkm : m = k + (m - k) := by omega
    have hm_pow : finGrpPow (S.grp m) (g.val m) (fact ((S.grp m).centCard (g.val m))) = (S.grp m).one :=
      pow_fact_centCard_eq_one (S.grp m) (g.val m)
    have hproj := congrArg (projIter S k (m - k)) (hkm ▸ hm_pow)
    rw [projIter_pow, projIter_elem, projIter_one] at hproj
    have hcent_eq : ∀ {m1 m2 : Nat}, m1 = m2 →
        (S.grp m1).centCard (g.val m1) = (S.grp m2).centCard (g.val m2) := by
      intro m1 m2 h; cases h; rfl
    rw [hcent_eq hkm.symm] at hproj
    exact hproj

/-- Build an element of `Elem S` from a compatible sequence on a strictly increasing sequence of levels. -/
private def elemOfTower (S : ProfiniteSys) (lvl : Nat → Nat)
    (hlvl : ∀ n, lvl n < lvl (n + 1))
    (a : ∀ n, Fin (S.grp (lvl n)).card)
    (hcompat : ∀ n, projLe S (Nat.le_of_lt (hlvl n)) (a (n + 1)) = a n) :
    Elem S := by
  have hlvl_ge : ∀ n, n ≤ lvl n := by
    intro n; induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => have := hlvl n; omega
  exact
    { val := fun n => projLe S (hlvl_ge n) (a n)
      compat := fun n => by
        rw [projLe_succ_left S (hlvl_ge (n + 1)) (a (n + 1))]
        rw [← hcompat n, projLe_trans S (hlvl_ge n) (Nat.le_of_lt (hlvl n)) (a (n + 1))] }

private lemma elemOfTower_val_lvl (S : ProfiniteSys) (lvl : Nat → Nat)
    (hlvl : ∀ n, lvl n < lvl (n + 1))
    (a : ∀ n, Fin (S.grp (lvl n)).card)
    (hcompat : ∀ n, projLe S (Nat.le_of_lt (hlvl n)) (a (n + 1)) = a n)
    (n : Nat) :
    (elemOfTower S lvl hlvl a hcompat).val (lvl n) = a n := by
  have hlvl_mono : ∀ i j, i ≤ j → lvl i ≤ lvl j := by
    intro i j hij
    induction hij with
    | refl => exact Nat.le_refl _
    | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (hlvl _))
  have hcompat_le : ∀ i j (hij : i ≤ j), projLe S (hlvl_mono i j hij) (a j) = a i := by
    intro i j hij
    induction hij with
    | refl => exact projLe_refl S (lvl i) (a i)
    | step h ih =>
      rw [← ih, ← projLe_trans S (hlvl_mono i _ h) (Nat.le_of_lt (hlvl _)), hcompat]
  have hlvl_ge : ∀ k, k ≤ lvl k := by
    intro k; induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => have := hlvl k; omega
  exact hcompat_le n (lvl n) (hlvl_ge n)

private lemma part1b_torsion_free_not_covered (S : ProfiniteSys)
    (hinf : IsInfiniteSys S) (htf : IsTorsionFree S) :
    ¬ CoveredByCountableConj S := by
  rintro ⟨g, hcov⟩
  -- At each step (m, a, n), we can find m' > m and a' projecting to a such that a' ∉ Cl_{G_{m'}}((g n).val m')
  have hstep : ∀ (n m : Nat) (a : Fin (S.grp m).card),
      ∃ (m' : Nat) (hm : m < m') (a' : Fin (S.grp m').card),
        projIter S m (m' - m) ((Nat.add_sub_of_le (Nat.le_of_lt hm)).symm ▸ a') = a ∧
        ¬ (∃ h : Fin (S.grp m').card, (S.grp m').conj h ((g n).val m') = a') := by
    intro n m a
    apply Classical.byContradiction
    intro hno
    -- Then for every d ≥ 1, every x ∈ π_{m+d, m}⁻¹(a) is conjugate to (g n).val (m + d)
    have hfib : ∀ (d : Nat), 1 ≤ d → ∀ x : Fin (S.grp (m + d)).card,
        projIter S m d x = a →
        ∃ h : Fin (S.grp (m + d)).card, (S.grp (m + d)).conj h ((g n).val (m + d)) = x := by
      intro d hd x hx
      apply Classical.byContradiction
      intro hnot
      apply hno
      refine ⟨m + d, by omega, x, ?_, hnot⟩
      have hsub : m + d - m = d := by omega
      have hgen2 : ∀ {d1 : Nat} (h12 : d1 = d) (heq : m + d = m + d1),
          projIter S m d1 (heq ▸ x) = projIter S m d x := by
        intro d1 h12 heq; cases h12; rfl
      rw [hgen2 hsub, hx]
    -- Also for d = 0, a is conjugate to (g n).val m
    have hcent : ∀ k : Nat, m + 1 ≤ k →
        (S.grp k).centCard ((g n).val k) = (S.grp m).centCard ((g n).val m) := by
      intro k hmk
      have hk : k = m + (k - m) := by omega
      rw [hk]
      exact centCard_eq_of_fiber_in_conjClass S (g n) m (k - m) a (hfib (k - m) (by omega))
    -- Hence (g n)^(c!) = 1 where c = centCard ((g n).val m)
    have hpow : elemPow S (g n) (fact ((S.grp m).centCard ((g n).val m))) = elemOne S := by
      apply elem_ext
      intro k
      rw [elemPow_val]
      by_cases hmk : m + 1 ≤ k
      · rw [← hcent k hmk]
        exact pow_fact_centCard_eq_one (S.grp k) ((g n).val k)
      · have hkm : m + 1 = k + (m + 1 - k) := by omega
        have hm1 : finGrpPow (S.grp (m + 1)) ((g n).val (m + 1))
            (fact ((S.grp m).centCard ((g n).val m))) = (S.grp (m + 1)).one := by
          rw [← hcent (m + 1) (Nat.le_refl _)]
          exact pow_fact_centCard_eq_one (S.grp (m + 1)) ((g n).val (m + 1))
        have hproj := congrArg (projIter S k (m + 1 - k)) (hkm ▸ hm1)
        have h1 : ∀ {m' : Nat} (hm' : m + 1 = m') (u : Fin (S.grp (m + 1)).card) (r : Nat),
            finGrpPow (S.grp m') (hm' ▸ u) r = hm' ▸ finGrpPow (S.grp (m + 1)) u r := by
          intro m' hm' u r; cases hm'; rfl
        have h2 : ∀ {m' : Nat} (hm' : m + 1 = m'), (S.grp m').one = hm' ▸ (S.grp (m + 1)).one := by
          intro m' hm'; cases hm'; rfl
        have h3 : ∀ {m' : Nat} (hm' : m + 1 = m'), (g n).val m' = hm' ▸ (g n).val (m + 1) := by
          intro m' hm'; cases hm'; rfl
        rw [projIter_pow, projIter_elem, projIter_one] at hproj
        exact hproj
    -- Since S is torsion-free and 1 ≤ fact _, g n = elemOne S
    have hgn_one : g n = elemOne S := by
      apply Classical.byContradiction
      intro hne
      exact htf (g n) hne _ (fact_pos _) hpow
    -- Since S is infinite, pick k > m with |S.grp k| > |S.grp m|
    obtain ⟨k, hk_lt⟩ := hinf m
    have hmk : m < k := by
      by_cases hle : k ≤ m
      · -- If k ≤ m, then |S.grp m| = |S.grp k| * |ker| ≥ |S.grp k|, contradiction
        have hm_eq : m = k + (m - k) := by omega
        have hcard := card_eq_card_mul_ker S k (m - k)
        have hkp := kerList_length_pos S k (m - k)
        have hle_card : (S.grp k).card ≤ (S.grp (k + (m - k))).card := by
          rw [hcard]
          exact Nat.le_mul_of_pos_right _ hkp
        rw [← hm_eq] at hle_card
        omega
      · omega
    -- Then |ker(π_{k, m})| ≥ 2, so the fiber over a has ≥ 2 elements
    have hk_eq : k = m + (k - m) := by omega
    have hcard := card_eq_card_mul_ker S m (k - m)
    rw [hk_eq] at hk_lt
    have hker2 : 2 ≤ (kerList S m (k - m)).length := by
      have : (S.grp m).card < (S.grp m).card * (kerList S m (k - m)).length := hcard ▸ hk_lt
      apply Classical.byContradiction
      intro hlt2
      have hle1 : (kerList S m (k - m)).length ≤ 1 := by omega
      have := Nat.mul_le_mul_left (S.grp m).card hle1
      rw [Nat.mul_one] at this
      omega
    -- So the fiber over `a` has ≥ 2 elements, hence contains an element ≠ 1
    let fib := (List.finRange (S.grp (m + (k - m))).card).filter
      (fun x => decide (projIter S m (k - m) x = a))
    have hfib_len : 2 ≤ fib.length := by
      rw [fiber_length_eq_ker]; exact hker2
    have hfib_nd : fib.Nodup := (List.nodup_finRange _).filter _
    cases hfib_eq : fib with
    | nil => rw [hfib_eq] at hfib_len; simp at hfib_len
    | cons x₁ rest =>
      cases rest with
      | nil => rw [hfib_eq] at hfib_len; simp at hfib_len
      | cons x₂ _ =>
        rw [hfib_eq, List.nodup_cons] at hfib_nd
        have hne12 : x₁ ≠ x₂ := fun h => hfib_nd.1 (h ▸ List.mem_cons_self ..)
        have hx₁_mem : x₁ ∈ fib := hfib_eq ▸ List.mem_cons_self ..
        have hx₂_mem : x₂ ∈ fib := hfib_eq ▸ List.mem_cons_of_mem x₁ (List.mem_cons_self ..)
        simp only [fib, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hx₁_mem hx₂_mem
        obtain ⟨h₁, hh₁⟩ := hfib (k - m) (by omega) x₁ hx₁_mem
        obtain ⟨h₂, hh₂⟩ := hfib (k - m) (by omega) x₂ hx₂_mem
        have hg_val : (g n).val (m + (k - m)) = (S.grp (m + (k - m))).one := by
          rw [hgn_one]; rfl
        rw [hg_val, finGrp_conj_one] at hh₁ hh₂
        exact hne12 (hh₁.symm.trans hh₂)
  -- Build the tower recursively using Classical.choose
  let state : Nat → Σ m : Nat, Fin (S.grp m).card :=
    Nat.rec ⟨0, (S.grp 0).one⟩ (fun n prev =>
      let m' := Classical.choose (hstep n prev.1 prev.2)
      let h1 := Classical.choose_spec (hstep n prev.1 prev.2)
      let a' := Classical.choose (Classical.choose_spec h1)
      ⟨m', a'⟩)
  have hlt : ∀ n, (state n).1 < (state (n + 1)).1 := fun n =>
    Classical.choose (Classical.choose_spec (hstep n (state n).1 (state n).2))
  have hcomp : ∀ n, projLe S (Nat.le_of_lt (hlt n)) (state (n + 1)).2 = (state n).2 := fun n =>
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hstep n (state n).1 (state n).2)))).1
  have havoid : ∀ n, ¬ (∃ h : Fin (S.grp (state (n + 1)).1).card,
      (S.grp (state (n + 1)).1).conj h ((g n).val (state (n + 1)).1) = (state (n + 1)).2) := fun n =>
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hstep n (state n).1 (state n).2)))).2
  let x := elemOfTower S (fun n => (state n).1) hlt (fun n => (state n).2) hcomp
  obtain ⟨n, h, hh⟩ := hcov x
  apply havoid n
  refine ⟨h.val (state (n + 1)).1, ?_⟩
  have hv := congrArg (fun z : Elem S => z.val (state (n + 1)).1) hh
  rw [elemOfTower_val_lvl S (fun n => (state n).1) hlt (fun n => (state n).2) hcomp (n + 1)] at hv
  exact hv

/-!
## Part 2: Infinite Abelian Quotient Obstruction
-/

private lemma uncountable_of_infiniteSys (A : ProfiniteSys) (hinf : IsInfiniteSys A)
    (u : Nat → Elem A) : ∃ y : Elem A, ∀ n : Nat, y ≠ u n := by
  have hstep : ∀ (n m : Nat) (a : Fin (A.grp m).card),
      ∃ (m' : Nat) (hm : m < m') (a' : Fin (A.grp m').card),
        projIter A m (m' - m) ((Nat.add_sub_of_le (Nat.le_of_lt hm)).symm ▸ a') = a ∧
        a' ≠ (u n).val m' := by
    intro n m a
    obtain ⟨k, hk_lt⟩ := hinf m
    have hmk : m < k := by
      by_cases hle : k ≤ m
      · have hm_eq : m = k + (m - k) := by omega
        have hcard := card_eq_card_mul_ker A k (m - k)
        have hkp := kerList_length_pos A k (m - k)
        have hle_card : (A.grp k).card ≤ (A.grp (k + (m - k))).card := by
          rw [hcard]; exact Nat.le_mul_of_pos_right _ hkp
        rw [← hm_eq] at hle_card; omega
      · omega
    have hk_eq : k = m + (k - m) := by omega
    have hcard := card_eq_card_mul_ker A m (k - m)
    rw [hk_eq] at hk_lt
    have hker2 : 2 ≤ (kerList A m (k - m)).length := by
      have : (A.grp m).card < (A.grp m).card * (kerList A m (k - m)).length := hcard ▸ hk_lt
      apply Classical.byContradiction
      intro hlt2
      have hle1 : (kerList A m (k - m)).length ≤ 1 := by omega
      have := Nat.mul_le_mul_left (A.grp m).card hle1
      rw [Nat.mul_one] at this; omega
    let fib := (List.finRange (A.grp (m + (k - m))).card).filter
      (fun x => decide (projIter A m (k - m) x = a))
    have hfib_len : 2 ≤ fib.length := by rw [fiber_length_eq_ker]; exact hker2
    have hfib_nd : fib.Nodup := (List.nodup_finRange _).filter _
    cases hfib_eq : fib with
    | nil => rw [hfib_eq] at hfib_len; simp at hfib_len
    | cons x₁ rest =>
      cases rest with
      | nil => rw [hfib_eq] at hfib_len; simp at hfib_len
      | cons x₂ _ =>
        rw [hfib_eq, List.nodup_cons] at hfib_nd
        have hne12 : x₁ ≠ x₂ := fun h => hfib_nd.1 (h ▸ List.mem_cons_self ..)
        have hx₁_mem : x₁ ∈ fib := hfib_eq ▸ List.mem_cons_self ..
        have hx₂_mem : x₂ ∈ fib := hfib_eq ▸ List.mem_cons_of_mem x₁ (List.mem_cons_self ..)
        simp only [fib, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hx₁_mem hx₂_mem
        by_cases h1 : x₁ = (u n).val (m + (k - m))
        · have h2 : x₂ ≠ (u n).val (m + (k - m)) := fun h => hne12 (h1.trans h.symm)
          refine ⟨m + (k - m), by omega, x₂, ?_, h2⟩
          have hsub : m + (k - m) - m = k - m := by omega
          have hgen : ∀ {d1 : Nat} (h12 : d1 = k - m) (heq : m + (k - m) = m + d1),
              projIter A m d1 (heq ▸ x₂) = projIter A m (k - m) x₂ := by
            intro d1 h12 heq; cases h12; rfl
          rw [hgen hsub, hx₂_mem]
        · refine ⟨m + (k - m), by omega, x₁, ?_, h1⟩
          have hsub : m + (k - m) - m = k - m := by omega
          have hgen : ∀ {d1 : Nat} (h12 : d1 = k - m) (heq : m + (k - m) = m + d1),
              projIter A m d1 (heq ▸ x₁) = projIter A m (k - m) x₁ := by
            intro d1 h12 heq; cases h12; rfl
          rw [hgen hsub, hx₁_mem]
  let state : Nat → Σ m : Nat, Fin (A.grp m).card :=
    Nat.rec ⟨0, (A.grp 0).one⟩ (fun n prev =>
      let m' := Classical.choose (hstep n prev.1 prev.2)
      let h1 := Classical.choose_spec (hstep n prev.1 prev.2)
      let a' := Classical.choose (Classical.choose_spec h1)
      ⟨m', a'⟩)
  have hlt : ∀ n, (state n).1 < (state (n + 1)).1 := fun n =>
    Classical.choose (Classical.choose_spec (hstep n (state n).1 (state n).2))
  have hcomp : ∀ n, projLe A (Nat.le_of_lt (hlt n)) (state (n + 1)).2 = (state n).2 := fun n =>
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hstep n (state n).1 (state n).2)))).1
  have havoid : ∀ n, (state (n + 1)).2 ≠ (u n).val (state (n + 1)).1 := fun n =>
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hstep n (state n).1 (state n).2)))).2
  refine ⟨elemOfTower A (fun n => (state n).1) hlt (fun n => (state n).2) hcomp, fun n heq => ?_⟩
  have hv := congrArg (fun z : Elem A => z.val (state (n + 1)).1) heq
  rw [elemOfTower_val_lvl A (fun n => (state n).1) hlt (fun n => (state n).2) hcomp (n + 1)] at hv
  exact havoid n hv

private lemma part2_abelian_quotient (S A : ProfiniteSys) (hinf : IsInfiniteSys A)
    (hab : IsAbelianSys A)
    (hf : ∃ f : Elem S → Elem A,
      (∀ x y, f (elemMul S x y) = elemMul A (f x) (f y)) ∧
      (∀ y, ∃ x, f x = y)) :
    ¬ CoveredByCountableConj S := by
  obtain ⟨f, hfmul, hfsurj⟩ := hf
  rintro ⟨g, hcov⟩
  -- f(elemOne S) = elemOne A and f(elemInv S h) = elemInv A (f h)
  have hfone : f (elemOne S) = elemOne A := by
    apply elem_ext; intro n
    have h1 : f (elemMul S (elemOne S) (elemOne S)) = f (elemOne S) := by
      congr 1; apply elem_ext; intro k; exact (S.grp k).one_mul _
    rw [hfmul] at h1
    have h2 := congrArg (fun z : Elem A => z.val n) h1
    apply finGrp_mul_right_cancel (A.grp n) (c := (f (elemOne S)).val n)
    dsimp [elemOne]; rw [(A.grp n).one_mul]; exact h2
  have hfinv : ∀ h : Elem S, f (elemInv S h) = elemInv A (f h) := by
    intro h; apply elem_ext; intro n
    have h1 : f (elemMul S (elemInv S h) h) = f (elemOne S) := by
      congr 1; apply elem_ext; intro k; exact (S.grp k).inv_mul _
    rw [hfmul, hfone] at h1
    have h2 := congrArg (fun z : Elem A => z.val n) h1
    apply finGrp_mul_right_cancel (A.grp n) (c := (f h).val n)
    dsimp [elemInv]; rw [(A.grp n).inv_mul]; exact h2
  obtain ⟨y, hy⟩ := uncountable_of_infiniteSys A hinf (fun n => f (g n))
  obtain ⟨x, hfx⟩ := hfsurj y
  obtain ⟨n, h, hh⟩ := hcov x
  apply hy n
  rw [← hfx, ← hh]
  dsimp [elemConj]
  rw [hfmul, hfmul, hfinv]
  apply elem_ext; intro k
  dsimp [elemMul, elemInv]
  rw [hab k ((f h).val k) ((f (g n)).val k), (A.grp k).mul_assoc, (A.grp k).mul_inv, (A.grp k).mul_one]

/-!
## Part 3: Pro-3 Dihedral Group `D_{3^∞}` (`dih3Sys`)
-/

private lemma dihMk_div {N s x : Nat} (hN : 0 < N) (hs : s < 2) (hx : x < N) :
    (dihMk N s x hs hx).val / N = s := by
  dsimp [dihMk]
  rw [Nat.mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt hx, Nat.add_zero]

private lemma dihMk_mod {N s x : Nat} (hs : s < 2) (hx : x < N) :
    (dihMk N s x hs hx).val % N = x := by
  dsimp [dihMk]
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]

private lemma dihGrp_mul_div (N : Nat) (hN : 0 < N) (a b : Fin (dihGrp N hN).card) :
    ((dihGrp N hN).mul a b).val / N = (a.val / N + b.val / N) % 2 := by
  dsimp only [dihGrp]
  exact dihMk_div hN _ _

private lemma dihGrp_mul_mod (N : Nat) (hN : 0 < N) (a b : Fin (dihGrp N hN).card) :
    ((dihGrp N hN).mul a b).val % N =
      if a.val / N = 0 then (a.val % N + b.val % N) % N
      else (a.val % N + (N - b.val % N % N)) % N := by
  dsimp only [dihGrp]
  exact dihMk_mod _ _

private lemma dihGrp_inv_div (N : Nat) (hN : 0 < N) (a : Fin (dihGrp N hN).card) :
    ((dihGrp N hN).inv a).val / N = a.val / N := by
  dsimp only [dihGrp]
  exact dihMk_div hN _ _

private lemma dihGrp_inv_mod (N : Nat) (hN : 0 < N) (a : Fin (dihGrp N hN).card) :
    ((dihGrp N hN).inv a).val % N =
      if a.val / N = 0 then (N - a.val % N) % N else a.val % N := by
  dsimp only [dihGrp]
  exact dihMk_mod _ _

/-- Conjugation in `D_{2N}` preserves the sign bit `a.val / N`. -/
private lemma dihGrp_conj_sign (N : Nat) (hN : 0 < N) (h a : Fin (dihGrp N hN).card) :
    ((dihGrp N hN).conj h a).val / N = a.val / N := by
  have ha_isLt : a.val < 2 * N := a.isLt
  have ha_lt : a.val / N < 2 := Nat.div_lt_of_lt_mul (by omega)
  dsimp only [FinGrp.conj]
  rw [dihGrp_mul_div, dihGrp_mul_div, dihGrp_inv_div]
  have hh0 : 0 ≤ h.val / N := Nat.zero_le _
  have ha0 : 0 ≤ a.val / N := Nat.zero_le _
  omega

private lemma dih3_sign_compat (x : Elem dih3Sys) (n : Nat) :
    (x.val (n + 1)).val / 3 ^ (n + 2) = (x.val n).val / 3 ^ (n + 1) := by
  have hc := congrArg (fun z : Fin (dih3Sys.grp n).card => z.val / 3 ^ (n + 1)) (x.compat n)
  dsimp [dih3Sys] at hc
  rw [dihMk_div (Nat.pow_pos (by decide)) _ _] at hc
  exact hc

private lemma dih3_sign_const (x : Elem dih3Sys) (n : Nat) :
    (x.val n).val / 3 ^ (n + 1) = (x.val 0).val / 3 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [dih3_sign_compat, ih]

private lemma pow3_odd (n : Nat) : 3 ^ n % 2 = 1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

private lemma dih3_open_conj : HasOpenConjClass dih3Sys dih3Flip 0 := by
  intro x hx0
  -- x has sign bit 1 at every level n
  have hsign : ∀ n, (x.val n).val / 3 ^ (n + 1) = 1 := by
    intro n
    rw [dih3_sign_const, hx0]
    decide
  -- Define h = (0, r_n) where r_n = (x_n * ((3^{n+1} + 1) / 2)) % 3^{n+1}
  -- so 2 * r_n ≡ x_n (mod 3^{n+1})
  let r : Nat → Nat := fun n =>
    let N := 3 ^ (n + 1)
    let xn := (x.val n).val % N
    (xn * ((N + 1) / 2)) % N
  have h2r : ∀ n, (2 * r n) % 3 ^ (n + 1) = (x.val n).val % 3 ^ (n + 1) := by
    intro n
    let N := 3 ^ (n + 1)
    have hN : 0 < N := Nat.pow_pos (by decide)
    have hodd : N % 2 = 1 := pow3_odd (n + 1)
    have h2inv : 2 * ((N + 1) / 2) = N + 1 := by omega
    dsimp [r]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hmul : 2 * ((x.val n).val % N * ((N + 1) / 2)) = (x.val n).val % N * (N + 1) := by
      rw [← Nat.mul_assoc, Nat.mul_comm 2 ((x.val n).val % N), Nat.mul_assoc, h2inv]
    rw [hmul, Nat.mul_add, Nat.mul_one, Nat.add_mod, Nat.mul_mod_left, Nat.zero_add,
      Nat.mod_mod, Nat.mod_eq_of_lt (Nat.mod_lt _ hN)]
  have hr_compat : ∀ n, r (n + 1) % 3 ^ (n + 1) = r n := by
    intro n
    let N := 3 ^ (n + 1)
    let M := 3 ^ (n + 2)
    have hN : 0 < N := Nat.pow_pos (by decide)
    have hM : 0 < M := Nat.pow_pos (by decide)
    have hdvd : N ∣ M := ⟨3, by dsimp [N, M]; rw [Nat.pow_succ]⟩
    have hx_compat : (x.val (n + 1)).val % M % N = (x.val n).val % N := by
      have hc := congrArg (fun z : Fin (dih3Sys.grp n).card => z.val % N) (x.compat n)
      dsimp [dih3Sys] at hc
      rw [dihMk_mod _ _] at hc
      exact hc
    have h2eq : (2 * (r (n + 1) % N)) % N = (2 * r n) % N := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      have h1 : (2 * r (n + 1)) % M % N = (2 * r (n + 1)) % N := Nat.mod_mod_of_dvd _ hdvd
      rw [← h1, h2r (n + 1), hx_compat, ← h2r n]
    have hr1_lt : r (n + 1) % N < N := Nat.mod_lt _ hN
    have hr0_lt : r n < N := Nat.mod_lt _ hN
    -- Since N is odd and 2 * a ≡ 2 * b (mod N) with a, b < N, we get a = b!
    have hodd : N % 2 = 1 := pow3_odd (n + 1)
    have hcancel2 : ∀ u v : Nat, u < N → v < N → u ≤ v → (2 * u) % N = (2 * v) % N → u = v := by
      intro u v hu hv huv h2
      have hdiff : (2 * (v - u)) % N = 0 := by
        have hsum : 2 * v = 2 * u + 2 * (v - u) := by omega
        rw [hsum, Nat.add_mod] at h2
        have hlt1 : (2 * u) % N < N := Nat.mod_lt _ hN
        have hlt2 : (2 * (v - u)) % N < N := Nat.mod_lt _ hN
        by_cases hs : (2 * u) % N + (2 * (v - u)) % N < N
        · rw [Nat.mod_eq_of_lt hs] at h2; omega
        · have heq_s : (2 * u) % N + (2 * (v - u)) % N = N + ((2 * u) % N + (2 * (v - u)) % N - N) := by omega
          have hlt_s : (2 * u) % N + (2 * (v - u)) % N - N < N := by omega
          rw [heq_s, Nat.add_mod_left, Nat.mod_eq_of_lt hlt_s] at h2
          omega
      obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hdiff
      have ht0 : t = 0 := by
        by_cases h0 : t = 0
        · exact h0
        · by_cases h1 : t = 1
          · rw [h1, Nat.mul_one] at ht; omega
          · have : N * 2 ≤ N * t := Nat.mul_le_mul_left N (by omega)
            omega
      rw [ht0, Nat.mul_zero] at ht; omega
    by_cases hle : r n ≤ r (n + 1) % N
    · exact (hcancel2 (r n) (r (n + 1) % N) hr0_lt hr1_lt hle h2eq.symm).symm
    · exact hcancel2 (r (n + 1) % N) (r n) hr1_lt hr0_lt (by omega) h2eq
  let h : Elem dih3Sys :=
    { val := fun n => dihMk (3 ^ (n + 1)) 0 (r n) (by decide) (Nat.mod_lt _ (Nat.pow_pos (by decide)))
      compat := fun n => by
        apply Fin.ext
        dsimp only [dih3Sys, dihMk]
        have hM : 0 < 3 ^ (n + 2) := Nat.pow_pos (by decide)
        have hrM : r (n + 1) < 3 ^ (n + 2) := Nat.mod_lt _ hM
        rw [Nat.zero_mul, Nat.zero_add, Nat.div_eq_of_lt hrM, Nat.mod_eq_of_lt hrM, hr_compat n,
          Nat.zero_mul, Nat.zero_add] }
  refine ⟨h, elem_ext fun n => ?_⟩
  apply Fin.ext
  let N := 3 ^ (n + 1)
  have hN : 0 < N := Nat.pow_pos (by decide)
  have hrN : r n < N := Nat.mod_lt _ hN
  let hn : Fin (dihGrp N hN).card := h.val n
  let fn : Fin (dihGrp N hN).card := dih3Flip.val n
  have hdiv : ((dihGrp N hN).conj hn fn).val / N = 1 := by
    rw [dihGrp_conj_sign]
    exact dihMk_div hN (by decide) hN
  have hmod : ((dihGrp N hN).conj hn fn).val % N = (x.val n).val % N := by
    dsimp only [FinGrp.conj]
    rw [dihGrp_mul_mod, dihGrp_mul_div, dihGrp_mul_mod, dihGrp_inv_mod]
    have hh_div : hn.val / N = 0 := dihMk_div hN (by decide) hrN
    have hh_mod : hn.val % N = r n := dihMk_mod (by decide) hrN
    have hf_div : fn.val / N = 1 := dihMk_div hN (by decide) hN
    have hf_mod : fn.val % N = 0 := dihMk_mod (by decide) hN
    rw [hh_div, hh_mod, hf_div, hf_mod]
    simp only [↓reduceIte, Nat.zero_add, Nat.add_zero]
    have h10 : (1 % 2 = 0) ↔ False := by decide
    simp only [h10, ↓reduceIte, Nat.mod_mod, Nat.mod_eq_of_lt hrN]
    have hsub_inv : (r n + (N - (N - r n) % N)) % N = (2 * r n) % N := by
      by_cases hr0 : r n = 0
      · rw [hr0]; simp
      · have hlt : N - r n < N := by omega
        rw [Nat.mod_eq_of_lt hlt]
        have : N - (N - r n) = r n := by omega
        rw [this, Nat.two_mul]
    rw [hsub_inv, h2r n]
  have hL_dm := (Nat.div_add_mod ((dihGrp N hN).conj hn fn).val N).symm
  have hR_dm := (Nat.div_add_mod (x.val n).val N).symm
  change ((dihGrp N hN).conj hn fn).val = (x.val n).val
  rw [hL_dm, hR_dm, hdiv, hmod, hsign n]

/-- Conjugating a rotation `(0, a)` in `D_{2N}` yields either `(0, a)` or `(0, (N - a) % N)`. -/
private lemma dihGrp_conj_rot (N : Nat) (hN : 0 < N) (h a : Fin (dihGrp N hN).card)
    (ha : a.val / N = 0) :
    ((dihGrp N hN).conj h a).val = a.val ∨
    ((dihGrp N hN).conj h a).val = (N - a.val % N) % N := by
  have ha_lt : a.val < N := by
    have := Nat.div_add_mod a.val N
    rw [ha, Nat.mul_zero, Nat.zero_add] at this
    rw [← this]; exact Nat.mod_lt _ hN
  have ha_mod : a.val % N = a.val := Nat.mod_eq_of_lt ha_lt
  have hh_isLt : h.val < 2 * N := h.isLt
  have hh_lt : h.val / N < 2 := Nat.div_lt_of_lt_mul (by omega)
  have hm_lt : h.val % N < N := Nat.mod_lt _ hN
  have hdiv : ((dihGrp N hN).conj h a).val / N = 0 := by
    rw [dihGrp_conj_sign, ha]
  have hval : ((dihGrp N hN).conj h a).val = ((dihGrp N hN).conj h a).val % N := by
    have := Nat.div_add_mod ((dihGrp N hN).conj h a).val N
    rw [hdiv, Nat.mul_zero, Nat.zero_add] at this
    exact this.symm
  rw [hval]
  dsimp only [FinGrp.conj]
  rw [dihGrp_mul_mod, dihGrp_mul_div, dihGrp_mul_mod, dihGrp_inv_mod, ha, ha_mod, Nat.add_zero]
  by_cases hs : h.val / N = 0
  · left
    simp only [hs, ↓reduceIte, Nat.zero_mod]
    rw [Nat.add_mod ((h.val % N + a.val) % N), Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
    have heq : h.val % N + a.val + (N - h.val % N) = N + a.val := by omega
    rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt ha_lt]
  · right
    have hh0 : 0 ≤ h.val / N := Nat.zero_le _
    have hs1 : h.val / N = 1 := by omega
    rw [hs1]
    have h10 : (1 = 0) ↔ False := by decide
    simp only [h10, ↓reduceIte, Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hm_lt]
    rw [Nat.add_mod ((h.val % N + (N - a.val)) % N), Nat.mod_mod, ← Nat.add_mod]
    have heq : h.val % N + (N - a.val) + (N - h.val % N) = N + (N - a.val) := by omega
    rw [heq, Nat.add_mod_left]

private lemma dih3_not_covered : ¬ CoveredByCountableConj dih3Sys := by
  rintro ⟨g, hcov⟩
  -- Build a compatible sequence of rotations x_n < 3^{n+1} such that
  -- x_{n+1} ∉ { (g n).val (n+1) % 3^{n+2}, (3^{n+2} - (g n).val (n+1) % 3^{n+2}) % 3^{n+2} }
  have hstep : ∀ (n : Nat) (a : Nat), a < 3 ^ (n + 1) →
      ∃ b : Nat, b < 3 ^ (n + 2) ∧ b % 3 ^ (n + 1) = a ∧
        b ≠ ((g n).val (n + 1)).val ∧
        b ≠ (3 ^ (n + 2) - ((g n).val (n + 1)).val % 3 ^ (n + 2)) % 3 ^ (n + 2) := by
    intro n a ha
    let N := 3 ^ (n + 1)
    let M := 3 ^ (n + 2)
    have hMN : M = N * 3 := Nat.pow_succ 3 (n + 1)
    let c₁ := ((g n).val (n + 1)).val
    let c₂ := (M - ((g n).val (n + 1)).val % M) % M
    -- The three candidates a, a + N, a + 2*N are all < M, distinct, and ≡ a (mod N)
    have hNpos : 0 < N := Nat.pow_pos (by decide)
    by_cases h01 : a = c₁
    · by_cases h12 : a + N = c₂
      · refine ⟨a + 2 * N, by omega, ?_, fun h => by dsimp only [c₁, N] at h01 h; omega,
          fun h => by dsimp only [c₂, M, N] at h12 h; omega⟩
        rw [Nat.mul_comm 2 N, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
      · exact ⟨a + N, by omega, by rw [Nat.add_mod_right, Nat.mod_eq_of_lt ha],
          fun h => by dsimp only [c₁, N] at h01 h; omega, h12⟩
    · by_cases h02 : a = c₂
      · by_cases h11 : a + N = c₁
        · refine ⟨a + 2 * N, by omega, ?_, fun h => by dsimp only [c₁, N] at h11 h; omega,
            fun h => by dsimp only [c₂, M, N] at h02 h; omega⟩
          rw [Nat.mul_comm 2 N, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
        · exact ⟨a + N, by omega, by rw [Nat.add_mod_right, Nat.mod_eq_of_lt ha],
            h11, fun h => by dsimp only [c₂, M, N] at h02 h; omega⟩
      · exact ⟨a, by omega, Nat.mod_eq_of_lt ha, h01, h02⟩
  let seq : ∀ n : Nat, { a : Nat // a < 3 ^ (n + 1) } :=
    Nat.rec ⟨0, by decide⟩ (fun n prev =>
      let b := Classical.choose (hstep n prev.1 prev.2)
      let hb := Classical.choose_spec (hstep n prev.1 prev.2)
      ⟨b, hb.1⟩)
  let x : Elem dih3Sys :=
    { val := fun n => dihMk (3 ^ (n + 1)) 0 (seq n).1 (by decide) (seq n).2
      compat := fun n => by
        apply Fin.ext
        dsimp only [dih3Sys, dihMk]
        have hM : 0 < 3 ^ (n + 2) := Nat.pow_pos (by decide)
        rw [Nat.zero_mul, Nat.zero_add, Nat.div_eq_of_lt (seq (n + 1)).2,
          Nat.mod_eq_of_lt (seq (n + 1)).2, Nat.zero_mul, Nat.zero_add, Nat.zero_add]
        exact (Classical.choose_spec (hstep n (seq n).1 (seq n).2)).2.1 }
  obtain ⟨n, h, hh⟩ := hcov x
  have hv := congrArg (fun z : Elem dih3Sys => z.val (n + 1)) hh
  -- x.val (n + 1) has sign 0, so (g n).val (n + 1) must also have sign 0
  have hgn_sign : ((g n).val (n + 1)).val / 3 ^ (n + 2) = 0 := by
    have hM : 0 < 3 ^ (n + 2) := Nat.pow_pos (by decide)
    have hxs : (x.val (n + 1)).val / 3 ^ (n + 2) = 0 :=
      dihMk_div hM (by decide) (seq (n + 1)).2
    have hcs : ((dihGrp (3 ^ (n + 2)) hM).conj (h.val (n + 1)) ((g n).val (n + 1))).val / 3 ^ (n + 2) =
        ((g n).val (n + 1)).val / 3 ^ (n + 2) :=
      dihGrp_conj_sign (3 ^ (n + 2)) hM (h.val (n + 1)) ((g n).val (n + 1))
    rw [← hcs]
    have hv' : (dihGrp (3 ^ (n + 2)) hM).conj (h.val (n + 1)) ((g n).val (n + 1)) = x.val (n + 1) := hv
    rw [hv', hxs]
  have hconj := dihGrp_conj_rot (3 ^ (n + 2)) (Nat.pow_pos (by decide))
    (h.val (n + 1)) ((g n).val (n + 1)) hgn_sign
  have hxval : (x.val (n + 1)).val = (seq (n + 1)).1 := by
    dsimp [x, dihMk]; omega
  have hconj' : (seq (n + 1)).1 = ((g n).val (n + 1)).val ∨
      (seq (n + 1)).1 = (3 ^ (n + 2) - ((g n).val (n + 1)).val % 3 ^ (n + 2)) % 3 ^ (n + 2) := by
    rw [← hxval, ← hv]; exact hconj
  have havoid := (Classical.choose_spec (hstep n (seq n).1 (seq n).2)).2.2
  rcases hconj' with h1 | h2
  · exact havoid.1 h1
  · exact havoid.2 h2

/-!
## Part 4: Infinite Direct Product Obstruction
-/

private lemma pairSnd_pairMk (G H : FinGrp) (q : Fin G.card) (r : Fin H.card) :
    pairSnd G H (pairMk G H q r) = r := by
  apply Fin.ext; dsimp only [pairSnd, pairMk]
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]

private lemma pairFst_pairMk (G H : FinGrp) (q : Fin G.card) (r : Fin H.card) :
    pairFst G H (pairMk G H q r) = q := by
  apply Fin.ext; dsimp only [pairFst, pairMk]
  rw [Nat.mul_comm, Nat.mul_add_div H.card_pos, Nat.div_eq_of_lt r.isLt, Nat.add_zero]

private lemma pairSnd_conj (G H : FinGrp) (h g : Fin (pairFinGrp G H).card) :
    pairSnd G H ((pairFinGrp G H).conj h g) = H.conj (pairSnd G H h) (pairSnd G H g) := by
  dsimp only [FinGrp.conj, pairFinGrp]
  rw [pairSnd_pairMk, pairSnd_pairMk, pairSnd_pairMk]

private lemma part4_prod_not_covered (F : Nat → FinGrp) (hF : ∀ k, 2 ≤ (F k).card) :
    ¬ CoveredByCountableConj (prodSys F) := by
  rintro ⟨g, hcov⟩
  -- For each k, pick a non-identity element in F k
  have hne_one : ∀ k, ∃ e : Fin (F k).card, e ≠ (F k).one := by
    intro k
    have hk : 2 ≤ (F k).card := hF k
    by_cases h0 : (⟨0, by omega⟩ : Fin (F k).card) = (F k).one
    · refine ⟨⟨1, by omega⟩, fun h => ?_⟩
      have := congrArg Fin.val (h.trans h0.symm)
      simp at this
    · exact ⟨⟨0, by omega⟩, h0⟩
  -- Define coordinate x_k avoiding the conjugacy class of (g k)_k
  let coord : ∀ k, Fin (F k).card := fun k =>
    let gk := pairSnd (prodFinGrp F k) (F k) ((g k).val (k + 1))
    if gk = (F k).one then Classical.choose (hne_one k) else (F k).one
  let headVal : ∀ n, Fin (prodFinGrp F n).card :=
    Nat.rec (prodFinGrp F 0).one (fun n prev => pairMk (prodFinGrp F n) (F n) prev (coord n))
  let x : Elem (prodSys F) :=
    { val := headVal
      compat := fun n => pairFst_pairMk (prodFinGrp F n) (F n) (headVal n) (coord n) }
  obtain ⟨k, h, hh⟩ := hcov x
  let hk : Fin (pairFinGrp (prodFinGrp F k) (F k)).card := h.val (k + 1)
  let gk : Fin (pairFinGrp (prodFinGrp F k) (F k)).card := (g k).val (k + 1)
  have hv : pairSnd (prodFinGrp F k) (F k) ((pairFinGrp (prodFinGrp F k) (F k)).conj hk gk) =
      pairSnd (prodFinGrp F k) (F k) (x.val (k + 1)) :=
    congrArg (fun z : Elem (prodSys F) => pairSnd (prodFinGrp F k) (F k) (z.val (k + 1))) hh
  rw [pairSnd_conj (prodFinGrp F k) (F k) hk gk] at hv
  have hxk : pairSnd (prodFinGrp F k) (F k) (x.val (k + 1)) = coord k :=
    pairSnd_pairMk (prodFinGrp F k) (F k) (headVal k) (coord k)
  rw [hxk] at hv
  dsimp only [coord] at hv
  by_cases hgk : pairSnd (prodFinGrp F k) (F k) ((g k).val (k + 1)) = (F k).one
  · simp only [hgk, ↓reduceIte] at hv
    have hgk' : pairSnd (prodFinGrp F k) (F k) gk = (F k).one := hgk
    rw [hgk', finGrp_conj_one] at hv
    exact Classical.choose_spec (hne_one k) hv.symm
  · simp only [hgk, ↓reduceIte] at hv
    apply hgk
    have h1 := congrArg ((F k).conj ((F k).inv (pairSnd (prodFinGrp F k) (F k) hk))) hv
    rw [finGrp_conj_inv_cancel, finGrp_conj_one] at h1
    exact h1

/-!
## Part 5: Chebotarev Density vs. Full Coverage (`z2Sys`)
-/

private lemma z2_dense : ConjUnionDense z2Sys natToZ2 := by
  intro m x
  refine ⟨(x.val m).val, natToZ2 (x.val m).val, ⟨elemOne z2Sys, ?_⟩, ?_⟩
  · apply elem_ext; intro n
    exact finGrp_one_conj (z2Sys.grp n) _
  · apply Fin.ext
    dsimp [natToZ2]
    exact Nat.mod_eq_of_lt (x.val m).isLt

private lemma z2_infinite : IsInfiniteSys z2Sys := by
  intro n
  refine ⟨n + 1, ?_⟩
  dsimp [z2Sys, cyclicGrp]
  rw [Nat.pow_succ]
  have : 0 < 2 ^ (n + 1) := Nat.pow_pos (by decide)
  omega

private lemma z2_abelian : IsAbelianSys z2Sys := by
  intro n a b
  apply Fin.ext
  dsimp [z2Sys, cyclicGrp]
  rw [Nat.add_comm]

private lemma z2_not_covered : ¬ CoveredByCountableConj z2Sys :=
  part2_abelian_quotient z2Sys z2Sys z2_infinite z2_abelian ⟨id, fun _ _ => rfl, fun y => ⟨y, rfl⟩⟩

/-!
## Main Theorem
-/

end OMA.S_mo_444915

theorem OMA.solution : type_of% @OMA.S_mo_444915.main := by
  refine ⟨⟨OMA.S_mo_444915.part1a_open_conj_rigidity, OMA.S_mo_444915.part1b_torsion_free_not_covered⟩,
    OMA.S_mo_444915.part2_abelian_quotient,
    ⟨OMA.S_mo_444915.dih3_open_conj, OMA.S_mo_444915.dih3_not_covered⟩,
    OMA.S_mo_444915.part4_prod_not_covered,
    ⟨OMA.S_mo_444915.z2_dense, fun h => OMA.S_mo_444915.z2_not_covered ⟨OMA.S_mo_444915.natToZ2, h⟩,
      OMA.S_mo_444915.z2_not_covered⟩⟩
