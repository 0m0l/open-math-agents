import OMAStatements.S_mo_262820
import Mathlib

-- Credit: @pankajarm


namespace X322A
open OMA.S_mo_262820

def acg {M : Type} (z : M) (add : M → M → M) (neg : M → M) (h : IsAbGroup M z add neg) :
    AddCommGroup M where
  add := add
  zero := z
  neg := neg
  add_assoc := h.1
  zero_add := h.2.2.1
  add_zero := fun x => by
    show add x z = x
    rw [h.2.1]; exact h.2.2.1 x
  add_comm := h.2.1
  neg_add_cancel := h.2.2.2
  nsmul := @nsmulRec M ⟨z⟩ ⟨add⟩
  zsmul := @zsmulRec M ⟨z⟩ ⟨add⟩ ⟨neg⟩ (@nsmulRec M ⟨z⟩ ⟨add⟩)
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl

def grp {G : Type} (e : G) (mul : G → G → G) (inv : G → G) (h : IsGroup G e mul inv) :
    Group G where
  mul := mul
  one := e
  inv := inv
  mul_assoc := h.1
  one_mul := h.2.1
  mul_one := h.2.2.1
  inv_mul_cancel := h.2.2.2.1

theorem finSum_eq {M : Type} [AddCommGroup M] : ∀ {m : ℕ} (f : Fin m → M),
    finSum (0 : M) (· + ·) f = ∑ i, f i
  | 0, f => by simp [finSum]
  | m + 1, f => by
    rw [Fin.sum_univ_succ, finSum, finSum_eq]
    rfl

theorem altSign_eq {M : Type} [AddCommGroup M] (k : ℕ) (x : M) :
    altSign Neg.neg k x = ((-1 : ℤ) ^ k) • x := by
  unfold altSign
  rcases Nat.even_or_odd k with hk | hk
  · have : k % 2 = 0 := Nat.even_iff.mp hk
    simp [this, hk.neg_one_pow]
  · have : k % 2 = 1 := Nat.odd_iff.mp hk
    simp [this, hk.neg_one_pow]

theorem cob_eq {G M : Type} [AddCommGroup M] (mulG : G → G → G) (n : ℕ) (f : Cochain G M n)
    (g : Fin (n + 1) → G) :
    coboundary mulG (0 : M) (· + ·) Neg.neg n f g =
      ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) • f (barFace mulG n i g) := by
  unfold coboundary
  rw [finSum_eq]
  simp only [altSign_eq]

theorem barFace_zero {G : Type} (mulG : G → G → G) (n : ℕ) (g : Fin (n + 1) → G) :
    barFace mulG n 0 g = fun j => g j.succ := by
  funext j; simp [barFace]; rfl

theorem barFace_succ {G : Type} (mulG : G → G → G) (n : ℕ) (j : Fin (n + 1))
    (g : Fin (n + 1) → G) :
    barFace mulG n j.succ g = Fin.contractNth j mulG g := by
  funext k
  unfold barFace Fin.contractNth
  simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
  by_cases h1 : (k : ℕ) < j
  · rw [if_pos (by omega), if_pos h1]; rfl
  · by_cases h2 : (k : ℕ) = j
    · rw [if_neg (by omega), if_pos (by omega), if_neg h1, if_pos h2]; rfl
    · rw [if_neg (by omega), if_neg (by omega), if_neg h1, if_neg h2]; rfl

theorem cob_ml {G M : Type} [AddCommGroup M] (mulG : G → G → G) (n : ℕ) (f : Cochain G M n)
    (g : Fin (n + 1) → G) :
    coboundary mulG (0 : M) (· + ·) Neg.neg n f g =
      f (fun i => g i.succ) + ∑ j : Fin (n + 1), ((-1 : ℤ) ^ ((j : ℕ) + 1)) •
        f (Fin.contractNth j mulG g) := by
  rw [cob_eq, Fin.sum_univ_succ, barFace_zero]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, barFace_succ]

theorem dd_zero {G M : Type} [Group G] [AddCommGroup M] (n : ℕ) (f : Cochain G M n)
    (g : Fin (n + 2) → G) :
    coboundary (· * ·) (0 : M) (· + ·) Neg.neg (n + 1)
      (coboundary (· * ·) (0 : M) (· + ·) Neg.neg n f) g = 0 := by
  have h := groupCohomology.inhomogeneousCochains.d_comp_d n (Rep.trivial ℤ G M)
  have h2 := congrArg (fun φ => φ.hom f g) h
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, inhomogeneousCochains.d_hom_apply,
    Representation.trivial_apply, ModuleCat.hom_zero, LinearMap.zero_apply, Pi.zero_apply] at h2
  simp only [cob_ml]
  simp only [smul_add] at h2 ⊢
  exact h2.trans rfl

def bf {G : Type} (mulG : G → G → G) (n : Nat) (i : ℕ)
    (g : Fin (n + 1) → G) (j : Fin n) : G :=
  if i = 0 then
    g ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
  else if j.1 + 1 < i then
    g ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self n)⟩
  else if j.1 + 1 = i then
    mulG (g ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self n)⟩)
         (g ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)
  else
    g ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩

theorem cob_range {G M : Type} [AddCommGroup M] (mulG : G → G → G) (n : ℕ) (f : Cochain G M n)
    (g : Fin (n + 1) → G) :
    coboundary mulG (0 : M) (· + ·) Neg.neg n f g =
      ∑ i ∈ Finset.range (n + 2), ((-1 : ℤ) ^ i) • f (bf mulG n i g) := by
  rw [cob_eq]
  exact Fin.sum_univ_eq_sum_range (fun i => ((-1 : ℤ) ^ i) • f (bf mulG n i g)) (n + 2)

section tup
variable {G : Type} (mulG : G → G → G) (p q : ℕ) (g : Fin (p + q + 1) → G)

theorem T1 (i : ℕ) (hi : i ≤ p) :
    takeTuple p q (bf mulG (p + q) i g) =
      bf mulG p i (takeTuple (p + 1) q (fun k => g ⟨k.1, by omega⟩)) := by
  funext x
  simp only [bf, takeTuple]
  all_goals (split_ifs <;> first | (exfalso; omega) | rfl | (congr 1; apply Fin.ext; (try simp only [Fin.val_mk]); omega) | (congr 1 <;> (congr 1; apply Fin.ext; (try simp only [Fin.val_mk]); omega)))

theorem T2 (i : ℕ) (hi : i ≤ p) :
    dropTuple p q (bf mulG (p + q) i g) = dropTuple (p + 1) q (fun k => g ⟨k.1, by omega⟩) := by
  funext x
  simp only [bf, dropTuple]
  all_goals (split_ifs <;> first | (exfalso; omega) | rfl | (congr 1; apply Fin.ext; (try simp only [Fin.val_mk]); omega) | (congr 1 <;> (congr 1; apply Fin.ext; (try simp only [Fin.val_mk]); omega)))

theorem T3 (j : ℕ) :
    takeTuple p q (bf mulG (p + q) (p + 1 + j) g) = takeTuple p (q + 1) g := by
  funext x
  simp only [bf, takeTuple]
  all_goals (split_ifs <;> first | (exfalso; omega) | rfl | (congr 1; apply Fin.ext; (try simp only [Fin.val_mk]); omega) | (congr 1 <;> (congr 1; apply Fin.ext; (try simp only [Fin.val_mk]); omega)))

theorem T4 (j : ℕ) :
    dropTuple p q (bf mulG (p + q) (p + 1 + j) g) = bf mulG q (j + 1) (dropTuple p (q + 1) g) := by
  funext x
  simp only [bf, dropTuple]
  all_goals (split_ifs <;> first | (exfalso; omega) | rfl | (congr 1; apply Fin.ext; (try simp only [Fin.val_mk]); omega) | (congr 1 <;> (congr 1; apply Fin.ext; (try simp only [Fin.val_mk]); omega)))

theorem T5 :
    bf mulG p (p + 1) (takeTuple (p + 1) q (fun k => g ⟨k.1, by omega⟩)) = takeTuple p (q + 1) g := by
  funext x
  simp only [bf, takeTuple]
  all_goals (split_ifs <;> first | (exfalso; omega) | rfl | (congr 1; apply Fin.ext; (try simp only [Fin.val_mk]); omega) | (congr 1 <;> (congr 1; apply Fin.ext; (try simp only [Fin.val_mk]); omega)))

theorem T6 :
    bf mulG q 0 (dropTuple p (q + 1) g) = dropTuple (p + 1) q (fun k => g ⟨k.1, by omega⟩) := by
  funext x
  simp only [bf, dropTuple]
  all_goals (split_ifs <;> first | (exfalso; omega) | rfl | (congr 1; apply Fin.ext; (try simp only [Fin.val_mk]); omega) | (congr 1 <;> (congr 1; apply Fin.ext; (try simp only [Fin.val_mk]); omega)))

end tup

theorem leib {G A B M : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup M]
    (mulG : G → G → G) (pair : A → B → M)
    (hl : ∀ a1 a2 b, pair (a1 + a2) b = pair a1 b + pair a2 b) (p q : ℕ)
    (α : Cochain G A p) (β : Cochain G B q)
    (hr : ∀ x b1 b2, pair (α x) (b1 + b2) = pair (α x) b1 + pair (α x) b2)
    (g : Fin (p + q + 1) → G) :
    coboundary mulG (0 : M) (· + ·) Neg.neg (p + q) (cupProd pair p q α β) g =
      cupProd pair (p + 1) q (coboundary mulG (0 : A) (· + ·) Neg.neg p α) β
          (fun i => g ⟨i.1, Nat.lt_of_lt_of_eq i.2 (Nat.add_right_comm p 1 q)⟩) +
        altSign Neg.neg p (cupProd pair p (q + 1) α (coboundary mulG (0 : B) (· + ·) Neg.neg q β) g) := by
  let PL : B → (A →+ M) := fun b => AddMonoidHom.mk' (fun a => pair a b) (fun a1 a2 => hl a1 a2 b)
  let PR : (Fin p → G) → (B →+ M) := fun x => AddMonoidHom.mk' (fun b => pair (α x) b) (hr x)
  have e1 : ∀ (s : Finset ℕ) (F : ℕ → A) b, pair (∑ i ∈ s, F i) b = ∑ i ∈ s, pair (F i) b :=
    fun s F b => map_sum (PL b) F s
  have e2 : ∀ (z : ℤ) a b, pair (z • a) b = z • pair a b := fun z a b => map_zsmul (PL b) z a
  have e3 : ∀ (s : Finset ℕ) (F : ℕ → B) x, pair (α x) (∑ i ∈ s, F i) = ∑ i ∈ s, pair (α x) (F i) :=
    fun s F x => map_sum (PR x) F s
  have e4 : ∀ (z : ℤ) x b, pair (α x) (z • b) = z • pair (α x) b := fun z x b => map_zsmul (PR x) z b
  rw [cob_range, altSign_eq]
  unfold cupProd
  rw [cob_range, cob_range, e1, e3]
  simp only [e2, e4]
  rw [show p + q + 2 = (p + 1) + (q + 1) by ring, Finset.sum_range_add, Finset.sum_range_succ (n := p + 1),
    Finset.sum_range_succ' (n := q + 1)]
  have h1 : ∀ i ∈ Finset.range (p + 1),
      ((-1 : ℤ) ^ i) • pair (α (takeTuple p q (bf mulG (p + q) i g))) (β (dropTuple p q (bf mulG (p + q) i g))) =
      ((-1 : ℤ) ^ i) • pair (α (bf mulG p i (takeTuple (p + 1) q (fun k => g ⟨k.1, by omega⟩))))
        (β (dropTuple (p + 1) q (fun k => g ⟨k.1, by omega⟩))) := by
    intro i hi
    rw [T1 mulG p q g i (by simp at hi; omega), T2 mulG p q g i (by simp at hi; omega)]
  rw [Finset.sum_congr rfl h1]
  have h2 : ∀ j ∈ Finset.range (q + 1),
      ((-1 : ℤ) ^ (p + 1 + j)) • pair (α (takeTuple p q (bf mulG (p + q) (p + 1 + j) g)))
        (β (dropTuple p q (bf mulG (p + q) (p + 1 + j) g))) =
      ((-1 : ℤ) ^ p) • (((-1 : ℤ) ^ (j + 1)) • pair (α (takeTuple p (q + 1) g))
        (β (bf mulG q (j + 1) (dropTuple p (q + 1) g)))) := by
    intro j _
    rw [T3, T4, smul_smul, ← pow_add]
    congr 2
    ring
  rw [Finset.sum_congr rfl h2, ← Finset.smul_sum, T5, T6]
  rw [smul_add, pow_succ, pow_zero, one_smul]
  simp only [mul_neg, mul_one, neg_smul]
  abel

theorem inf_cob {G Q M : Type} (mulG : G → G → G) (mulQ : Q → Q → Q) (R : G → Q)
    (zM : M) (addM : M → M → M) (negM : M → M) (hR : IsGroupHom mulG mulQ R)
    (n : ℕ) (α : Cochain Q M n) (g : Fin (n + 1) → G) :
    coboundary mulG zM addM negM n (infMap R n α) g =
      infMap R (n + 1) (coboundary mulQ zM addM negM n α) g := by
  simp only [coboundary, infMap]
  congr 1
  funext i
  congr 2
  funext j
  simp only [barFace]
  split_ifs <;> first | rfl | exact hR _ _

theorem inf_cocyc {G Q M : Type} (mulG : G → G → G) (mulQ : Q → Q → Q) (R : G → Q)
    (zM : M) (addM : M → M → M) (negM : M → M) (hR : IsGroupHom mulG mulQ R)
    (n : ℕ) (α : Cochain Q M n) (h : IsCocycle mulQ zM addM negM n α) :
    IsCocycle mulG zM addM negM n (infMap R n α) := by
  intro g
  rw [inf_cob mulG mulQ R zM addM negM hR]
  exact h _

theorem inf_cobd {G Q M : Type} (mulG : G → G → G) (mulQ : Q → Q → Q) (R : G → Q)
    (zM : M) (addM : M → M → M) (negM : M → M) (hR : IsGroupHom mulG mulQ R)
    (n : ℕ) (α : Cochain Q M n) (h : IsCoboundary mulQ zM addM negM n α) :
    IsCoboundary mulG zM addM negM n (infMap R n α) := by
  cases n with
  | zero => intro g; exact h _
  | succ k =>
    obtain ⟨c, hc⟩ := h
    refine ⟨infMap R k c, fun g => ?_⟩
    rw [inf_cob mulG mulQ R zM addM negM hR]
    exact hc _

theorem cob_smul {G M : Type} [AddCommGroup M] (mulG : G → G → G) (n : ℕ) (z : ℤ)
    (f : Cochain G M n) (g : Fin (n + 1) → G) :
    coboundary mulG (0 : M) (· + ·) Neg.neg n (fun t => z • f t) g =
      z • coboundary mulG (0 : M) (· + ·) Neg.neg n f g := by
  rw [cob_range, cob_range, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [smul_comm]

theorem cup_cocyc {G A B M : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup M]
    (mulG : G → G → G) (pair : A → B → M)
    (hl : ∀ a1 a2 b, pair (a1 + a2) b = pair a1 b + pair a2 b) (p q : ℕ)
    (α : Cochain G A p) (β : Cochain G B q)
    (hr : ∀ x b1 b2, pair (α x) (b1 + b2) = pair (α x) b1 + pair (α x) b2)
    (ha : ∀ g, coboundary mulG (0 : A) (· + ·) Neg.neg p α g = 0)
    (hb : ∀ g, coboundary mulG (0 : B) (· + ·) Neg.neg q β g = 0) (g : Fin (p + q + 1) → G) :
    coboundary mulG (0 : M) (· + ·) Neg.neg (p + q) (cupProd pair p q α β) g = 0 := by
  rw [leib mulG pair hl p q α β hr g]
  unfold cupProd
  rw [ha, hb]
  have z1 : ∀ b, pair 0 b = 0 := fun b => map_zero (AddMonoidHom.mk' (fun a => pair a b) (fun a1 a2 => hl a1 a2 b))
  have z2 : ∀ x, pair (α x) 0 = 0 := fun x => map_zero (AddMonoidHom.mk' (fun b => pair (α x) b) (hr x))
  rw [z1, z2, altSign_eq, smul_zero, add_zero]

/-- right factor a cocycle: d(c ⌣ b) = dc ⌣ b -/
theorem cup_trickR {G A B M : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup M]
    (mulG : G → G → G) (pair : A → B → M)
    (hl : ∀ a1 a2 b, pair (a1 + a2) b = pair a1 b + pair a2 b) (D : ℕ)
    (c : Cochain G A D) (a : Cochain G A (D + 1)) (b : Cochain G B 1)
    (hr : ∀ x b1 b2, pair (c x) (b1 + b2) = pair (c x) b1 + pair (c x) b2)
    (hc : ∀ g, coboundary mulG (0 : A) (· + ·) Neg.neg D c g = a g)
    (hb : ∀ g, coboundary mulG (0 : B) (· + ·) Neg.neg 1 b g = 0) (g : Fin (D + 1 + 1) → G) :
    coboundary mulG (0 : M) (· + ·) Neg.neg (D + 1) (cupProd pair D 1 c b) g =
      cupProd pair (D + 1) 1 a b g := by
  rw [leib mulG pair hl D 1 c b hr g]
  unfold cupProd
  rw [hb, hc]
  have z2 : ∀ x, pair (c x) 0 = 0 := fun x => map_zero (AddMonoidHom.mk' (fun b => pair (c x) b) (hr x))
  rw [z2, altSign_eq, smul_zero, add_zero]

/-- left factor a cocycle: φ ⌣ dc is a coboundary -/
theorem cup_trickL {G A B M : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup M]
    (mulG : G → G → G) (pair : A → B → M)
    (hl : ∀ a1 a2 b, pair (a1 + a2) b = pair a1 b + pair a2 b) (k : ℕ)
    (φ : Cochain G A k) (c : Cochain G B 1) (a : Cochain G B 2)
    (hr : ∀ x b1 b2, pair (φ x) (b1 + b2) = pair (φ x) b1 + pair (φ x) b2)
    (hφ : ∀ g, coboundary mulG (0 : A) (· + ·) Neg.neg k φ g = 0)
    (hc : ∀ g, coboundary mulG (0 : B) (· + ·) Neg.neg 1 c g = a g) (g : Fin (k + 2) → G) :
    coboundary mulG (0 : M) (· + ·) Neg.neg (k + 1)
      (fun t => ((-1 : ℤ) ^ k) • cupProd pair k 1 φ c t) g =
      cupProd pair k 2 φ a g := by
  rw [cob_smul, leib mulG pair hl k 1 φ c hr g]
  unfold cupProd
  rw [hφ, hc]
  have z1 : ∀ b, pair 0 b = 0 := fun b => map_zero (AddMonoidHom.mk' (fun a => pair a b) (fun a1 a2 => hl a1 a2 b))
  rw [z1, altSign_eq, zero_add, smul_smul, ← pow_add, Even.neg_one_pow ⟨k, rfl⟩, one_smul]

def ev2 {Q N : Type} (e : Cochain Q N 2) (x y : Q) : N := e (fun i => if i.1 == 0 then x else y)

theorem eE {Q N : Type} (e : Cochain Q N 2) (t : Fin 2 → Q) : e t = ev2 e (t 0) (t 1) := by
  unfold ev2; congr 1; funext i; fin_cases i <;> rfl

theorem cocyc2 {Q N : Type} [AddCommGroup N] (mulQ : Q → Q → Q) (e : Cochain Q N 2)
    (h : ∀ g, coboundary mulQ (0 : N) (· + ·) Neg.neg 2 e g = 0) (x y w : Q) :
    ev2 e y w + ev2 e x (mulQ y w) = ev2 e (mulQ x y) w + ev2 e x y := by
  have h1 := h ![x, y, w]
  rw [cob_range] at h1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, eE e] at h1
  simp [bf] at h1
  rw [← sub_eq_zero, ← h1]; abel

theorem P3 : ∀ (Q N M : Type) (eQ : Q) (mulQ : Q → Q → Q) (invQ : Q → Q)
       (zN : N) (addN : N → N → N) (negN : N → N)
       (zM : M) (addM : M → M → M) (negM : M → M)
       (e : Cochain Q N 2),
       IsGroup Q eQ mulQ invQ →
       IsAbGroup N zN addN negN →
       IsAbGroup M zM addM negM →
       IsNorm2Cocycle eQ mulQ zN addN negN e →
       IsGroup (N × Q) (zN, eQ) (extMul mulQ addN e) (extInv invQ addN negN e) ∧
       IsGroupHom (extMul mulQ addN e) mulQ Prod.snd ∧
       IsCoboundary (extMul mulQ addN e) zN addN negN 2 (infMap Prod.snd 2 e) ∧
       (∀ (k : Nat) (φ : Cochain Q (AbHom addN addM) k),
         (∀ g n, coboundary mulQ zM addM negM k (fun t => (φ t).1 n) g = zM) →
         IsCocycle mulQ zM addM negM (k + 2) (lhsD2 e k φ) ∧
         IsCoboundary (extMul mulQ addN e) zM addM negM (k + 2)
           (infMap Prod.snd (k + 2) (lhsD2 e k φ))) := by
  intro Q N M eQ mulQ invQ zN addN negN zM addM negM e hQ hN hM he
  letI iN : AddCommGroup N := acg zN addN negN hN
  letI iM : AddCommGroup M := acg zM addM negM hM
  obtain ⟨hQ1, hQ2, hQ3, hQ4, hQ5⟩ := hQ
  obtain ⟨hcoc, hn1, hn2⟩ := he
  have hcoc' : ∀ g, coboundary mulQ (0 : N) (· + ·) Neg.neg 2 e g = 0 := hcoc
  have C := cocyc2 mulQ e hcoc'
  have n1 : ∀ q, ev2 e eQ q = 0 := hn1
  have n2 : ∀ q, ev2 e q eQ = 0 := hn2
  have mulE : ∀ x y, extMul mulQ addN e x y = (x.1 + y.1 + ev2 e x.2 y.2, mulQ x.2 y.2) :=
    fun _ _ => rfl
  have invE : ∀ x, extInv invQ addN negN e x = (-x.1 + -ev2 e x.2 (invQ x.2), invQ x.2) :=
    fun _ => rfl
  have hG : IsGroup (N × Q) (zN, eQ) (extMul mulQ addN e) (extInv invQ addN negN e) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x y w
      rw [mulE, mulE, mulE, mulE]
      refine Prod.ext ?_ (hQ1 _ _ _)
      show x.1 + y.1 + ev2 e x.2 y.2 + w.1 + ev2 e (mulQ x.2 y.2) w.2 =
        x.1 + (y.1 + w.1 + ev2 e y.2 w.2) + ev2 e x.2 (mulQ y.2 w.2)
      have h' : ev2 e x.2 (mulQ y.2 w.2) = ev2 e (mulQ x.2 y.2) w.2 + ev2 e x.2 y.2 - ev2 e y.2 w.2 := by
        rw [eq_sub_iff_add_eq, add_comm]; exact C x.2 y.2 w.2
      rw [h']; abel
    · intro x
      rw [mulE]
      refine Prod.ext ?_ (hQ2 _)
      show (0 : N) + x.1 + ev2 e eQ x.2 = x.1
      rw [n1]; abel
    · intro x
      rw [mulE]
      refine Prod.ext ?_ (hQ3 _)
      show x.1 + (0 : N) + ev2 e x.2 eQ = x.1
      rw [n2]; abel
    · intro x
      rw [mulE, invE]
      refine Prod.ext ?_ (hQ4 _)
      show -x.1 + -ev2 e x.2 (invQ x.2) + x.1 + ev2 e (invQ x.2) x.2 = 0
      have h' := C x.2 (invQ x.2) x.2
      rw [hQ4, hQ5, n1, n2, add_zero, zero_add] at h'
      rw [h']; abel
    · intro x
      rw [mulE, invE]
      refine Prod.ext ?_ (hQ5 _)
      show x.1 + (-x.1 + -ev2 e x.2 (invQ x.2)) + ev2 e x.2 (invQ x.2) = 0
      abel
  have hc : ∀ g, coboundary (extMul mulQ addN e) (0 : N) (· + ·) Neg.neg 1
      (fun t => -(t 0).1) g = infMap Prod.snd 2 e g := by
    intro g
    rw [cob_range]
    simp [Finset.sum_range_succ, bf, mulE, infMap]
    rw [eE e]
    abel
  refine ⟨hG, fun _ _ => rfl, ⟨fun t => -(t 0).1, hc⟩, ?_⟩
  intro k φ hφ
  let φ' : Cochain Q (N → M) k := fun t => (φ t).1
  let pr : (N → M) → N → M := fun a n => a n
  have hl : ∀ a1 a2 b, pr (a1 + a2) b = pr a1 b + pr a2 b := fun _ _ _ => rfl
  have hr : ∀ x b1 b2, pr (φ' x) (b1 + b2) = pr (φ' x) b1 + pr (φ' x) b2 := fun x => (φ x).2
  have hφ' : ∀ g, coboundary mulQ (0 : N → M) (· + ·) Neg.neg k φ' g = 0 := by
    intro g
    funext n
    rw [cob_range]
    simp only [Finset.sum_apply, Pi.smul_apply]
    have h2 : coboundary mulQ (0 : M) (· + ·) Neg.neg k (fun t => (φ t).1 n) g = 0 := hφ g n
    rw [cob_range] at h2
    exact h2
  refine ⟨fun g => cup_cocyc mulQ pr hl k 2 φ' e hr hφ' hcoc' g, ?_⟩
  have hφ'' := inf_cocyc (extMul mulQ addN e) mulQ Prod.snd (0 : N → M) (· + ·) Neg.neg
    (fun _ _ => rfl) k φ' hφ'
  refine ⟨fun t => ((-1 : ℤ) ^ k) • cupProd pr k 1 (infMap Prod.snd k φ') (fun t => -(t 0).1) t,
    fun g => ?_⟩
  exact cup_trickL (extMul mulQ addN e) pr hl k (infMap Prod.snd k φ') (fun t => -(t 0).1)
    (infMap Prod.snd 2 e) (fun x => hr _) hφ'' hc g

theorem Q0 :
    (∀ (G : Type) (eG : G) (mulG : G → G → G) (invG : G → G)
       (M : Type) (zM : M) (addM : M → M → M) (negM : M → M),
       IsGroup G eG mulG invG →
       IsAbGroup M zM addM negM →
       ∀ (n : Nat) (f : Cochain G M n) (g : Fin (n + 2) → G),
         coboundary mulG zM addM negM (n + 1) (coboundary mulG zM addM negM n f) g = zM) := by
  intro G eG mulG invG M zM addM negM hG hM n f g
  letI := grp eG mulG invG hG
  letI := acg zM addM negM hM
  exact dd_zero n f g

theorem Q1 :
    (∀ (G Q : Type) (mulG : G → G → G) (mulQ : Q → Q → Q) (R : G → Q)
       (M : Type) (zM : M) (addM : M → M → M) (negM : M → M),
       IsGroupHom mulG mulQ R →
       (∀ (n : Nat) (α : Cochain Q M n) (g : Fin (n + 1) → G),
         coboundary mulG zM addM negM n (infMap R n α) g =
         infMap R (n + 1) (coboundary mulQ zM addM negM n α) g) ∧
       (∀ (n : Nat) (α : Cochain Q M n),
         IsCocycle mulQ zM addM negM n α → IsCocycle mulG zM addM negM n (infMap R n α)) ∧
       (∀ (n : Nat) (α : Cochain Q M n),
         IsCoboundary mulQ zM addM negM n α → IsCoboundary mulG zM addM negM n (infMap R n α))) := by
  intro G Q mulG mulQ R M zM addM negM hR
  exact ⟨fun n α g => inf_cob mulG mulQ R zM addM negM hR n α g,
    fun n α h => inf_cocyc mulG mulQ R zM addM negM hR n α h,
    fun n α h => inf_cobd mulG mulQ R zM addM negM hR n α h⟩

theorem Q2 :
    (∀ (G H Q : Type) (R1 : G → H) (R2 : H → Q) (M : Type) (n : Nat) (α : Cochain Q M n) (g : Fin n → G),
       infMap (fun x => R2 (R1 x)) n α g = infMap R1 n (infMap R2 n α) g) := by
  intros; rfl

theorem Q3 :
    (∀ (G : Type) (eG : G) (mulG : G → G → G) (invG : G → G)
       (A B M : Type) (zA : A) (addA : A → A → A) (negA : A → A)
       (zB : B) (addB : B → B → B) (negB : B → B)
       (zM : M) (addM : M → M → M) (negM : M → M) (pair : A → B → M),
       IsGroup G eG mulG invG →
       IsAbGroup A zA addA negA →
       IsAbGroup B zB addB negB →
       IsAbGroup M zM addM negM →
       IsBilinearPairing addA addB addM pair →
       ∀ (p q : Nat) (α : Cochain G A p) (β : Cochain G B q) (g : Fin (p + q + 1) → G),
         coboundary mulG zM addM negM (p + q) (cupProd pair p q α β) g =
           addM (cupProd pair (p + 1) q (coboundary mulG zA addA negA p α) β (fun i => g ⟨i.1, Nat.lt_of_lt_of_eq i.2 (Nat.add_right_comm p 1 q)⟩))
                (altSign negM p (cupProd pair p (q + 1) α (coboundary mulG zB addB negB q β) g))) := by
  intro G eG mulG invG A B M zA addA negA zB addB negB zM addM negM pair hG hA hB hM hp p q α β g
  letI := acg zA addA negA hA
  letI := acg zB addB negB hB
  letI := acg zM addM negM hM
  exact leib mulG pair hp.1 p q α β (fun x b1 b2 => hp.2 _ _ _) g

theorem Q4 :
    (∀ (G Q : Type) (eG : G) (mulG : G → G → G) (invG : G → G)
       (eQ : Q) (mulQ : Q → Q → Q) (invQ : Q → Q) (R : G → Q)
       (A B M : Type) (zA : A) (addA : A → A → A) (negA : A → A)
       (zB : B) (addB : B → B → B) (negB : B → B)
       (zM : M) (addM : M → M → M) (negM : M → M) (pair : A → B → M),
       IsGroup G eG mulG invG →
       IsGroup Q eQ mulQ invQ →
       IsGroupHom mulG mulQ R →
       IsAbGroup A zA addA negA →
       IsAbGroup B zB addB negB →
       IsAbGroup M zM addM negM →
       IsBilinearPairing addA addB addM pair →
       ∀ (D : Nat) (α : Cochain Q A (D + 1)) (β : Cochain Q B 1),
         IsCocycle mulQ zA addA negA (D + 1) α →
         IsCocycle mulQ zB addB negB 1 β →
         IsCoboundary mulG zA addA negA (D + 1) (infMap R (D + 1) α) →
         IsCocycle mulQ zM addM negM (D + 1 + 1) (cupProd pair (D + 1) 1 α β) ∧
         IsCoboundary mulG zM addM negM (D + 1 + 1) (infMap R (D + 1 + 1) (cupProd pair (D + 1) 1 α β))) := by
  intro G Q eG mulG invG eQ mulQ invQ R A B M zA addA negA zB addB negB zM addM negM pair
    hG hQ hR hA hB hM hp D α β hα hβ hcob
  letI := acg zA addA negA hA
  letI := acg zB addB negB hB
  letI := acg zM addM negM hM
  refine ⟨fun g => cup_cocyc mulQ pair hp.1 (D + 1) 1 α β (fun _ _ _ => hp.2 _ _ _) hα hβ g, ?_⟩
  obtain ⟨c, hc⟩ := hcob
  exact ⟨cupProd pair D 1 c (infMap R 1 β), fun g => cup_trickR mulG pair hp.1 D c
    (infMap R (D + 1) α) (infMap R 1 β) (fun _ _ _ => hp.2 _ _ _) hc
    (inf_cocyc mulG mulQ R (0 : B) (· + ·) Neg.neg hR 1 β hβ) g⟩

theorem Q5 :
    (∀ (G Q G0 Q0 : Type) (eG : G) (mulG : G → G → G) (invG : G → G)
       (eQ : Q) (mulQ : Q → Q → Q) (invQ : Q → Q)
       (eG0 : G0) (mulG0 : G0 → G0 → G0) (invG0 : G0 → G0)
       (eQ0 : Q0) (mulQ0 : Q0 → Q0 → Q0) (invQ0 : Q0 → Q0)
       (R : G → Q) (R0 : G0 → Q0)
       (A B M : Type) (zA : A) (addA : A → A → A) (negA : A → A)
       (zB : B) (addB : B → B → B) (negB : B → B)
       (zM : M) (addM : M → M → M) (negM : M → M) (pair : A → B → M),
       IsGroup G eG mulG invG →
       IsGroup Q eQ mulQ invQ →
       IsGroup G0 eG0 mulG0 invG0 →
       IsGroup Q0 eQ0 mulQ0 invQ0 →
       IsGroupHom mulG mulQ R →
       IsGroupHom mulG0 mulQ0 R0 →
       IsAbGroup A zA addA negA →
       IsAbGroup B zB addB negB →
       IsAbGroup M zM addM negM →
       IsBilinearPairing addA addB addM pair →
       ∀ (D : Nat) (α : Cochain Q A (D + 1)) (β : Cochain Q0 B 1),
         IsCocycle mulQ zA addA negA (D + 1) α →
         IsCocycle mulQ0 zB addB negB 1 β →
         IsCoboundary mulG zA addA negA (D + 1) (infMap R (D + 1) α) →
         let α' := cupProd pair (D + 1) 1 (infMap Prod.fst (D + 1) α) (infMap Prod.snd 1 β)
         IsCocycle (prodMul mulQ mulQ0) zM addM negM (D + 1 + 1) α' ∧
         IsCoboundary (prodMul mulG mulG0) zM addM negM (D + 1 + 1)
           (infMap (prodHom R R0) (D + 1 + 1) α')) := by
  intro G Q G0 Q0 eG mulG invG eQ mulQ invQ eG0 mulG0 invG0 eQ0 mulQ0 invQ0 R R0
    A B M zA addA negA zB addB negB zM addM negM pair
    hG hQ hG0 hQ0 hR hR0 hA hB hM hp D α β hα hβ hcob
  letI := acg zA addA negA hA
  letI := acg zB addB negB hB
  letI := acg zM addM negM hM
  intro α'
  have hfst : IsGroupHom (prodMul mulQ mulQ0) mulQ Prod.fst := fun _ _ => rfl
  have hsnd : IsGroupHom (prodMul mulQ mulQ0) mulQ0 Prod.snd := fun _ _ => rfl
  have gfst : IsGroupHom (prodMul mulG mulG0) mulG Prod.fst := fun _ _ => rfl
  have gsnd : IsGroupHom (prodMul mulG mulG0) mulG0 Prod.snd := fun _ _ => rfl
  refine ⟨fun g => cup_cocyc (prodMul mulQ mulQ0) pair hp.1 (D + 1) 1 _ _ (fun _ _ _ => hp.2 _ _ _)
    (inf_cocyc _ _ Prod.fst (0 : A) (· + ·) Neg.neg hfst _ α hα)
    (inf_cocyc _ _ Prod.snd (0 : B) (· + ·) Neg.neg hsnd 1 β hβ) g, ?_⟩
  obtain ⟨c, hc⟩ := hcob
  have hc' : ∀ g, coboundary (prodMul mulG mulG0) (0 : A) (· + ·) Neg.neg D (infMap Prod.fst D c) g =
      infMap Prod.fst (D + 1) (infMap R (D + 1) α) g := fun g => by
    rw [inf_cob _ _ _ _ _ _ gfst]; exact hc _
  have hb := inf_cocyc _ _ Prod.snd (0 : B) (· + ·) Neg.neg gsnd 1 _
    (inf_cocyc mulG0 mulQ0 R0 (0 : B) (· + ·) Neg.neg hR0 1 β hβ)
  exact ⟨cupProd pair D 1 (infMap Prod.fst D c) (infMap Prod.snd 1 (infMap R0 1 β)),
    fun g => cup_trickR (prodMul mulG mulG0) pair hp.1 D _ _ _ (fun _ _ _ => hp.2 _ _ _) hc' hb g⟩

theorem Q6 :
    (∀ (Q N M : Type) (eQ : Q) (mulQ : Q → Q → Q) (invQ : Q → Q)
       (zN : N) (addN : N → N → N) (negN : N → N)
       (zM : M) (addM : M → M → M) (negM : M → M)
       (e : Cochain Q N 2),
       IsGroup Q eQ mulQ invQ →
       IsAbGroup N zN addN negN →
       IsAbGroup M zM addM negM →
       IsNorm2Cocycle eQ mulQ zN addN negN e →
       IsGroup (N × Q) (zN, eQ) (extMul mulQ addN e) (extInv invQ addN negN e) ∧
       IsGroupHom (extMul mulQ addN e) mulQ Prod.snd ∧
       IsCoboundary (extMul mulQ addN e) zN addN negN 2 (infMap Prod.snd 2 e) ∧
       (∀ (k : Nat) (φ : Cochain Q (AbHom addN addM) k),
         (∀ g n, coboundary mulQ zM addM negM k (fun t => (φ t).1 n) g = zM) →
         IsCocycle mulQ zM addM negM (k + 2) (lhsD2 e k φ) ∧
         IsCoboundary (extMul mulQ addN e) zM addM negM (k + 2)
           (infMap Prod.snd (k + 2) (lhsD2 e k φ)))) := by
  exact P3

theorem hGrpB : IsGroup Bool false z2Add id := by unfold IsGroup z2Add; decide
theorem hAbB : IsAbGroup Bool false z2Add id := by unfold IsAbGroup z2Add; decide
theorem hpairB : IsBilinearPairing z2Add z2Add z2Add (fun a b => a && b) := by
  unfold IsBilinearPairing z2Add; decide
theorem he2 : IsCocycle z2Add false z2Add id 2 z2Cocycle2 := by unfold IsCocycle; decide
theorem hb1 : IsCocycle z2Add false z2Add id 1 z2Cocycle1 := by unfold IsCocycle; decide
theorem hnorm : IsNorm2Cocycle false z2Add false z2Add id z2Cocycle2 :=
  ⟨he2, by decide, by decide⟩

theorem nc2 : ¬ IsCoboundary z2Add false z2Add id 2 z2Cocycle2 := by
  rintro ⟨c, hc⟩
  have key : ∀ c1 : Bool → Bool, ¬ ∀ g : Fin 2 → Bool,
      coboundary z2Add false z2Add id 1 (fun t => c1 (t 0)) g = z2Cocycle2 g := by decide
  have hcf : (fun t : Fin 1 → Bool => c (fun _ => t 0)) = c := by
    funext t; congr 1; funext j; fin_cases j; rfl
  exact key (fun b => c (fun _ => b)) (by rw [hcf]; exact hc)

theorem nc3 : ¬ IsCoboundary z2Add false z2Add id 3
    (cupProd (fun a b => a && b) 2 1 z2Cocycle2 z2Cocycle1) := by
  rintro ⟨c, hc⟩
  have key : ∀ c2 : Bool → Bool → Bool, ¬ ∀ g : Fin 3 → Bool,
      coboundary z2Add false z2Add id 2 (fun t => c2 (t 0) (t 1)) g =
        cupProd (fun a b => a && b) 2 1 z2Cocycle2 z2Cocycle1 g := by decide
  have hcf : (fun t : Fin 2 → Bool => ev2 c (t 0) (t 1)) = c := by
    funext t; exact (eE c t).symm
  exact key (fun a b => ev2 c a b) (by rw [hcf]; exact hc)

theorem nc3' : ¬ IsCoboundary (prodMul z2Add z2Add) false z2Add id 3
    (cupProd (fun a b => a && b) 2 1
                  (infMap (Prod.fst : Bool × Bool → Bool) 2 z2Cocycle2)
                  (infMap (Prod.snd : Bool × Bool → Bool) 1 z2Cocycle1)) := by
  intro h
  have := inf_cobd z2Add (prodMul z2Add z2Add) (fun x => (x, x)) false z2Add id (fun _ _ => rfl) 3 _ h
  exact nc3 this

theorem Q7 :
    (let Gmul := extMul z2Add z2Add z2Cocycle2
     let α3 := cupProd (fun a b => a && b) 2 1 z2Cocycle2 z2Cocycle1
     let α3' := cupProd (fun a b => a && b) 2 1
                  (infMap (Prod.fst : Bool × Bool → Bool) 2 z2Cocycle2)
                  (infMap (Prod.snd : Bool × Bool → Bool) 1 z2Cocycle1)
     IsCocycle z2Add false z2Add id 2 z2Cocycle2 ∧
     ¬ IsCoboundary z2Add false z2Add id 2 z2Cocycle2 ∧
     IsCoboundary Gmul false z2Add id 2 (infMap Prod.snd 2 z2Cocycle2) ∧
     IsCocycle z2Add false z2Add id 3 α3 ∧
     ¬ IsCoboundary z2Add false z2Add id 3 α3 ∧
     IsCoboundary Gmul false z2Add id 3 (infMap Prod.snd 3 α3) ∧
     IsCocycle (prodMul z2Add z2Add) false z2Add id 3 α3' ∧
     ¬ IsCoboundary (prodMul z2Add z2Add) false z2Add id 3 α3' ∧
     IsCoboundary (prodMul Gmul z2Add) false z2Add id 3
       (infMap (prodHom (Prod.snd : Bool × Bool → Bool) id) 3 α3')) := by
  intro Gmul α3 α3'
  have P := Q6 Bool Bool Bool false z2Add id false z2Add id false z2Add id z2Cocycle2 hGrpB hAbB hAbB hnorm
  have P4 := Q4 (Bool × Bool) Bool (false, false) Gmul (extInv id z2Add id z2Cocycle2) false z2Add id
    Prod.snd Bool Bool Bool false z2Add id false z2Add id false z2Add id (fun a b => a && b)
    P.1 hGrpB P.2.1 hAbB hAbB hAbB hpairB 1 z2Cocycle2 z2Cocycle1 he2 hb1 P.2.2.1
  have P5 := Q5 (Bool × Bool) Bool Bool Bool (false, false) Gmul (extInv id z2Add id z2Cocycle2)
    false z2Add id false z2Add id false z2Add id Prod.snd id
    Bool Bool Bool false z2Add id false z2Add id false z2Add id (fun a b => a && b)
    P.1 hGrpB hGrpB hGrpB P.2.1 (fun _ _ => rfl) hAbB hAbB hAbB hpairB 1 z2Cocycle2 z2Cocycle1
    he2 hb1 P.2.2.1
  exact ⟨he2, nc2, P.2.2.1, P4.1, nc3, P4.2, P5.1, nc3', P5.2⟩

end X322A

theorem OMA.solution : type_of% @OMA.S_mo_262820.main :=
  ⟨X322A.Q0, X322A.Q1, X322A.Q2, X322A.Q3, X322A.Q4, X322A.Q5, X322A.Q6, X322A.Q7⟩
