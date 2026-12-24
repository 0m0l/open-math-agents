import OMAStatements.S_mo_243922
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_243922.Pf

instance aZ (A : AbGrp) : Zero A.Carrier := ⟨A.zero⟩
instance aA (A : AbGrp) : Add A.Carrier := ⟨A.add⟩
instance aN (A : AbGrp) : Neg A.Carrier := ⟨A.neg⟩
instance aG (A : AbGrp) : AddCommGroup A.Carrier where
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero := A.add_zero
  neg_add_cancel := A.neg_add
  add_comm := A.add_comm
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem madd (A : AbGrp) (x y : A.Carrier) : A.add x y = x + y := rfl
theorem mneg (A : AbGrp) (x : A.Carrier) : A.neg x = -x := rfl
theorem mzero (A : AbGrp) : A.zero = 0 := rfl

theorem cob_symm {G : Grp} {A : AbGrp} (hc : ∀ x y, G.mul x y = G.mul y x) (ω : Cocycle2 G A)
    (h : IsCoboundary2 G A ω) (x y : G.Carrier) : ω.fn x y = ω.fn y x := by
  obtain ⟨f, hf⟩ := h
  rw [hf x y, hf y x, hc y x]
  simp only [madd, mneg]; abel

theorem pair_cob {G : Grp} {A : AbGrp} (hc : ∀ x y, G.mul x y = G.mul y x) (ω : Cocycle2 G A)
    (h : IsCoboundary2 G A ω) (x y : G.Carrier) : commPairing ω x y = A.zero := by
  unfold commPairing; rw [cob_symm hc ω h x y]; exact A.add_neg _

theorem bil_l (G A : AbGrp) (ω : Cocycle2 G.toGrp A) (x y z : G.Carrier) :
    commPairing ω (G.add x y) z = A.add (commPairing ω x z) (commPairing ω y z) := by
  have c1 := ω.cocycle x y z
  have c2 := ω.cocycle x z y
  have c3 := ω.cocycle z x y
  have e1 : G.toGrp.mul x z = G.toGrp.mul z x := G.add_comm x z
  have e2 : G.toGrp.mul z y = G.toGrp.mul y z := G.add_comm z y
  rw [e1, e2] at c2
  unfold commPairing
  change ω.fn (G.toGrp.mul x y) z + -ω.fn z (G.toGrp.mul x y) = _
  simp only [madd, mneg] at c1 c2 c3 ⊢
  linear_combination (norm := module) c1 - c2 + c3

theorem pair_anti {G : Grp} {A : AbGrp} (ω : Cocycle2 G A) (x y : G.Carrier) :
    commPairing ω x y = - commPairing ω y x := by
  unfold commPairing; simp only [madd, mneg]; abel

theorem bil_r (G A : AbGrp) (ω : Cocycle2 G.toGrp A) (x y z : G.Carrier) :
    commPairing ω x (G.add y z) = A.add (commPairing ω x y) (commPairing ω x z) := by
  have := bil_l G A ω y z x
  unfold commPairing at this ⊢
  simp only [madd, mneg] at this ⊢
  linear_combination (norm := module) -this

theorem pair_inv (G A : AbGrp) (ω₁ ω₂ : Cocycle2 G.toGrp A) (h : CohomEq2 G.toGrp A ω₁ ω₂)
    (x y : G.Carrier) : commPairing ω₁ x y = commPairing ω₂ x y := by
  obtain ⟨f, hf⟩ := h
  have h1 := hf x y
  have h2 := hf y x
  have e : G.toGrp.mul y x = G.toGrp.mul x y := G.add_comm y x
  rw [e] at h2
  unfold commPairing
  simp only [madd, mneg] at h1 h2 ⊢
  linear_combination (norm := module) h1 - h2

def toP (x : Z2xZ2.Carrier) : Fin 2 × Fin 2 := x

def e0 : Z2xZ2.Carrier := ((⟨0, by decide⟩ : Fin 2), (⟨0, by decide⟩ : Fin 2))
def e1 : Z2xZ2.Carrier := ((⟨1, by decide⟩ : Fin 2), (⟨0, by decide⟩ : Fin 2))
def e2 : Z2xZ2.Carrier := ((⟨0, by decide⟩ : Fin 2), (⟨1, by decide⟩ : Fin 2))
def e3 : Z2xZ2.Carrier := ((⟨1, by decide⟩ : Fin 2), (⟨1, by decide⟩ : Fin 2))

theorem z2_cases (P : Z2xZ2.Carrier → Prop) (h0 : P e0) (h1 : P e1) (h2 : P e2) (h3 : P e3) :
    ∀ x, P x := by
  intro x
  change Fin 2 × Fin 2 at x
  obtain ⟨⟨x1, hx1⟩, ⟨x2, hx2⟩⟩ := x
  interval_cases x1 <;> interval_cases x2
  · exact h0
  · exact h2
  · exact h1
  · exact h3

theorem z2_comm : ∀ x y : Z2xZ2.Carrier, Z2xZ2.mul x y = Z2xZ2.mul y x := by
  refine z2_cases _ ?_ ?_ ?_ ?_ <;> refine z2_cases _ rfl rfl rfl rfl

theorem part1b (A : AbGrp) (hd : IsDivisible2 A) (ω : Cocycle2 Z2xZ2 A) :
    IsCoboundary2 Z2xZ2 A ω ↔ commPairing ω (znGen1 2 (by decide)) (znGen2 2 (by decide)) = A.zero := by
  constructor
  · intro h; exact pair_cob z2_comm ω h _ _
  · intro hβ
    have hs : ω.fn e1 e2 = ω.fn e2 e1 := by
      change ω.fn e1 e2 + - ω.fn e2 e1 = 0 at hβ
      exact (add_neg_eq_zero.mp hβ)
    obtain ⟨ha, hA⟩ := hd (A.add (ω.fn e1 e1) (ω.fn e0 e0))
    obtain ⟨hb, hB⟩ := hd (A.add (ω.fn e2 e2) (ω.fn e0 e0))
    let F : Z2xZ2.Carrier → A.Carrier := fun x =>
      if (toP x).1.val = 0 then (if (toP x).2.val = 0 then ω.fn e0 e0 else hb)
      else (if (toP x).2.val = 0 then ha else A.add (A.add ha hb) (A.neg (ω.fn e1 e2)))
    have c001 : A.add (ω.fn e0 e0) (ω.fn e0 e1) = A.add (ω.fn e0 e1) (ω.fn e0 e1) := ω.cocycle e0 e0 e1
    have c002 : A.add (ω.fn e0 e0) (ω.fn e0 e2) = A.add (ω.fn e0 e2) (ω.fn e0 e2) := ω.cocycle e0 e0 e2
    have c003 : A.add (ω.fn e0 e0) (ω.fn e0 e3) = A.add (ω.fn e0 e3) (ω.fn e0 e3) := ω.cocycle e0 e0 e3
    have c100 : A.add (ω.fn e1 e0) (ω.fn e1 e0) = A.add (ω.fn e0 e0) (ω.fn e1 e0) := ω.cocycle e1 e0 e0
    have c112 : A.add (ω.fn e1 e1) (ω.fn e0 e2) = A.add (ω.fn e1 e2) (ω.fn e1 e3) := ω.cocycle e1 e1 e2
    have c120 : A.add (ω.fn e1 e2) (ω.fn e3 e0) = A.add (ω.fn e2 e0) (ω.fn e1 e2) := ω.cocycle e1 e2 e0
    have c121 : A.add (ω.fn e1 e2) (ω.fn e3 e1) = A.add (ω.fn e2 e1) (ω.fn e1 e3) := ω.cocycle e1 e2 e1
    have c122 : A.add (ω.fn e1 e2) (ω.fn e3 e2) = A.add (ω.fn e2 e2) (ω.fn e1 e0) := ω.cocycle e1 e2 e2
    have c123 : A.add (ω.fn e1 e2) (ω.fn e3 e3) = A.add (ω.fn e2 e3) (ω.fn e1 e1) := ω.cocycle e1 e2 e3
    have c200 : A.add (ω.fn e2 e0) (ω.fn e2 e0) = A.add (ω.fn e0 e0) (ω.fn e2 e0) := ω.cocycle e2 e0 e0
    have c212 : A.add (ω.fn e2 e1) (ω.fn e3 e2) = A.add (ω.fn e1 e2) (ω.fn e2 e3) := ω.cocycle e2 e1 e2
    simp only [madd, mneg] at c001 c002 c003 c100 c112 c120 c121 c122 c123 c200 c212 hA hB
    refine ⟨F, ?_⟩
    refine z2_cases _ ?_ ?_ ?_ ?_ <;> refine z2_cases _ ?_ ?_ ?_ ?_
    · show ω.fn e0 e0 = A.add (A.add (ω.fn e0 e0) (A.neg (ω.fn e0 e0))) (ω.fn e0 e0)
      simp only [madd, mneg]
      abel
    · show ω.fn e0 e1 = A.add (A.add ha (A.neg ha)) (ω.fn e0 e0)
      simp only [madd, mneg]
      linear_combination (norm := module) -c001
    · show ω.fn e0 e2 = A.add (A.add hb (A.neg hb)) (ω.fn e0 e0)
      simp only [madd, mneg]
      linear_combination (norm := module) -c002
    · show ω.fn e0 e3 = A.add (A.add (A.add (A.add ha hb) (A.neg (ω.fn e1 e2))) (A.neg (A.add (A.add ha hb) (A.neg (ω.fn e1 e2))))) (ω.fn e0 e0)
      simp only [madd, mneg]
      linear_combination (norm := module) -c003
    · show ω.fn e1 e0 = A.add (A.add (ω.fn e0 e0) (A.neg ha)) ha
      simp only [madd, mneg]
      linear_combination (norm := module) c100
    · show ω.fn e1 e1 = A.add (A.add ha (A.neg (ω.fn e0 e0))) ha
      simp only [madd, mneg]
      linear_combination (norm := module) -hA
    · show ω.fn e1 e2 = A.add (A.add hb (A.neg (A.add (A.add ha hb) (A.neg (ω.fn e1 e2))))) ha
      simp only [madd, mneg]
      abel
    · show ω.fn e1 e3 = A.add (A.add (A.add (A.add ha hb) (A.neg (ω.fn e1 e2))) (A.neg hb)) ha
      simp only [madd, mneg]
      linear_combination (norm := module) -hA - c002 - c112
    · show ω.fn e2 e0 = A.add (A.add (ω.fn e0 e0) (A.neg hb)) hb
      simp only [madd, mneg]
      linear_combination (norm := module) c200
    · show ω.fn e2 e1 = A.add (A.add ha (A.neg (A.add (A.add ha hb) (A.neg (ω.fn e1 e2))))) hb
      simp only [madd, mneg]
      linear_combination (norm := module) -hs
    · show ω.fn e2 e2 = A.add (A.add hb (A.neg (ω.fn e0 e0))) hb
      simp only [madd, mneg]
      linear_combination (norm := module) -hB
    · show ω.fn e2 e3 = A.add (A.add (A.add (A.add ha hb) (A.neg (ω.fn e1 e2))) (A.neg ha)) hb
      simp only [madd, mneg]
      linear_combination (norm := module) -hs - hB + c100 + c122 - c212
    · show ω.fn e3 e0 = A.add (A.add (ω.fn e0 e0) (A.neg (A.add (A.add ha hb) (A.neg (ω.fn e1 e2))))) (A.add (A.add ha hb) (A.neg (ω.fn e1 e2)))
      simp only [madd, mneg]
      linear_combination (norm := module) c120 + c200
    · show ω.fn e3 e1 = A.add (A.add ha (A.neg hb)) (A.add (A.add ha hb) (A.neg (ω.fn e1 e2)))
      simp only [madd, mneg]
      linear_combination (norm := module) -hs - hA - c002 - c112 + c121
    · show ω.fn e3 e2 = A.add (A.add hb (A.neg ha)) (A.add (A.add ha hb) (A.neg (ω.fn e1 e2)))
      simp only [madd, mneg]
      linear_combination (norm := module) -hB + c100 + c122
    · show ω.fn e3 e3 = A.add (A.add (A.add (A.add ha hb) (A.neg (ω.fn e1 e2))) (A.neg (ω.fn e0 e0))) (A.add (A.add ha hb) (A.neg (ω.fn e1 e2)))
      simp only [madd, mneg]
      linear_combination (norm := module) -hs - hA - hB + c100 + c122 + c123 - c212

theorem pair_zero_l (G A : AbGrp) (ω : Cocycle2 G.toGrp A) (h : G.Carrier) :
    commPairing ω G.zero h = A.zero := by
  have := bil_l G A ω G.zero G.zero h
  rw [G.zero_add, madd] at this
  exact (add_eq_left.mp this.symm)

theorem pair_zero_r (G A : AbGrp) (ω : Cocycle2 G.toGrp A) (h : G.Carrier) :
    commPairing ω h G.zero = A.zero := by
  have := bil_r G A ω h G.zero G.zero
  rw [G.zero_add, madd] at this
  exact (add_eq_left.mp this.symm)

theorem pair_nsmul_l (G A : AbGrp) (ω : Cocycle2 G.toGrp A) (g h : G.Carrier) (m : ℕ) :
    commPairing ω (G.nsmul m g) h = A.nsmul m (commPairing ω g h) := by
  induction m with
  | zero => exact pair_zero_l G A ω h
  | succ m ih =>
    show commPairing ω (G.add (G.nsmul m g) g) h = A.add (A.nsmul m (commPairing ω g h)) _
    rw [bil_l, ih]

theorem pair_nsmul_r (G A : AbGrp) (ω : Cocycle2 G.toGrp A) (g h : G.Carrier) (m : ℕ) :
    commPairing ω g (G.nsmul m h) = A.nsmul m (commPairing ω g h) := by
  induction m with
  | zero => exact pair_zero_r G A ω g
  | succ m ih =>
    show commPairing ω g (G.add (G.nsmul m h) h) = A.add (A.nsmul m (commPairing ω g h)) _
    rw [bil_r, ih]

theorem hom_nsmul {H : Grp} (G : AbGrp) (ι : GrpHom H G.toGrp) (x : H.Carrier) (m : ℕ) :
    G.nsmul m (ι.fn x) = ι.fn (H.npow m x) := by
  induction m with
  | zero => exact ι.map_one.symm
  | succ m ih =>
    show G.add (G.nsmul m (ι.fn x)) (ι.fn x) = ι.fn (H.mul (H.npow m x) x)
    rw [ι.map_mul, ih]; rfl

theorem npow_g1 (n : ℕ) (hn : 1 < n) (m : ℕ) :
    (znSqGrp n (Nat.lt_trans Nat.zero_lt_one hn)).npow m (znGen1 n hn) =
      ((⟨m % n, Nat.mod_lt _ (by omega)⟩ : Fin n), (⟨0, by omega⟩ : Fin n)) := by
  induction m with
  | zero => apply Prod.ext <;> apply Fin.ext <;> simp [Grp.npow, znSqGrp, prodGrp, AbGrp.toGrp, zModAb]
  | succ m ih =>
    show (znSqGrp n _).mul ((znSqGrp n _).npow m (znGen1 n hn)) (znGen1 n hn) = _
    rw [ih]
    apply Prod.ext <;> apply Fin.ext
    · show (m % n + 1) % n = (m + 1) % n
      rw [Nat.mod_add_mod]
    · show (0 + 0) % n = 0
      simp

theorem npow_g2 (n : ℕ) (hn : 1 < n) (m : ℕ) :
    (znSqGrp n (Nat.lt_trans Nat.zero_lt_one hn)).npow m (znGen2 n hn) =
      ((⟨0, by omega⟩ : Fin n), (⟨m % n, Nat.mod_lt _ (by omega)⟩ : Fin n)) := by
  induction m with
  | zero => apply Prod.ext <;> apply Fin.ext <;> simp [Grp.npow, znSqGrp, prodGrp, AbGrp.toGrp, zModAb]
  | succ m ih =>
    show (znSqGrp n _).mul ((znSqGrp n _).npow m (znGen2 n hn)) (znGen2 n hn) = _
    rw [ih]
    apply Prod.ext <;> apply Fin.ext
    · show (0 + 0) % n = 0
      simp
    · show (m % n + 1) % n = (m + 1) % n
      rw [Nat.mod_add_mod]

theorem npow_self1 (n : ℕ) (hn : 1 < n) :
    (znSqGrp n (Nat.lt_trans Nat.zero_lt_one hn)).npow n (znGen1 n hn) =
      (znSqGrp n (Nat.lt_trans Nat.zero_lt_one hn)).one := by
  rw [npow_g1]; apply Prod.ext <;> apply Fin.ext
  · show n % n = 0; exact Nat.mod_self n
  · rfl

theorem npow_self2 (n : ℕ) (hn : 1 < n) :
    (znSqGrp n (Nat.lt_trans Nat.zero_lt_one hn)).npow n (znGen2 n hn) =
      (znSqGrp n (Nat.lt_trans Nat.zero_lt_one hn)).one := by
  rw [npow_g2]; apply Prod.ext <;> apply Fin.ext
  · rfl
  · show n % n = 0; exact Nat.mod_self n

theorem part2a (G A : AbGrp) (n : Nat) (hn : 1 < n)
    (ι : GrpHom (znSqGrp n (Nat.lt_trans Nat.zero_lt_one hn)) G.toGrp)
    (hι : (∃ g, G.nsmul n g = ι.fn (znGen1 n hn)) ∨ (∃ g, G.nsmul n g = ι.fn (znGen2 n hn)))
    (ω : Cocycle2 G.toGrp A) :
    commPairing (resCocycle2 ι ω) (znGen1 n hn) (znGen2 n hn) = A.zero := by
  show commPairing ω (ι.fn (znGen1 n hn)) (ι.fn (znGen2 n hn)) = A.zero
  rcases hι with ⟨g, hg⟩ | ⟨g, hg⟩
  · have e'' : G.nsmul n (ι.fn (znGen2 n hn)) = G.zero :=
      (hom_nsmul G ι _ n).trans ((congrArg ι.fn (npow_self2 n hn)).trans ι.map_one)
    rw [← hg]
    exact (pair_nsmul_l G A ω g _ n).trans ((pair_nsmul_r G A ω g _ n).symm.trans
      ((congrArg (commPairing ω g) e'').trans (pair_zero_r G A ω g)))
  · have e'' : G.nsmul n (ι.fn (znGen1 n hn)) = G.zero :=
      (hom_nsmul G ι _ n).trans ((congrArg ι.fn (npow_self1 n hn)).trans ι.map_one)
    rw [← hg]
    exact (pair_nsmul_r G A ω _ g n).trans ((pair_nsmul_l G A ω _ g n).symm.trans
      ((congrArg (fun z => commPairing ω z g) e'').trans (pair_zero_l G A ω g)))

theorem nsmul2 (G : AbGrp) (g : G.Carrier) : G.nsmul 2 g = G.add g g := by
  show G.add (G.add G.zero g) g = _
  rw [G.zero_add]

theorem part2b (G A : AbGrp) (ι : GrpHom Z2xZ2 G.toGrp) (hd : IsDivisible2 A)
    (hι : (∃ g, G.add g g = ι.fn (znGen1 2 (by decide))) ∨
       (∃ g, G.add g g = ι.fn (znGen2 2 (by decide))))
    (ω : Cocycle2 G.toGrp A) : IsCoboundary2 Z2xZ2 A (resCocycle2 ι ω) := by
  apply (part1b A hd (resCocycle2 ι ω)).mpr
  apply part2a G A 2 (by decide) ι _ ω
  rcases hι with ⟨g, hg⟩ | ⟨g, hg⟩
  · exact Or.inl ⟨g, by rw [nsmul2]; exact hg⟩
  · exact Or.inr ⟨g, by rw [nsmul2]; exact hg⟩

theorem nsmul_add (A : AbGrp) (a : A.Carrier) (m k : ℕ) :
    A.nsmul (m + k) a = A.add (A.nsmul m a) (A.nsmul k a) := by
  induction k with
  | zero => show A.nsmul m a = A.add (A.nsmul m a) A.zero; rw [A.add_zero]
  | succ k ih =>
    show A.add (A.nsmul (m + k) a) a = A.add (A.nsmul m a) (A.add (A.nsmul k a) a)
    rw [ih, A.add_assoc]

theorem nsmul_mul (A : AbGrp) (a : A.Carrier) (n : ℕ) (h : A.nsmul n a = A.zero) (q : ℕ) :
    A.nsmul (n * q) a = A.zero := by
  induction q with
  | zero => rfl
  | succ q ih => rw [Nat.mul_succ, nsmul_add, ih, h, A.add_zero]

theorem nsmul_mod (A : AbGrp) (a : A.Carrier) (n : ℕ) (h : A.nsmul n a = A.zero) (m : ℕ) :
    A.nsmul m a = A.nsmul (m % n) a := by
  conv_lhs => rw [← Nat.mod_add_div m n]
  rw [nsmul_add, nsmul_mul A a n h, A.add_zero]

theorem zn_comm (n : ℕ) (h0 : 0 < n) (x y : (znSqGrp n h0).Carrier) :
    (znSqGrp n h0).mul x y = (znSqGrp n h0).mul y x := by
  apply Prod.ext <;> apply Fin.ext
  · show (x.1.val + y.1.val) % n = (y.1.val + x.1.val) % n; rw [Nat.add_comm]
  · show (x.2.val + y.2.val) % n = (y.2.val + x.2.val) % n; rw [Nat.add_comm]

def cup (n : ℕ) (h0 : 0 < n) (A : AbGrp) (a : A.Carrier) (ha : A.nsmul n a = A.zero) :
    Cocycle2 (znSqGrp n h0) A where
  fn p q := A.nsmul (p.1.val * q.2.val) a
  cocycle p q r := by
    show A.add (A.nsmul (p.1.val * q.2.val) a)
        (A.nsmul (((p.1.val + q.1.val) % n) * r.2.val) a) =
      A.add (A.nsmul (q.1.val * r.2.val) a) (A.nsmul (p.1.val * ((q.2.val + r.2.val) % n)) a)
    rw [← nsmul_add, ← nsmul_add, nsmul_mod A a n ha, nsmul_mod A a n ha (_ + _ * _)]
    congr 1
    have e1 : p.1.val * q.2.val + ((p.1.val + q.1.val) % n) * r.2.val ≡
        p.1.val * q.2.val + (p.1.val + q.1.val) * r.2.val [MOD n] :=
      Nat.ModEq.add_left _ (Nat.ModEq.mul_right _ (Nat.mod_modEq _ _))
    have e2 : q.1.val * r.2.val + p.1.val * ((q.2.val + r.2.val) % n) ≡
        q.1.val * r.2.val + p.1.val * (q.2.val + r.2.val) [MOD n] :=
      Nat.ModEq.add_left _ (Nat.ModEq.mul_left _ (Nat.mod_modEq _ _))
    have e3 : p.1.val * q.2.val + (p.1.val + q.1.val) * r.2.val =
        q.1.val * r.2.val + p.1.val * (q.2.val + r.2.val) := by ring
    exact (e1.trans (e3 ▸ e2.symm))

theorem part3 (G : Grp) (A : AbGrp) (n : Nat) (hn : 1 < n)
    (ι : GrpHom (znSqGrp n (Nat.lt_trans Nat.zero_lt_one hn)) G)
    (r : GrpHom G (znSqGrp n (Nat.lt_trans Nat.zero_lt_one hn)))
    (hr : ∀ x, r.fn (ι.fn x) = x)
    (ha : ∃ a : A.Carrier, a ≠ A.zero ∧ A.nsmul n a = A.zero) :
    ∃ ω : Cocycle2 G A,
      ¬ IsCoboundary2 (znSqGrp n (Nat.lt_trans Nat.zero_lt_one hn)) A (resCocycle2 ι ω) := by
  obtain ⟨a, ha0, han⟩ := ha
  refine ⟨resCocycle2 r (cup n _ A a han), fun h => ha0 ?_⟩
  have := pair_cob (zn_comm n _) _ h (znGen1 n hn) (znGen2 n hn)
  unfold commPairing at this
  simp only [resCocycle2, hr] at this
  change A.add (A.nsmul (1 * 1) a) (A.neg (A.nsmul (0 * 0) a)) = A.zero at this
  have e1 : A.nsmul (1 * 1) a = a := by
    show A.add A.zero a = a; exact A.zero_add a
  have e0 : A.nsmul (0 * 0) a = A.zero := rfl
  rw [e1, e0] at this
  simp only [madd, mneg, mzero, neg_zero, add_zero] at this ⊢
  exact this

def inv2 : DyadicCircle → Prop :=
  Quot.lift (fun p : Int × Nat => (2 : ℤ) ^ p.2 ∣ p.1) (by
    rintro ⟨p1, p2⟩ ⟨q1, q2⟩ ⟨c, hc⟩
    simp only at hc ⊢
    rw [pow_add] at hc
    apply propext
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨t - c, ?_⟩
      have : q1 * 2 ^ p2 = 2 ^ q2 * (t - c) * 2 ^ p2 := by
        linear_combination -hc + 2 ^ q2 * ht
      exact mul_right_cancel₀ (by positivity) this
    · rintro ⟨s, hs⟩
      refine ⟨s + c, ?_⟩
      have : p1 * 2 ^ q2 = 2 ^ p2 * (s + c) * 2 ^ q2 := by
        linear_combination hc + 2 ^ p2 * hs
      exact mul_right_cancel₀ (by positivity) this)

theorem dy_ne (m : ℤ) (k : ℕ) (h : ¬ (2 : ℤ) ^ k ∣ m) :
    (Quot.mk dyadicRel (m, k) : DyadicCircle) ≠ dyadicCircle.zero := by
  intro e
  have := congrArg inv2 e
  change ((2 : ℤ) ^ k ∣ m) = ((2 : ℤ) ^ 0 ∣ 0) at this
  exact h (this ▸ dvd_zero _)

theorem dy_div : IsDivisible2 dyadicCircle := by
  intro a
  induction a using Quot.ind with
  | _ p =>
    refine ⟨Quot.mk dyadicRel (p.1, p.2 + 1), Quot.sound ⟨0, ?_⟩⟩
    show (p.1 * 2 ^ (p.2 + 1) + p.1 * 2 ^ (p.2 + 1)) * 2 ^ p.2 - p.1 * 2 ^ ((p.2 + 1) + (p.2 + 1)) =
      0 * 2 ^ (((p.2 + 1) + (p.2 + 1)) + p.2)
    ring

def half : dyadicCircle.Carrier := Quot.mk dyadicRel (1, 1)
def quarter : dyadicCircle.Carrier := Quot.mk dyadicRel (1, 2)

theorem half_ne : half ≠ dyadicCircle.zero := dy_ne 1 1 (by norm_num)
theorem quarter_ne : quarter ≠ dyadicCircle.zero := dy_ne 1 2 (by norm_num)

theorem half2 : dyadicCircle.add half half = dyadicCircle.zero :=
  Quot.sound ⟨1, by
    show ((1 : ℤ) * 2 ^ 1 + 1 * 2 ^ 1) * 2 ^ 0 - 0 * 2 ^ (1 + 1) = 1 * 2 ^ ((1 + 1) + 0)
    norm_num⟩

theorem quarter2 : dyadicCircle.add quarter quarter = half :=
  Quot.sound ⟨0, by
    show ((1 : ℤ) * 2 ^ 2 + 1 * 2 ^ 2) * 2 ^ 1 - 1 * 2 ^ (2 + 2) = 0 * 2 ^ ((2 + 2) + 1)
    norm_num⟩

theorem half_n : dyadicCircle.nsmul 2 half = dyadicCircle.zero := by
  rw [nsmul2]; exact half2

theorem quarter_n : dyadicCircle.nsmul 4 quarter = dyadicCircle.zero := by
  show dyadicCircle.add (dyadicCircle.add (dyadicCircle.add (dyadicCircle.add dyadicCircle.zero
    quarter) quarter) quarter) quarter = dyadicCircle.zero
  rw [dyadicCircle.zero_add, quarter2, dyadicCircle.add_assoc, quarter2, half2]

def idHom (G : Grp) : GrpHom G G := ⟨id, fun _ _ => rfl, rfl, fun _ => rfl⟩

def Z4ab : AbGrp where
  Carrier := Z4xZ4.Carrier
  add := Z4xZ4.mul
  zero := Z4xZ4.one
  neg := Z4xZ4.inv
  add_assoc := Z4xZ4.mul_assoc
  add_comm := zn_comm 4 (by decide)
  zero_add := Z4xZ4.one_mul
  add_zero := Z4xZ4.mul_one
  neg_add := Z4xZ4.inv_mul
  add_neg := Z4xZ4.mul_inv

theorem z4_half : ∀ x : Fin 4 × Fin 4,
    (show Fin 4 × Fin 4 from Z4xZ4.mul x x) = ((0 : Fin 4), (0 : Fin 4)) →
    ∃ g : Fin 4 × Fin 4, (show Fin 4 × Fin 4 from Z4xZ4.mul g g) = x := by decide

def iota3 : GrpHom Z2xZ2 Z2xZ2xZ2 where
  fn x := (x, (⟨0, by decide⟩ : Fin 2))
  map_mul _ _ := Prod.ext rfl (Fin.ext rfl)
  map_one := rfl
  map_inv _ := Prod.ext rfl (Fin.ext (by simp [Z2xZ2xZ2, prodGrp, zModAb, AbGrp.toGrp]))

def r3 : GrpHom Z2xZ2xZ2 Z2xZ2 where
  fn p := p.1
  map_mul _ _ := rfl
  map_one := rfl
  map_inv _ := rfl

end OMA.S_mo_243922.Pf

open OMA.S_mo_243922 OMA.S_mo_243922.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_243922.main := by
  refine ⟨fun G A ω ω₁ ω₂ => ⟨fun x => A.add_neg _, bil_l G A ω, bil_r G A ω, fun h => pair_inv G A ω₁ ω₂ h⟩,
    fun A hd ω => part1b A hd ω, fun G A n hn ι hι ω => part2a G A n hn ι hι ω,
    fun G A ι hd hι ω => part2b G A ι hd hι ω, fun G A n hn ι r hr ha => part3 G A n hn ι r hr ha,
    dy_div, ⟨half, half_ne, half2⟩, ?_, ?_, ?_⟩
  · obtain ⟨ω, hω⟩ := part3 Z4xZ4 dyadicCircle 4 (by decide) (idHom _) (idHom _) (fun _ => rfl)
      ⟨quarter, quarter_ne, quarter_n⟩
    exact ⟨ω, hω⟩
  · intro ι ω
    apply part2b Z4ab dyadicCircle ι dy_div _ ω
    refine Or.inl ?_
    have h1 : Z4xZ4.mul (ι.fn (znGen1 2 (by decide))) (ι.fn (znGen1 2 (by decide))) = Z4xZ4.one := by
      exact (ι.map_mul _ _).symm.trans ι.map_one
    exact z4_half _ h1
  · obtain ⟨ω, hω⟩ := part3 Z2xZ2xZ2 dyadicCircle 2 (by decide) iota3 r3 (fun _ => rfl)
      ⟨half, half_ne, half_n⟩
    refine ⟨iota3, ω, fun x y h => congrArg Prod.fst h, ⟨(e0, (⟨1, by decide⟩ : Fin 2)), ?_⟩, hω⟩
    intro x h
    have := congrArg (fun p : Z2xZ2.Carrier × Fin 2 => p.2.val) h
    simp only [iota3] at this
    exact absurd this (by decide)
