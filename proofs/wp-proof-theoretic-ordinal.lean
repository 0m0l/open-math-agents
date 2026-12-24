import OMAStatements.S_wp_proof_theoretic_ordinal
import Mathlib

namespace OMA.Aux75
open OMA.S_wp_proof_theoretic_ordinal HenkinModel

section SatLemmas
variable {M : Type} (𝔐 : HenkinModel M)

@[simp] lemma evalT_var (ρ : ℕ → M) (i : ℕ) : 𝔐.evalT ρ (.var i) = ρ i := rfl
@[simp] lemma evalT_zero (ρ : ℕ → M) : 𝔐.evalT ρ .zero = 𝔐.zero := rfl
@[simp] lemma evalT_one (ρ : ℕ → M) : 𝔐.evalT ρ .one = 𝔐.one := rfl
@[simp] lemma evalT_add (ρ : ℕ → M) (t s) :
    𝔐.evalT ρ (.add t s) = 𝔐.add (𝔐.evalT ρ t) (𝔐.evalT ρ s) := rfl
@[simp] lemma evalT_mul (ρ : ℕ → M) (t s) :
    𝔐.evalT ρ (.mul t s) = 𝔐.mul (𝔐.evalT ρ t) (𝔐.evalT ρ s) := rfl

variable (ρ : ℕ → M) (σ : ℕ → 𝔐.sets)
@[simp] lemma sat_eq (t s) : 𝔐.Sat (.eq t s) ρ σ ↔ 𝔐.evalT ρ t = 𝔐.evalT ρ s := Iff.rfl
@[simp] lemma sat_lt (t s) : 𝔐.Sat (.lt t s) ρ σ ↔ 𝔐.lt (𝔐.evalT ρ t) (𝔐.evalT ρ s) := Iff.rfl
@[simp] lemma sat_mem (t i) : 𝔐.Sat (.mem t i) ρ σ ↔ 𝔐.evalT ρ t ∈ (σ i : Set M) := Iff.rfl
@[simp] lemma sat_falsum : 𝔐.Sat .falsum ρ σ ↔ False := Iff.rfl
@[simp] lemma sat_imp (φ ψ) : 𝔐.Sat (.imp φ ψ) ρ σ ↔ (𝔐.Sat φ ρ σ → 𝔐.Sat ψ ρ σ) := Iff.rfl
@[simp] lemma sat_allN (i φ) :
    𝔐.Sat (.allN i φ) ρ σ ↔ ∀ m : M, 𝔐.Sat φ (Function.update ρ i m) σ := Iff.rfl
@[simp] lemma sat_allS (i φ) :
    𝔐.Sat (.allS i φ) ρ σ ↔ ∀ X : 𝔐.sets, 𝔐.Sat φ ρ (Function.update σ i X) := Iff.rfl
@[simp] lemma sat_neg (φ) : 𝔐.Sat φ.neg ρ σ ↔ ¬ 𝔐.Sat φ ρ σ := Iff.rfl
@[simp] lemma sat_and (φ ψ) : 𝔐.Sat (φ.and ψ) ρ σ ↔ 𝔐.Sat φ ρ σ ∧ 𝔐.Sat ψ ρ σ := by
  simp only [Formula.and, sat_neg, sat_imp]; tauto
@[simp] lemma sat_exN (i φ) :
    𝔐.Sat (.exN i φ) ρ σ ↔ ∃ m : M, 𝔐.Sat φ (Function.update ρ i m) σ := by
  simp [Formula.exN]

end SatLemmas

def fOr (φ ψ : Formula) : Formula := .imp φ.neg ψ
def fIff (φ ψ : Formula) : Formula := (Formula.imp φ ψ).and (.imp ψ φ)

@[simp] lemma sat_fOr {M : Type} (𝔐 : HenkinModel M) (ρ σ φ ψ) :
    𝔐.Sat (fOr φ ψ) ρ σ ↔ 𝔐.Sat φ ρ σ ∨ 𝔐.Sat ψ ρ σ := by
  simp only [fOr, sat_imp, sat_neg]; tauto
@[simp] lemma sat_fIff {M : Type} (𝔐 : HenkinModel M) (ρ σ φ ψ) :
    𝔐.Sat (fIff φ ψ) ρ σ ↔ (𝔐.Sat φ ρ σ ↔ 𝔐.Sat ψ ρ σ) := by
  simp only [fIff, sat_and, sat_imp]; tauto

def vr (i : ℕ) : NTerm := .var i

def fT (i j : ℕ) : Formula :=
  Formula.exN 20 (.eq (vr 2) (.mul (vr 20) (.add (.mul (.add (.add (.mul (.add (vr i) (vr j))
    (.add (vr i) (vr j))) (vr i)) .one) (vr 3)) .one)))

def fPR (k a b : ℕ) : Formula :=
  fOr ((Formula.lt (vr a) (vr b)).and (.eq (vr k) (.add (.mul (vr b) (vr b)) (vr a))))
    ((Formula.lt (vr a) (vr b)).neg.and
      (.eq (vr k) (.add (.add (.mul (vr a) (vr a)) (vr a)) (vr b))))

def fF (x a b c : ℕ) : Formula :=
  Formula.exN 21 (Formula.exN 22 (((fPR 21 b c).and (fPR 22 a 21)).and
    (.eq (vr x) (.add (vr 22) .one))))

def fEq (i j : ℕ) : Formula := .eq (vr i) (vr j)

def fRest (t : ℕ → ℕ → Formula) (y x b : ℕ) : Formula :=
    (fOr (fEq y b) (fOr (t y b) (fOr (fEq y (b+1)) (fOr (t y (b+1)) (fOr (fEq y (b+2)) (fOr (t y (b+2))
      (Formula.exN (b+3) (Formula.exN (b+4) (Formula.exN (b+5) ((fF y (b+3) (b+4) (b+5)).and
        (((t (b+3) x).and (t (b+4) x)).and ((t (b+5) x).and
          (fOr (t (b+3) b) ((fEq (b+3) b).and (fOr (t (b+4) (b+1)) ((fEq (b+4) (b+1)).and
            (t (b+5) (b+2))))))))))))))))))

def fClB (t : ℕ → ℕ → Formula) (y x b : ℕ) : Formula :=
  Formula.exN b (Formula.exN (b+1) (Formula.exN (b+2) ((fF x b (b+1) (b+2)).and (fRest t y x b))))

def fCl (t : ℕ → ℕ → Formula) (y x : ℕ) : Formula := fClB t y x 5

def fR (i j : ℕ) : Formula :=
  Formula.exN 2 (Formula.exN 3 (Formula.exN 4 (((Formula.lt (vr i) (vr 4)).and
    (Formula.lt (vr j) (vr 4))).and ((Formula.allN 11 (Formula.allN 12
      (.imp (.lt (vr 11) (vr 4)) (.imp (.lt (vr 12) (vr 4))
        (fIff (fT 11 12) (fCl fT 11 12)))))).and (fT i j)))))

section Sem
variable {M : Type} (𝔐 : HenkinModel M)

def TT (n m a b : M) : Prop :=
  ∃ q, n = 𝔐.mul q (𝔐.add (𝔐.mul (𝔐.add (𝔐.add (𝔐.mul (𝔐.add a b) (𝔐.add a b)) a) 𝔐.one) m) 𝔐.one)

def PRM (k a b : M) : Prop :=
  (𝔐.lt a b ∧ k = 𝔐.add (𝔐.mul b b) a) ∨ (¬ 𝔐.lt a b ∧ k = 𝔐.add (𝔐.add (𝔐.mul a a) a) b)

def FM (x a b c : M) : Prop := ∃ k k', (PRM 𝔐 k b c ∧ PRM 𝔐 k' a k) ∧ x = 𝔐.add k' 𝔐.one

def RestM (T : M → M → Prop) (y x a b c : M) : Prop :=
  y = a ∨ T y a ∨ y = b ∨ T y b ∨ y = c ∨ T y c ∨
    ∃ a' b' c', FM 𝔐 y a' b' c' ∧ (T a' x ∧ T b' x) ∧ (T c' x ∧
      (T a' a ∨ (a' = a ∧ (T b' b ∨ (b' = b ∧ T c' c)))))

def ClM (T : M → M → Prop) (y x : M) : Prop :=
  ∃ a b c, FM 𝔐 x a b c ∧ RestM 𝔐 T y x a b c

def RM (y x : M) : Prop :=
  ∃ n m N, (𝔐.lt y N ∧ 𝔐.lt x N) ∧
    ((∀ i j, 𝔐.lt i N → 𝔐.lt j N → (TT 𝔐 n m i j ↔ ClM 𝔐 (TT 𝔐 n m) i j)) ∧ TT 𝔐 n m y x)

variable (σ : ℕ → 𝔐.sets)

lemma sat_fT (ρ : ℕ → M) (i j : ℕ) (hi : i ≠ 20) (hj : j ≠ 20) :
    𝔐.Sat (fT i j) ρ σ ↔ TT 𝔐 (ρ 2) (ρ 3) (ρ i) (ρ j) := by
  simp [fT, vr, TT, Function.update_apply, hi, hj]

lemma sat_fPR (ρ : ℕ → M) (k a b : ℕ) :
    𝔐.Sat (fPR k a b) ρ σ ↔ PRM 𝔐 (ρ k) (ρ a) (ρ b) := by
  simp [fPR, vr, PRM]

lemma sat_fF (ρ : ℕ → M) (x a b c : ℕ) (hx : x ≠ 21 ∧ x ≠ 22) (ha : a ≠ 21 ∧ a ≠ 22)
    (hb : b ≠ 21 ∧ b ≠ 22) (hc : c ≠ 21 ∧ c ≠ 22) :
    𝔐.Sat (fF x a b c) ρ σ ↔ FM 𝔐 (ρ x) (ρ a) (ρ b) (ρ c) := by
  simp [fF, sat_fPR, vr, FM, Function.update_apply, hx, ha, hb, hc]

lemma sat_fCl (ρ : ℕ → M) (y x : ℕ) (hy : y ∉ ({5,6,7,8,9,10,20,21,22} : Finset ℕ))
    (hx : x ∉ ({5,6,7,8,9,10,20,21,22} : Finset ℕ)) :
    𝔐.Sat (fCl fT y x) ρ σ ↔ ClM 𝔐 (TT 𝔐 (ρ 2) (ρ 3)) (ρ y) (ρ x) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx hy
  obtain ⟨x5, x6, x7, x8, x9, x10, x20, x21, x22⟩ := hx
  obtain ⟨y5, y6, y7, y8, y9, y10, y20, y21, y22⟩ := hy
  simp [fCl, fClB, fRest, fEq, vr, ClM, RestM, sat_fF, sat_fT, Function.update_apply, *]

end Sem
section Sem2
variable {M : Type} (𝔐 : HenkinModel M) (σ : ℕ → 𝔐.sets)

def BadR : Finset ℕ := {2,3,4,5,6,7,8,9,10,11,12,20,21,22}

@[simp] lemma sat_fR (ρ : ℕ → M) (i j : ℕ) (hi : i ∉ BadR) (hj : j ∉ BadR) :
    𝔐.Sat (fR i j) ρ σ ↔ RM 𝔐 (ρ i) (ρ j) := by
  simp only [BadR, Finset.mem_insert, Finset.mem_singleton, not_or] at hi hj
  obtain ⟨i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i20, i21, i22⟩ := hi
  obtain ⟨j2, j3, j4, j5, j6, j7, j8, j9, j10, j11, j12, j20, j21, j22⟩ := hj
  simp [fR, vr, RM, sat_fT, sat_fCl, Function.update_apply, *]


def theta1 : Formula :=
  Formula.allN 30 (fOr (.eq (vr 30) .zero) (Formula.exN 31 (Formula.exN 32 (Formula.exN 33
    (fF 30 31 32 33)))))
def theta2 : Formula :=
  Formula.allN 30 (Formula.allN 31 (Formula.allN 32 (Formula.allN 33 (.imp (fF 30 31 32 33)
    (((Formula.lt (vr 31) (vr 30)).and (.lt (vr 32) (vr 30))).and (.lt (vr 33) (vr 30)))))))
def theta3 : Formula :=
  Formula.allN 30 (Formula.allN 34 (Formula.allN 35 (Formula.allN 36 (Formula.allN 37
    (.imp (fF 30 35 36 37) (.imp (fR 34 30) (fRest fR 34 30 35)))))))
def theta4 : Formula :=
  Formula.allN 30 (Formula.allN 31 (.imp (.eq (vr 31) .zero) (fR 30 31).neg))
def theta : Formula := (theta1.and theta2).and (theta3.and theta4)
def phiR : Formula := (fR 0 1).and theta

lemma sat_theta (ρ : ℕ → M) : 𝔐.Sat theta ρ σ ↔
    ((∀ x, x = 𝔐.zero ∨ ∃ a b c, FM 𝔐 x a b c) ∧
      (∀ x a b c, FM 𝔐 x a b c → (𝔐.lt a x ∧ 𝔐.lt b x) ∧ 𝔐.lt c x)) ∧
    ((∀ x y a b c, FM 𝔐 x a b c → RM 𝔐 y x → RestM 𝔐 (RM 𝔐) y x a b c) ∧ (∀ x y, y = 𝔐.zero → ¬ RM 𝔐 x y)) := by
  simp [theta, theta1, theta2, theta3, theta4, fRest, fEq, vr, RestM, sat_fF, BadR,
    Function.update_apply]

end Sem2
section InModel
variable {M : Type} (𝔐 : HenkinModel M) (hZ : 𝔐.IsZ2Model)
include hZ

lemma comp' (φ : Formula) (i : ℕ) (ρ : ℕ → M) (σ : ℕ → 𝔐.sets) :
    ∃ X ∈ 𝔐.sets, ∀ m : M, m ∈ X ↔ 𝔐.Sat φ (Function.update ρ i m) σ :=
  hZ.2.2.2.2.2.2.2.2.2 φ i ρ σ

lemma sind (X : Set M) (hX : X ∈ 𝔐.sets) (h : ∀ n, (∀ m, 𝔐.lt m n → m ∈ X) → n ∈ X) :
    ∀ n, n ∈ X := by
  obtain ⟨Y, hY, hYm⟩ := comp' 𝔐 hZ (Formula.allN 31 (.imp (.lt (vr 31) (vr 30)) (.mem (vr 31) 0)))
    30 (fun _ => 𝔐.zero) (fun _ => ⟨X, hX⟩)
  have hY' : ∀ m, m ∈ Y ↔ ∀ k, 𝔐.lt k m → k ∈ X := by
    intro m; rw [hYm]; simp [vr, Function.update_apply]
  have := hZ.2.2.2.2.2.2.2.2.1 Y hY ?_ ?_
  · intro n; exact h n ((hY' n).1 (this n))
  · rw [hY']; intro k hk; exact absurd hk (hZ.2.2.2.2.2.2.1 k)
  · intro n hn; rw [hY'] at hn ⊢; intro k hk
    rcases (hZ.2.2.2.2.2.2.2.1 k n).1 hk with hk | rfl
    · exact hn k hk
    · exact h _ hn

lemma all_prog (σ0 : ℕ → 𝔐.sets)
    (h1 : ∀ x, x = 𝔐.zero ∨ ∃ a b c, FM 𝔐 x a b c)
    (h2 : ∀ x a b c, FM 𝔐 x a b c → (𝔐.lt a x ∧ 𝔐.lt b x) ∧ 𝔐.lt c x)
    (h3 : ∀ x y a b c, FM 𝔐 x a b c → RM 𝔐 y x → RestM 𝔐 (RM 𝔐) y x a b c)
    (h4 : ∀ x y, y = 𝔐.zero → ¬ RM 𝔐 x y) :
    ∀ X ∈ 𝔐.sets, (∀ x, (∀ y, RM 𝔐 y x → y ∈ X) → x ∈ X) → ∀ m, m ∈ X := by
  obtain ⟨W, hWs, hW⟩ := comp' 𝔐 hZ (Formula.allS 0 (.imp (Formula.allN 31
    (.imp (Formula.allN 32 (.imp (fR 32 31) (.mem (vr 32) 0))) (.mem (vr 31) 0)))
    (.mem (vr 40) 0))) 40 (fun _ => 𝔐.zero) σ0
  have hW' : ∀ m, m ∈ W ↔ ∀ X : 𝔐.sets,
      (∀ x, (∀ y, RM 𝔐 y x → y ∈ (X : Set M)) → x ∈ (X : Set M)) → m ∈ (X : Set M) := by
    intro m; rw [hW]; simp [vr, Function.update_apply, BadR]
  let σW : ℕ → 𝔐.sets := fun _ => ⟨W, hWs⟩
  have prog : ∀ x, (∀ y, RM 𝔐 y x → y ∈ W) → x ∈ W := by
    intro x hx; rw [hW']; intro X hX; apply hX; intro y hy; exact (hW' y).1 (hx y hy) X hX
  have ind : ∀ D ∈ 𝔐.sets, (∀ x ∈ W, (∀ y, RM 𝔐 y x → y ∈ W ∧ y ∈ D) → x ∈ D) →
      ∀ x ∈ W, x ∈ D := by
    intro D hD hyp x hx
    obtain ⟨Y, hY, hYm⟩ := comp' 𝔐 hZ ((Formula.mem (vr 40) 0).and (.mem (vr 40) 1)) 40
      (fun _ => 𝔐.zero) (Function.update σW 1 ⟨D, hD⟩)
    have hY' : ∀ m, m ∈ Y ↔ m ∈ W ∧ m ∈ D := by
      intro m; rw [hYm]; simp [vr, σW, Function.update_apply]
    have := (hW' x).1 hx ⟨Y, hY⟩ (by
      intro z hz
      have hz' : ∀ y, RM 𝔐 y z → y ∈ W ∧ y ∈ D := fun y hy => (hY' y).1 (hz y hy)
      exact (hY' z).2 ⟨prog z (fun y hy => (hz' y hy).1), hyp z (prog z (fun y hy => (hz' y hy).1)) hz'⟩)
    exact ((hY' x).1 this).2
  have down : ∀ x ∈ W, ∀ y, RM 𝔐 y x → y ∈ W := by
    obtain ⟨D, hD, hDm⟩ := comp' 𝔐 hZ (Formula.allN 31 (.imp (fR 31 40) (.mem (vr 31) 0))) 40
      (fun _ => 𝔐.zero) σW
    have hD' : ∀ m, m ∈ D ↔ ∀ y, RM 𝔐 y m → y ∈ W := by
      intro m; rw [hDm]; simp [vr, σW, Function.update_apply, BadR]
    intro x hx
    rw [← hD']
    exact ind D hD (fun z _ hz => (hD' z).2 (fun y hy => (hz y hy).1)) x hx
  have key : ∀ a ∈ W, ∀ b c x, b ∈ W → c ∈ W → FM 𝔐 x a b c → x ∈ W := by
    obtain ⟨D1, hD1, hD1m⟩ := comp' 𝔐 hZ (Formula.allN 41 (Formula.allN 42 (Formula.allN 43
      (.imp (.mem (vr 41) 0) (.imp (.mem (vr 42) 0) (.imp (fF 43 40 41 42) (.mem (vr 43) 0)))))))
      40 (fun _ => 𝔐.zero) σW
    have hD1' : ∀ m, m ∈ D1 ↔ ∀ b c x, b ∈ W → c ∈ W → FM 𝔐 x m b c → x ∈ W := by
      intro m; rw [hD1m]; simp [vr, σW, Function.update_apply, sat_fF]
    intro a ha; rw [← hD1']
    refine ind D1 hD1 ?_ a ha
    intro a ha IH1
    obtain ⟨D2, hD2, hD2m⟩ := comp' 𝔐 hZ (Formula.allN 42 (Formula.allN 43
      (.imp (.mem (vr 42) 0) (.imp (fF 43 50 40 42) (.mem (vr 43) 0)))))
      40 (Function.update (fun _ => 𝔐.zero) 50 a) σW
    have hD2' : ∀ m, m ∈ D2 ↔ ∀ c x, c ∈ W → FM 𝔐 x a m c → x ∈ W := by
      intro m; rw [hD2m]; simp [vr, σW, Function.update_apply, sat_fF]
    rw [hD1']; intro b c0 x0 hb hc0 hF0
    suffices hb2 : b ∈ D2 from (hD2' b).1 hb2 c0 x0 hc0 hF0
    refine ind D2 hD2 ?_ b hb
    intro b hb IH2
    obtain ⟨D3, hD3, hD3m⟩ := comp' 𝔐 hZ (Formula.allN 43 (.imp (fF 43 50 51 40) (.mem (vr 43) 0)))
      40 (Function.update (Function.update (fun _ => 𝔐.zero) 50 a) 51 b) σW
    have hD3' : ∀ m, m ∈ D3 ↔ ∀ x, FM 𝔐 x a b m → x ∈ W := by
      intro m; rw [hD3m]; simp [vr, σW, Function.update_apply, sat_fF]
    rw [hD2']; intro c x1 hc hF1
    suffices hc3 : c ∈ D3 from (hD3' c).1 hc3 x1 hF1
    refine ind D3 hD3 ?_ c hc
    intro c hc IH3
    rw [hD3']; intro x hx
    apply prog
    obtain ⟨E, hE, hEm⟩ := comp' 𝔐 hZ (.imp (fR 40 50) (.mem (vr 40) 0))
      40 (Function.update (fun _ => 𝔐.zero) 50 x) σW
    have hE' : ∀ m, m ∈ E ↔ (RM 𝔐 m x → m ∈ W) := by
      intro m; rw [hEm]; simp [vr, σW, Function.update_apply, BadR]
    intro y; rw [← hE']; revert y
    refine sind 𝔐 hZ E hE ?_
    intro y IH4; rw [hE']; intro hyx
    rcases h3 x y a b c hx hyx with rfl | h | rfl | h | rfl | h | ⟨a', b', c', hFy, ⟨ha', hb'⟩, hc', hlex⟩
    · exact ha
    · exact down a ha y h
    · exact hb
    · exact down b hb y h
    · exact hc
    · exact down c hc y h
    · obtain ⟨⟨la, lb⟩, lc⟩ := h2 y a' b' c' hFy
      have wa : a' ∈ W := (hE' a').1 (IH4 a' la) ha'
      have wb : b' ∈ W := (hE' b').1 (IH4 b' lb) hb'
      have wc : c' ∈ W := (hE' c').1 (IH4 c' lc) hc'
      rcases hlex with h | ⟨rfl, h | ⟨rfl, h⟩⟩
      · exact (hD1' a').1 (IH1 a' h).2 b' c' y wb wc hFy
      · exact (hD2' b').1 (IH2 b' h).2 c' y wc hFy
      · exact (hD3' c').1 (IH3 c' h).2 y hFy
  have allW : ∀ m, m ∈ W := by
    refine sind 𝔐 hZ W hWs ?_
    intro n IH
    rcases h1 n with rfl | ⟨a, b, c, hF⟩
    · exact prog _ (fun y hy => absurd hy (h4 y _ rfl))
    · obtain ⟨⟨la, lb⟩, lc⟩ := h2 n a b c hF
      exact key a (IH a la) b c n (IH b lb) (IH c lc) hF
  intro X hX hprog m
  exact (hW' m).1 (allW m) ⟨X, hX⟩ hprog

theorem wf_model (ρ : ℕ → M) (σ : ℕ → 𝔐.sets) : 𝔐.Sat (wfSentence phiR) ρ σ := by
  simp only [wfSentence, phiR, sat_allS, sat_imp, sat_exN, sat_and, sat_allN, sat_neg, sat_mem,
    evalT_var, sat_theta]
  intro X ⟨m, hm⟩
  simp [Function.update_apply] at hm
  by_cases hθ : ((∀ x, x = 𝔐.zero ∨ ∃ a b c, FM 𝔐 x a b c) ∧
      (∀ x a b c, FM 𝔐 x a b c → (𝔐.lt a x ∧ 𝔐.lt b x) ∧ 𝔐.lt c x)) ∧
      ((∀ x y a b c, FM 𝔐 x a b c → RM 𝔐 y x → RestM 𝔐 (RM 𝔐) y x a b c) ∧
        (∀ x y, y = 𝔐.zero → ¬ RM 𝔐 x y))
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hθ
    by_contra hcon
    push Not at hcon
    obtain ⟨Y, hY, hYm⟩ := comp' 𝔐 hZ ((Formula.mem (vr 40) 0).neg) 40 (fun _ => 𝔐.zero)
      (fun _ => X)
    have hY' : ∀ m, m ∈ Y ↔ m ∉ (X : Set M) := by
      intro m; rw [hYm]; simp [vr, Function.update_apply]
    have := all_prog 𝔐 hZ σ h1 h2 h3 h4 Y hY (by
      intro x hx; rw [hY']; intro hxX
      obtain ⟨y, ⟨hy1, _⟩, hy2⟩ := hcon x (by simpa [Function.update_apply] using hxX)
      rw [sat_fR _ _ _ _ _ (by decide) (by decide)] at hy1
      simp [Function.update_apply] at hy1 hy2
      exact (hY' y).1 (hx y hy1) hy2) m
    exact (hY' m).1 this hm
  · exact ⟨m, by simpa [Function.update_apply] using hm, fun y hy => absurd hy.2 hθ⟩

end InModel
def F (a b c : ℕ) : ℕ := Nat.pair a (Nat.pair b c) + 1
def dA (x : ℕ) : ℕ := (x - 1).unpair.1
def dB (x : ℕ) : ℕ := (x - 1).unpair.2.unpair.1
def dC (x : ℕ) : ℕ := (x - 1).unpair.2.unpair.2

lemma dA_lt {x : ℕ} (h : 0 < x) : dA x < x := by
  have := Nat.unpair_left_le (x - 1); unfold dA; omega
lemma dB_lt {x : ℕ} (h : 0 < x) : dB x < x := by
  have := Nat.unpair_left_le (x - 1).unpair.2; have := Nat.unpair_right_le (x - 1); unfold dB; omega
lemma dC_lt {x : ℕ} (h : 0 < x) : dC x < x := by
  have := Nat.unpair_right_le (x - 1).unpair.2; have := Nat.unpair_right_le (x - 1); unfold dC; omega

lemma F_dec {x : ℕ} (h : 0 < x) : x = F (dA x) (dB x) (dC x) := by
  simp [F, dA, dB, dC, Nat.pair_unpair]; omega
@[simp] lemma dA_F (a b c) : dA (F a b c) = a := by simp [F, dA]
@[simp] lemma dB_F (a b c) : dB (F a b c) = b := by simp [F, dB]
@[simp] lemma dC_F (a b c) : dC (F a b c) = c := by simp [F, dC]
lemma F_pos (a b c) : 0 < F a b c := by simp [F]

def R (y x : ℕ) : Prop :=
  if hx : 0 < x then
    (y = dA x ∨ R y (dA x) ∨ y = dB x ∨ R y (dB x) ∨ y = dC x ∨ R y (dC x) ∨
      if hy : 0 < y then
        (R (dA y) x ∧ R (dB y) x) ∧ (R (dC y) x ∧
          (R (dA y) (dA x) ∨ (dA y = dA x ∧ (R (dB y) (dB x) ∨ (dB y = dB x ∧ R (dC y) (dC x))))))
      else False)
  else False
termination_by y + x
decreasing_by
  all_goals first
    | (have := dA_lt hx; omega) | (have := dB_lt hx; omega) | (have := dC_lt hx; omega)
    | (have := dA_lt hy; omega) | (have := dB_lt hy; omega) | (have := dC_lt hy; omega)
    | (have := dA_lt hy; have := dA_lt hx; omega) | (have := dB_lt hy; have := dB_lt hx; omega)
    | (have := dC_lt hy; have := dC_lt hx; omega)

def RestS (T : ℕ → ℕ → Prop) (y x a b c : ℕ) : Prop :=
  y = a ∨ T y a ∨ y = b ∨ T y b ∨ y = c ∨ T y c ∨
    ∃ a' b' c', y = F a' b' c' ∧ (T a' x ∧ T b' x) ∧ (T c' x ∧
      (T a' a ∨ (a' = a ∧ (T b' b ∨ (b' = b ∧ T c' c)))))

lemma R_F (y a b c : ℕ) : R y (F a b c) ↔ RestS R y (F a b c) a b c := by
  rw [R]; simp only [F_pos, dite_true, dA_F, dB_F, dC_F, RestS]
  apply or_congr_right; apply or_congr_right; apply or_congr_right; apply or_congr_right
  apply or_congr_right; apply or_congr_right
  constructor
  · intro h
    by_cases hy : 0 < y
    · rw [dif_pos hy] at h
      exact ⟨dA y, dB y, dC y, F_dec hy, h⟩
    · rw [dif_neg hy] at h; exact h.elim
  · rintro ⟨a', b', c', rfl, h⟩
    rw [dif_pos (F_pos _ _ _)]; simpa using h

lemma not_R_zero (y : ℕ) : ¬ R y 0 := by rw [R]; simp

section Std

lemma PRM_std (k a b : ℕ) : PRM standardModel k a b ↔ k = Nat.pair a b := by
  simp only [PRM, standardModel, Nat.pair]
  split_ifs with h <;> simp [h]

lemma FM_std (x a b c : ℕ) : FM standardModel x a b c ↔ x = F a b c := by
  simp only [FM, PRM_std, F]
  constructor
  · rintro ⟨k, k', ⟨rfl, rfl⟩, rfl⟩; rfl
  · rintro rfl; exact ⟨_, _, ⟨rfl, rfl⟩, rfl⟩

lemma F_inj {a b c a' b' c' : ℕ} (h : F a b c = F a' b' c') : a = a' ∧ b = b' ∧ c = c' := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using congrArg dA h
  · simpa using congrArg dB h
  · simpa using congrArg dC h

lemma RestM_std (T : ℕ → ℕ → Prop) (y x a b c : ℕ) :
    RestM standardModel T y x a b c ↔ RestS T y x a b c := by
  simp only [RestM, RestS, FM_std]

lemma ClM_std (T : ℕ → ℕ → Prop) (y x : ℕ) :
    ClM standardModel T y x ↔ ∃ a b c, x = F a b c ∧ RestS T y x a b c := by
  simp only [ClM, RestM_std, FM_std]

lemma R_iff_ClM (y x : ℕ) : R y x ↔ ClM standardModel R y x := by
  rw [ClM_std]
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · exact absurd h (not_R_zero y)
    · rw [F_dec hx] at h ⊢; exact ⟨_, _, _, rfl, (R_F _ _ _ _).1 h⟩
  · rintro ⟨a, b, c, rfl, h⟩; exact (R_F _ _ _ _).2 h

lemma lt_F_a (a b c : ℕ) : a < F a b c := by simpa using dA_lt (F_pos a b c)
lemma lt_F_b (a b c : ℕ) : b < F a b c := by simpa using dB_lt (F_pos a b c)
lemma lt_F_c (a b c : ℕ) : c < F a b c := by simpa using dC_lt (F_pos a b c)

lemma ClM_congr (T T' : ℕ → ℕ → Prop) (y x : ℕ)
    (h : ∀ u v, u ≤ y → v ≤ x → u + v < y + x → (T u v ↔ T' u v)) :
    ClM standardModel T y x ↔ ClM standardModel T' y x := by
  rw [ClM_std, ClM_std]
  apply exists_congr; intro a; apply exists_congr; intro b; apply exists_congr; intro c
  constructor
  · rintro ⟨rfl, hr⟩
    refine ⟨rfl, ?_⟩
    have ha := lt_F_a a b c; have hb := lt_F_b a b c; have hc := lt_F_c a b c
    rcases hr with h1 | h1 | h1 | h1 | h1 | h1 | ⟨a', b', c', rfl, ⟨h5, h6⟩, h7, h8⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl ((h _ _ le_rfl ha.le (by omega)).1 h1))
    · exact Or.inr (Or.inr (Or.inl h1))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ((h _ _ le_rfl hb.le (by omega)).1 h1))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((h _ _ le_rfl hc.le (by omega)).1 h1))))))
    · have ha' := lt_F_a a' b' c'; have hb' := lt_F_b a' b' c'; have hc' := lt_F_c a' b' c'
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a', b', c', rfl, ⟨?_, ?_⟩, ?_, ?_⟩)))))
      · exact (h _ _ ha'.le le_rfl (by omega)).1 h5
      · exact (h _ _ hb'.le le_rfl (by omega)).1 h6
      · exact (h _ _ hc'.le le_rfl (by omega)).1 h7
      · rcases h8 with h8 | ⟨rfl, h8 | ⟨rfl, h8⟩⟩
        · exact Or.inl ((h _ _ ha'.le ha.le (by omega)).1 h8)
        · exact Or.inr ⟨rfl, Or.inl ((h _ _ hb'.le hb.le (by omega)).1 h8)⟩
        · exact Or.inr ⟨rfl, Or.inr ⟨rfl, (h _ _ hc'.le hc.le (by omega)).1 h8⟩⟩
  · rintro ⟨rfl, hr⟩
    refine ⟨rfl, ?_⟩
    have ha := lt_F_a a b c; have hb := lt_F_b a b c; have hc := lt_F_c a b c
    rcases hr with h1 | h1 | h1 | h1 | h1 | h1 | ⟨a', b', c', rfl, ⟨h5, h6⟩, h7, h8⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl ((h _ _ le_rfl ha.le (by omega)).2 h1))
    · exact Or.inr (Or.inr (Or.inl h1))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ((h _ _ le_rfl hb.le (by omega)).2 h1))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((h _ _ le_rfl hc.le (by omega)).2 h1))))))
    · have ha' := lt_F_a a' b' c'; have hb' := lt_F_b a' b' c'; have hc' := lt_F_c a' b' c'
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a', b', c', rfl, ⟨?_, ?_⟩, ?_, ?_⟩)))))
      · exact (h _ _ ha'.le le_rfl (by omega)).2 h5
      · exact (h _ _ hb'.le le_rfl (by omega)).2 h6
      · exact (h _ _ hc'.le le_rfl (by omega)).2 h7
      · rcases h8 with h8 | ⟨rfl, h8 | ⟨rfl, h8⟩⟩
        · exact Or.inl ((h _ _ ha'.le ha.le (by omega)).2 h8)
        · exact Or.inr ⟨rfl, Or.inl ((h _ _ hb'.le hb.le (by omega)).2 h8)⟩
        · exact Or.inr ⟨rfl, Or.inr ⟨rfl, (h _ _ hc'.le hc.le (by omega)).2 h8⟩⟩

lemma TT_std (n m i j : ℕ) : TT standardModel n m i j ↔ (((i + j) * (i + j) + i + 1) * m + 1) ∣ n := by
  simp only [TT, standardModel, Dvd.dvd]
  constructor <;> rintro ⟨q, hq⟩ <;> exact ⟨q, by rw [hq]; ring⟩

lemma table_eq (T : ℕ → ℕ → Prop) (N : ℕ)
    (hT : ∀ i j, i < N → j < N → (T i j ↔ ClM standardModel T i j)) :
    ∀ s i j, i + j = s → i < N → j < N → (T i j ↔ R i j) := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s IH =>
    intro i j hs hi hj
    rw [hT i j hi hj, R_iff_ClM]
    apply ClM_congr
    intro u v hu hv huv
    exact IH (u + v) (by omega) u v rfl (by omega) (by omega)

lemma pairk_inj {i j i' j' : ℕ} (h : (i + j) * (i + j) + i = (i' + j') * (i' + j') + i') :
    i = i' ∧ j = j' := by
  have hs : i + j = i' + j' := by
    rcases lt_trichotomy (i + j) (i' + j') with h1 | h1 | h1
    · have : (i + j + 1) * (i + j + 1) ≤ (i' + j') * (i' + j') := Nat.mul_self_le_mul_self h1
      nlinarith
    · exact h1
    · have : (i' + j' + 1) * (i' + j' + 1) ≤ (i + j) * (i + j) := Nat.mul_self_le_mul_self h1
      nlinarith
  rw [hs] at h
  omega

lemma exists_table (N : ℕ) : ∃ n m, ∀ i j, i < N → j < N → (TT standardModel n m i j ↔ R i j) := by
  classical
  let K := (2 * N) * (2 * N) + N + 1
  let l : List ℕ := List.ofFn (n := K) (fun k =>
    if ∃ i j, i < N ∧ j < N ∧ (i + j) * (i + j) + i = (k : ℕ) ∧ R i j then 0 else 1)
  refine ⟨(Nat.unbeta l).unpair.1, (Nat.unbeta l).unpair.2, ?_⟩
  intro i j hi hj
  have hk : (i + j) * (i + j) + i < l.length := by
    simp only [l, List.length_ofFn, K]; nlinarith
  have hb := Nat.beta_unbeta_coe l ⟨_, hk⟩
  simp only [Nat.beta] at hb
  rw [TT_std, Nat.dvd_iff_mod_eq_zero, hb]
  simp only [l, Fin.getElem_fin, List.getElem_ofFn]
  constructor
  · intro h
    split_ifs at h with h'
    · obtain ⟨i', j', -, -, he, hr⟩ := h'
      obtain ⟨rfl, rfl⟩ := pairk_inj he.symm
      exact hr
  · intro h
    rw [if_pos ⟨i, j, hi, hj, rfl, h⟩]

lemma RM_std (y x : ℕ) : RM standardModel y x ↔ R y x := by
  constructor
  · rintro ⟨n, m, N, ⟨hy, hx⟩, htab, hT⟩
    exact (table_eq (TT standardModel n m) N htab _ y x rfl hy hx).1 hT
  · intro h
    obtain ⟨n, m, hnm⟩ := exists_table (max y x + 1)
    refine ⟨n, m, max y x + 1, ⟨?_, ?_⟩, ?_, (hnm y x (by omega) (by omega)).2 h⟩
    · show y < max y x + 1; omega
    · show x < max y x + 1; omega
    intro i j hi hj
    rw [hnm i j hi hj, R_iff_ClM]
    apply ClM_congr
    intro u v hu hv _
    exact (hnm u v (lt_of_le_of_lt hu hi) (lt_of_le_of_lt hv hj)).symm

end Std
section Std2

lemma std_Z2 : standardModel.IsZ2Model := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [standardModel]
  · intro n; omega
  · intro m n h; omega
  · intro m; omega
  · intro m n; omega
  · intro m; simp
  · intro m n; ring
  · intro m; omega
  · intro m n; omega
  · intro X _ h0 hs n
    induction n with
    | zero => exact h0
    | succ n ih => exact hs n ih
  · intro φ i ρ σ
    exact ⟨{m | standardModel.Sat φ (Function.update ρ i m) σ}, Set.mem_univ _, fun m => Iff.rfl⟩

lemma RM_std_eq : RM standardModel = R := funext₂ (fun y x => propext (RM_std y x))

lemma sat_phiR_std (ρ : ℕ → ℕ) (σ : ℕ → standardModel.sets) : standardModel.Sat phiR ρ σ ↔ R (ρ 0) (ρ 1) := by
  simp only [phiR, sat_and, sat_fR standardModel σ ρ 0 1 (by decide) (by decide), sat_theta, RM_std_eq,
    RestM_std, FM_std]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, ⟨fun x => ?_, fun x a b c hx => ?_⟩, fun x y a b c hx hy => ?_, fun x y hy => ?_⟩
    · rcases Nat.eq_zero_or_pos x with h0 | h0
      · exact Or.inl h0
      · exact Or.inr ⟨_, _, _, F_dec h0⟩
    · subst hx; exact ⟨⟨lt_F_a a b c, lt_F_b a b c⟩, lt_F_c a b c⟩
    · subst hx; exact (R_F _ _ _ _).1 hy
    · subst hy; exact not_R_zero x

lemma defines_phiR : Defines phiR R := by
  intro a b ρ σ
  rw [sat_phiR_std]; simp [Function.update_apply]

lemma R_wf : WellFounded R := by
  rw [WellFounded.wellFounded_iff_has_min]
  intro s hs
  have h := wf_model standardModel std_Z2 (fun _ => 0) (fun _ => ⟨∅, Set.mem_univ _⟩)
  simp only [wfSentence, sat_allS, sat_imp, sat_exN, sat_and, sat_allN, sat_neg, sat_mem,
    evalT_var, sat_phiR_std] at h
  obtain ⟨m, hm, hmin⟩ := h ⟨s, Set.mem_univ _⟩ (by
    obtain ⟨x, hx⟩ := hs; exact ⟨x, by simpa [Function.update_apply] using hx⟩)
  refine ⟨m, by simpa [Function.update_apply] using hm, fun y hy hR => ?_⟩
  exact hmin y (by simpa [Function.update_apply] using hR) (by simpa [Function.update_apply] using hy)

lemma R_zero_lt {y : ℕ} (hy : 0 < y) (IH : R 0 (dA y) ∨ 0 = dA y ∨ R (dA y) 0) : R 0 y := by
  rw [F_dec hy, R_F]
  rcases IH with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact absurd h (not_R_zero _)

lemma R_tri : ∀ s y x, y + x = s → R y x ∨ y = x ∨ R x y := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s IH =>
  intro y x hs
  rcases Nat.eq_zero_or_pos x with rfl | hx <;> rcases Nat.eq_zero_or_pos y with rfl | hy
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (R_zero_lt hy (IH _ (by have := dA_lt hy; omega) 0 (dA y) rfl)))
  · exact Or.inl (R_zero_lt hx (IH _ (by have := dA_lt hx; omega) 0 (dA x) rfl))
  · have tri : ∀ u v, u + v < y + x → R u v ∨ u = v ∨ R v u :=
      fun u v h => IH (u + v) (by omega) u v rfl
    have ha := dA_lt hx; have hb := dB_lt hx; have hc := dC_lt hx
    have ha' := dA_lt hy; have hb' := dB_lt hy; have hc' := dC_lt hy
    have ex := F_dec hx; have ey := F_dec hy
    generalize dA x = a, dB x = b, dC x = c at *
    generalize dA y = a', dB y = b', dC y = c' at *
    subst ex ey
    -- is y below a component of x?
    by_cases hY : (F a' b' c' = a ∨ R (F a' b' c') a) ∨ (F a' b' c' = b ∨ R (F a' b' c') b) ∨
        (F a' b' c' = c ∨ R (F a' b' c') c)
    · left; rw [R_F]
      rcases hY with (h | h) | (h | h) | (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    by_cases hX : (F a b c = a' ∨ R (F a b c) a') ∨ (F a b c = b' ∨ R (F a b c) b') ∨
        (F a b c = c' ∨ R (F a b c) c')
    · right; right; rw [R_F]
      rcases hX with (h | h) | (h | h) | (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    push Not at hY hX
    obtain ⟨⟨y1, y2⟩, ⟨y3, y4⟩, ⟨y5, y6⟩⟩ := hY
    obtain ⟨⟨x1, x2⟩, ⟨x3, x4⟩, ⟨x5, x6⟩⟩ := hX
    have ra : R a (F a' b' c') := by
      rcases tri (F a' b' c') a (by omega) with h | h | h
      · exact absurd h y2
      · exact absurd h y1
      · exact h
    have rb : R b (F a' b' c') := by
      rcases tri (F a' b' c') b (by omega) with h | h | h
      · exact absurd h y4
      · exact absurd h y3
      · exact h
    have rc : R c (F a' b' c') := by
      rcases tri (F a' b' c') c (by omega) with h | h | h
      · exact absurd h y6
      · exact absurd h y5
      · exact h
    have ra' : R a' (F a b c) := by
      rcases tri (F a b c) a' (by omega) with h | h | h
      · exact absurd h x2
      · exact absurd h x1
      · exact h
    have rb' : R b' (F a b c) := by
      rcases tri (F a b c) b' (by omega) with h | h | h
      · exact absurd h x4
      · exact absurd h x3
      · exact h
    have rc' : R c' (F a b c) := by
      rcases tri (F a b c) c' (by omega) with h | h | h
      · exact absurd h x6
      · exact absurd h x5
      · exact h
    have L : ∀ (l : (R a' a ∨ (a' = a ∧ (R b' b ∨ (b' = b ∧ R c' c))))),
        R (F a' b' c') (F a b c) := fun l => by
      rw [R_F]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a', b', c', rfl, ⟨ra', rb'⟩, rc', l⟩)))))
    have L' : ∀ (l : (R a a' ∨ (a = a' ∧ (R b b' ∨ (b = b' ∧ R c c'))))),
        R (F a b c) (F a' b' c') := fun l => by
      rw [R_F]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, b, c, rfl, ⟨ra, rb⟩, rc, l⟩)))))
    rcases tri a' a (by omega) with h1 | rfl | h1
    · exact Or.inl (L (Or.inl h1))
    · rcases tri b' b (by omega) with h2 | rfl | h2
      · exact Or.inl (L (Or.inr ⟨rfl, Or.inl h2⟩))
      · rcases tri c' c (by omega) with h3 | rfl | h3
        · exact Or.inl (L (Or.inr ⟨rfl, Or.inr ⟨rfl, h3⟩⟩))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (L' (Or.inr ⟨rfl, Or.inr ⟨rfl, h3⟩⟩)))
      · exact Or.inr (Or.inr (L' (Or.inr ⟨rfl, Or.inl h2⟩)))
    · exact Or.inr (Or.inr (L' (Or.inl h1)))

instance R_wo : IsWellOrder ℕ R where
  wf := R_wf
  trichotomous a b h1 h2 := by
    rcases R_tri _ a b rfl with h | h | h
    · exact absurd h h1
    · exact h
    · exact absurd h h2

end Std2
section Ord
open Ordinal Order

lemma VL {α β γ : Ordinal} (hi : ∀ α' < α, ∀ γ' < γ, veblen α' γ' < γ)
    (hii : ∀ β' < β, veblen α β' < γ) (hadd : ∀ x < γ, ∀ y < γ, x + y < γ) (h1 : 1 < γ) :
    veblen α β ≤ γ := by
  have hlim : IsSuccLimit γ := by
    rw [isSuccLimit_iff]
    refine ⟨by intro h; rw [h] at h1; exact absurd h1 (by simp), ?_⟩
    apply isSuccPrelimit_of_succ_lt
    intro x hx
    rw [Order.succ_eq_add_one]; exact hadd x hx 1 h1
  rcases eq_or_ne α 0 with rfl | hα
  · rw [veblen_zero_apply]
    have hp : IsPrincipal (· + ·) γ := fun x y hx hy => hadd x hx y hy
    rcases isPrincipal_add_iff_zero_or_omega0_opow.1 hp with h | ⟨δ, hδ⟩
    · rw [h] at h1; exact absurd h1 (by simp)
    · simp only at hδ
      rw [← hδ]
      apply opow_le_opow_right omega0_pos
      by_contra hc; push Not at hc
      have := hii δ hc
      rw [veblen_zero_apply, hδ] at this
      exact lt_irrefl _ this
  · have hfix : ∀ α' < α, veblen α' γ = γ := by
      intro α' hα'
      apply le_antisymm
      · rw [(isNormal_veblen α').le_iff_forall_le hlim]
        intro γ' hγ'; exact (hi α' hα' γ' hγ').le
      · exact right_le_veblen _ _
    obtain ⟨δ, hδ⟩ := (mem_range_veblen hα).2 hfix
    rw [← hδ, veblen_le_veblen_iff_right]
    by_contra hc; push Not at hc
    have := hii δ hc
    rw [hδ] at this; exact lt_irrefl _ this


lemma o_lt {y x : ℕ} (h : R y x) : (Ordinal.typein R) y < (Ordinal.typein R) x := (Ordinal.typein_lt_typein R).2 h

lemma o_surj {z : Ordinal} {x : ℕ} (h : z < (Ordinal.typein R) x) : ∃ y, R y x ∧ (Ordinal.typein R) y = z := by
  obtain ⟨y, rfl⟩ := Ordinal.typein_surj R (h.trans (Ordinal.typein_lt_type R x))
  exact ⟨y, (Ordinal.typein_lt_typein R).1 h, rfl⟩

lemma R_trans {a b c : ℕ} (h1 : R a b) (h2 : R b c) : R a c := _root_.trans h1 h2

lemma R_a (a b c : ℕ) : R a (F a b c) := by rw [R_F]; exact Or.inl rfl
lemma R_b (a b c : ℕ) : R b (F a b c) := by rw [R_F]; exact Or.inr (Or.inr (Or.inl rfl))
lemma R_c (a b c : ℕ) : R c (F a b c) := by
  rw [R_F]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
lemma R_zero_F (a b c : ℕ) : R 0 (F a b c) := by
  rcases R_tri _ 0 (F a b c) rfl with h | h | h
  · exact h
  · exact absurd h (F_pos a b c).ne
  · exact absurd h (not_R_zero _)

lemma R_lex {a b c a' b' c' : ℕ} (h1 : R a' (F a b c)) (h2 : R b' (F a b c)) (h3 : R c' (F a b c))
    (l : R a' a ∨ (a' = a ∧ (R b' b ∨ (b' = b ∧ R c' c)))) : R (F a' b' c') (F a b c) := by
  rw [R_F]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a', b', c', rfl, ⟨h1, h2⟩, h3, l⟩)))))

lemma L1 (s : ℕ) : ∀ t, (Ordinal.typein R) s + (Ordinal.typein R) t ≤ (Ordinal.typein R) (F 0 s t) := by
  intro t
  induction t using R_wf.induction with
  | _ t IH =>
  rcases eq_or_ne ((Ordinal.typein R) t) 0 with h | h
  · rw [h, add_zero]; exact (o_lt (R_b 0 s t)).le
  · rw [Ordinal.add_le_iff h]
    intro d hd
    obtain ⟨t', ht', rfl⟩ := o_surj hd
    refine lt_of_le_of_lt (IH t' ht') (o_lt ?_)
    exact R_lex (R_zero_F _ _ _) (R_b _ _ _) (R_trans ht' (R_c _ _ _))
      (Or.inr ⟨rfl, Or.inr ⟨rfl, ht'⟩⟩)

def P1 : ℕ := F 0 0 0
def Q1 : ℕ := F P1 0 0
def P2 : ℕ := F Q1 0 0

lemma L2 : ∀ a b, veblen ((Ordinal.typein R) a) ((Ordinal.typein R) b) ≤ (Ordinal.typein R) (F P1 a b) := by
  intro a
  induction a using R_wf.induction with
  | _ a IHa =>
  intro b
  induction b using R_wf.induction with
  | _ b IHb =>
  apply VL
  · intro α' hα' γ' hγ'
    obtain ⟨a', ha', rfl⟩ := o_surj hα'
    obtain ⟨t, ht, rfl⟩ := o_surj hγ'
    refine lt_of_le_of_lt (IHa a' ha' t) (o_lt ?_)
    exact R_lex (R_a _ _ _) (R_trans ha' (R_b _ _ _)) ht (Or.inr ⟨rfl, Or.inl ha'⟩)
  · intro β' hβ'
    obtain ⟨b', hb', rfl⟩ := o_surj hβ'
    refine lt_of_le_of_lt (IHb b' hb') (o_lt ?_)
    exact R_lex (R_a _ _ _) (R_b _ _ _) (R_trans hb' (R_c _ _ _))
      (Or.inr ⟨rfl, Or.inr ⟨rfl, hb'⟩⟩)
  · intro x hx y hy
    obtain ⟨s, hs, rfl⟩ := o_surj hx
    obtain ⟨t, ht, rfl⟩ := o_surj hy
    refine lt_of_le_of_lt (L1 s t) (o_lt ?_)
    exact R_lex (R_zero_F _ _ _) hs ht (Or.inl (R_zero_F _ _ _))
  · have h0 : (Ordinal.typein R) 0 < (Ordinal.typein R) P1 := o_lt (R_zero_F _ _ _)
    have h1 : (Ordinal.typein R) P1 < (Ordinal.typein R) (F P1 a b) := o_lt (R_a _ _ _)
    have : (0 : Ordinal) < (Ordinal.typein R) P1 := lt_of_le_of_lt zero_le h0
    have : (1 : Ordinal) ≤ (Ordinal.typein R) P1 := Order.one_le_iff_pos.2 this
    exact lt_of_le_of_lt this h1

lemma gamma0_le : Γ₀ ≤ (Ordinal.typein R) P2 := by
  rw [gamma_zero_eq_nfp]
  apply nfp_le
  intro n
  suffices h : ((fun a => veblen a 0)^[n] 0) < (Ordinal.typein R) P2 from h.le
  induction n with
  | zero => simp only [Function.iterate_zero, id]; exact lt_of_le_of_lt zero_le (o_lt (R_zero_F _ _ _))
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨a, ha, he⟩ := o_surj ih
    rw [← he]
    have hz : (Ordinal.typein R) 0 = 0 := by
      by_contra h
      obtain ⟨y, hy, _⟩ := o_surj (pos_iff_ne_zero.2 h)
      exact not_R_zero y hy
    have := L2 a 0
    rw [hz] at this
    refine lt_of_le_of_lt this (o_lt ?_)
    exact R_lex (R_trans (R_a P1 0 0) (R_a _ _ _)) ha (R_c _ _ _) (Or.inl (R_a _ _ _))

end Ord
section Comp

def lk (l : List Bool) (u v : ℕ) : Bool := l.getD (Nat.pair u v) false

def G (l : List Bool) : Bool :=
  decide (0 < l.length.unpair.2) &&
  (decide (l.length.unpair.1 = dA l.length.unpair.2) || lk l l.length.unpair.1 (dA l.length.unpair.2) ||
   decide (l.length.unpair.1 = dB l.length.unpair.2) || lk l l.length.unpair.1 (dB l.length.unpair.2) ||
   decide (l.length.unpair.1 = dC l.length.unpair.2) || lk l l.length.unpair.1 (dC l.length.unpair.2) ||
   (decide (0 < l.length.unpair.1) &&
    ((lk l (dA l.length.unpair.1) l.length.unpair.2 && lk l (dB l.length.unpair.1) l.length.unpair.2) &&
     (lk l (dC l.length.unpair.1) l.length.unpair.2 &&
      (lk l (dA l.length.unpair.1) (dA l.length.unpair.2) ||
       (decide (dA l.length.unpair.1 = dA l.length.unpair.2) &&
        (lk l (dB l.length.unpair.1) (dB l.length.unpair.2) ||
         (decide (dB l.length.unpair.1 = dB l.length.unpair.2) &&
          lk l (dC l.length.unpair.1) (dC l.length.unpair.2)))))))))

lemma prim_dA : Primrec dA :=
  Primrec.fst.comp (Primrec.unpair.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const 1)))
lemma prim_dB : Primrec dB :=
  Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp
    (Primrec.unpair.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const 1)))))
lemma prim_dC : Primrec dC :=
  Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp
    (Primrec.unpair.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const 1)))))

lemma prim_lk {u v : List Bool → ℕ} (hu : Primrec u) (hv : Primrec v) :
    Primrec (fun l => lk l (u l) (v l)) :=
  (Primrec.list_getD false).comp Primrec.id (Primrec₂.natPair.comp hu hv)

lemma prim_G : Primrec G := by
  have hy : Primrec (fun l : List Bool => l.length.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp Primrec.list_length)
  have hx : Primrec (fun l : List Bool => l.length.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp Primrec.list_length)
  have ay := prim_dA.comp hy; have by' := prim_dB.comp hy; have cy := prim_dC.comp hy
  have ax := prim_dA.comp hx; have bx := prim_dB.comp hx; have cx := prim_dC.comp hx
  have pos : ∀ {u : List Bool → ℕ}, Primrec u → Primrec (fun l => decide (0 < u l)) :=
    fun hu => (Primrec.nat_lt.comp (Primrec.const 0) hu).decide
  unfold G
  refine Primrec.and.comp (pos hx) ?_
  refine Primrec.or.comp (Primrec.or.comp (Primrec.or.comp (Primrec.or.comp (Primrec.or.comp
    (Primrec.or.comp ((fun h1 h2 => (Primrec.eq.comp h1 h2).decide)  hy ax) (prim_lk hy ax)) ((fun h1 h2 => (Primrec.eq.comp h1 h2).decide)  hy bx))
    (prim_lk hy bx)) ((fun h1 h2 => (Primrec.eq.comp h1 h2).decide)  hy cx)) (prim_lk hy cx)) ?_
  refine Primrec.and.comp (pos hy) ?_
  refine Primrec.and.comp (Primrec.and.comp (prim_lk ay hx) (prim_lk by' hx)) ?_
  refine Primrec.and.comp (prim_lk cy hx) ?_
  refine Primrec.or.comp (prim_lk ay ax) ?_
  refine Primrec.and.comp ((fun h1 h2 => (Primrec.eq.comp h1 h2).decide)  ay ax) ?_
  refine Primrec.or.comp (prim_lk by' bx) ?_
  exact Primrec.and.comp ((fun h1 h2 => (Primrec.eq.comp h1 h2).decide)  by' bx) (prim_lk cy cx)

open Classical in
noncomputable def fRb (_ : Unit) (n : ℕ) : Bool := decide (R n.unpair.1 n.unpair.2)

lemma R_eq (y x : ℕ) (hx : 0 < x) : R y x ↔
    (y = dA x ∨ R y (dA x) ∨ y = dB x ∨ R y (dB x) ∨ y = dC x ∨ R y (dC x) ∨
      (0 < y ∧ ((R (dA y) x ∧ R (dB y) x) ∧ (R (dC y) x ∧
          (R (dA y) (dA x) ∨ (dA y = dA x ∧ (R (dB y) (dB x) ∨ (dB y = dB x ∧ R (dC y) (dC x))))))))) := by
  rw [R, dif_pos hx]
  rcases Nat.eq_zero_or_pos y with h | h
  · subst h; simp
  · simp [h]

lemma G_spec (n : ℕ) : G ((List.range n).map (fRb ())) = fRb () n := by
  classical
  have hlen : ((List.range n).map (fRb ())).length = n := by simp
  have key : ∀ u v, Nat.pair u v < n → lk ((List.range n).map (fRb ())) u v = decide (R u v) := by
    intro u v h
    simp [lk, List.getD_eq_getElem?_getD, h, fRb]
  have hn : Nat.pair n.unpair.1 n.unpair.2 = n := Nat.pair_unpair n
  unfold G
  rw [hlen]
  conv_rhs => unfold fRb
  generalize (List.range n).map (fRb ()) = l at key
  generalize n.unpair.1 = y at hn ⊢
  generalize n.unpair.2 = x at hn ⊢
  subst hn
  rcases Nat.eq_zero_or_pos x with hx0 | hx
  · subst hx0
    simp only [lt_irrefl, decide_false, Bool.false_and]
    simp [not_R_zero]
  have l1 : Nat.pair y (dA x) < Nat.pair y x := Nat.pair_lt_pair_right _ (dA_lt hx)
  have l2 : Nat.pair y (dB x) < Nat.pair y x := Nat.pair_lt_pair_right _ (dB_lt hx)
  have l3 : Nat.pair y (dC x) < Nat.pair y x := Nat.pair_lt_pair_right _ (dC_lt hx)
  rw [key _ _ l1, key _ _ l2, key _ _ l3]
  rcases Nat.eq_zero_or_pos y with hy0 | hy
  · subst hy0
    simp only [lt_irrefl, decide_false, Bool.false_and, Bool.or_false]
    simp [R_eq 0 x hx, hx, Bool.or_assoc]
  have m1 : ∀ {u}, u < y → Nat.pair u x < Nat.pair y x := fun h => Nat.pair_lt_pair_left _ h
  have m2 : ∀ {u v}, u < y → v < x → Nat.pair u v < Nat.pair y x := fun h h' =>
    lt_trans (Nat.pair_lt_pair_right _ h') (m1 h)
  rw [key _ _ (m1 (dA_lt hy)), key _ _ (m1 (dB_lt hy)), key _ _ (m1 (dC_lt hy)),
    key _ _ (m2 (dA_lt hy) (dA_lt hx)), key _ _ (m2 (dB_lt hy) (dB_lt hx)),
    key _ _ (m2 (dC_lt hy) (dC_lt hx))]
  simp [R_eq y x hx, hx, hy, Bool.or_assoc]

lemma R_computable : ComputablePred (fun p : ℕ × ℕ => R p.1 p.2) := by
  classical
  have h := Primrec.nat_strong_rec (fun (a : Unit) n => fRb a n) (g := fun _ l => some (G l))
    (Primrec.option_some.comp (prim_G.comp Primrec.snd)).to₂ (fun _ n => by rw [G_spec])
  refine ⟨inferInstance, ?_⟩
  have h2 : Primrec (fun p : ℕ × ℕ => fRb () (Nat.pair p.1 p.2)) :=
    h.comp (Primrec.const ()) (Primrec₂.natPair.comp Primrec.fst Primrec.snd)
  refine (h2.to_comp).of_eq ?_
  intro p
  simp [fRb]

end Comp
section Lower
open Ordinal

lemma bdd_z2 : BddAbove {o | ∃ (r : ℕ → ℕ → Prop) (h : IsComputableWellOrder r) (φ : Formula),
    φ.IsArithmetical ∧ Defines φ r ∧ Z2Proves (wfSentence φ) ∧
    @Ordinal.type ℕ r h.1 = o} := by
  let f : {r : ℕ → ℕ → Prop // IsWellOrder ℕ r} → Ordinal.{0} := fun r => @Ordinal.type ℕ r.1 r.2
  have hsub : {o | ∃ (r : ℕ → ℕ → Prop) (h : IsComputableWellOrder r) (φ : Formula),
      φ.IsArithmetical ∧ Defines φ r ∧ Z2Proves (wfSentence φ) ∧
      @Ordinal.type ℕ r h.1 = o} ⊆ Set.range f := by
    rintro o ⟨r, h, φ, -, -, -, rfl⟩; exact ⟨⟨r, h.1⟩, rfl⟩
  haveI : Small.{0} (Set.range f) := small_range f
  haveI := small_subset hsub
  exact Ordinal.bddAbove_of_small

lemma phiR_arith : phiR.IsArithmetical := by
  simp [phiR, theta, theta1, theta2, theta3, theta4, fR, fT, fCl, fClB, fRest, fF, fPR, fEq, fOr,
    fIff, Formula.IsArithmetical, Formula.and, Formula.neg, Formula.exN]

theorem lower : Γ₀ < z2Ordinal := by
  have hm : Ordinal.type R ≤ z2Ordinal := le_csSup bdd_z2
    ⟨R, ⟨R_wo, R_computable⟩, phiR, phiR_arith, defines_phiR,
      fun M 𝔐 hZ ρ σ => wf_model 𝔐 hZ ρ σ, rfl⟩
  exact lt_of_le_of_lt gamma0_le (lt_of_lt_of_le (Ordinal.typein_lt_type R P2) hm)

end Lower

def tg (n : ℕ) : ℕ := n.unpair.1
def bd (n : ℕ) : ℕ := n.unpair.2
def b1 (n : ℕ) : ℕ := n.unpair.2.unpair.1
def b2 (n : ℕ) : ℕ := n.unpair.2.unpair.2
def b21 (n : ℕ) : ℕ := n.unpair.2.unpair.2.unpair.1
def b22 (n : ℕ) : ℕ := n.unpair.2.unpair.2.unpair.2
def mk2 (c x y : ℕ) : ℕ := Nat.pair c (Nat.pair x y)

@[simp] lemma tg_mk2 (c x y : ℕ) : tg (mk2 c x y) = c := by simp [tg, mk2]
@[simp] lemma bd_mk2 (c x y : ℕ) : bd (mk2 c x y) = Nat.pair x y := by simp [bd, mk2]
@[simp] lemma b1_mk2 (c x y : ℕ) : b1 (mk2 c x y) = x := by simp [b1, mk2]
@[simp] lemma b2_mk2 (c x y : ℕ) : b2 (mk2 c x y) = y := by simp [b2, mk2]
@[simp] lemma b21_mk2 (c x y z : ℕ) : b21 (mk2 c x (Nat.pair y z)) = y := by simp [b21, mk2]
@[simp] lemma b22_mk2 (c x y z : ℕ) : b22 (mk2 c x (Nat.pair y z)) = z := by simp [b22, mk2]
@[simp] lemma tg_pair (c x : ℕ) : tg (Nat.pair c x) = c := by simp [tg]
@[simp] lemma bd_pair (c x : ℕ) : bd (Nat.pair c x) = x := by simp [bd]

lemma bd_lt {n : ℕ} (h : tg n ≠ 0) : bd n < n := by
  have e := Nat.pair_unpair n
  unfold tg at h; unfold bd
  set a := n.unpair.1; set b := n.unpair.2
  unfold Nat.pair at e
  have ha : 1 ≤ a := Nat.one_le_iff_ne_zero.2 h
  split_ifs at e with h1
  · nlinarith [Nat.le_mul_self b]
  · nlinarith [Nat.le_mul_self b]
lemma b1_lt {n : ℕ} (h : tg n ≠ 0) : b1 n < n :=
  lt_of_le_of_lt (Nat.unpair_left_le _) (bd_lt h)
lemma b2_lt {n : ℕ} (h : tg n ≠ 0) : b2 n < n :=
  lt_of_le_of_lt (Nat.unpair_right_le _) (bd_lt h)
lemma b21_lt {n : ℕ} (h : tg n ≠ 0) : b21 n < n :=
  lt_of_le_of_lt (Nat.unpair_left_le _) (b2_lt h)
lemma b22_lt {n : ℕ} (h : tg n ≠ 0) : b22 n < n :=
  lt_of_le_of_lt (Nat.unpair_right_le _) (b2_lt h)

def decT (n : ℕ) : NTerm :=
  if h : tg n = 0 then .zero else
  if tg n = 1 then .var (bd n)
  else if tg n = 3 then .one
  else if tg n = 4 then .add (decT (b1 n)) (decT (b2 n))
  else if tg n = 5 then .mul (decT (b1 n)) (decT (b2 n))
  else .zero
termination_by n
decreasing_by all_goals first | exact b1_lt h | exact b2_lt h

def decF (n : ℕ) : Formula :=
  if h : tg n = 0 then .falsum else
  if tg n = 1 then .eq (decT (b1 n)) (decT (b2 n))
  else if tg n = 2 then .lt (decT (b1 n)) (decT (b2 n))
  else if tg n = 3 then .mem (decT (b1 n)) (b2 n)
  else if tg n = 4 then .imp (decF (b1 n)) (decF (b2 n))
  else if tg n = 5 then .allN (b1 n) (decF (b2 n))
  else if tg n = 6 then .allS (b1 n) (decF (b2 n))
  else .falsum
termination_by n
decreasing_by all_goals first | exact b1_lt h | exact b2_lt h

def encT : NTerm → ℕ
  | .var i => Nat.pair 1 i
  | .zero => Nat.pair 2 0
  | .one => Nat.pair 3 0
  | .add t s => mk2 4 (encT t) (encT s)
  | .mul t s => mk2 5 (encT t) (encT s)

def encF : Formula → ℕ
  | .eq t s => mk2 1 (encT t) (encT s)
  | .lt t s => mk2 2 (encT t) (encT s)
  | .mem t i => mk2 3 (encT t) i
  | .falsum => 0
  | .imp φ ψ => mk2 4 (encF φ) (encF ψ)
  | .allN i φ => mk2 5 i (encF φ)
  | .allS i φ => mk2 6 i (encF φ)

lemma decT_encT (t : NTerm) : decT (encT t) = t := by
  induction t with
  | var i => rw [decT]; simp [encT]
  | zero => rw [decT]; simp [encT]
  | one => rw [decT]; simp [encT]
  | add t s iht ihs => rw [decT]; simp [encT, iht, ihs]
  | mul t s iht ihs => rw [decT]; simp [encT, iht, ihs]

lemma decF_imp (q r : ℕ) : decF (mk2 4 q r) = .imp (decF q) (decF r) := by rw [decF]; simp
lemma decF_allN (i q : ℕ) : decF (mk2 5 i q) = .allN i (decF q) := by rw [decF]; simp
lemma decF_allS (i q : ℕ) : decF (mk2 6 i q) = .allS i (decF q) := by rw [decF]; simp
lemma decF_mem (t i : ℕ) : decF (mk2 3 t i) = .mem (decT t) i := by rw [decF]; simp
lemma decF_zero : decF 0 = .falsum := by rw [decF]; simp [tg]

lemma decF_encF (φ : Formula) : decF (encF φ) = φ := by
  induction φ with
  | eq t s => rw [decF]; simp [encF, decT_encT]
  | lt t s => rw [decF]; simp [encF, decT_encT]
  | mem t i => rw [decF]; simp [encF, decT_encT]
  | falsum => simp [encF, decF_zero]
  | imp φ ψ h1 h2 => simp [encF, decF_imp, h1, h2]
  | allN i φ h => simp [encF, decF_allN, h]
  | allS i φ h => simp [encF, decF_allS, h]

def iEq (a b : ℕ) : ℕ := mk2 0 a b
def iLt (a b : ℕ) : ℕ := mk2 1 a b
def iMem (a X : ℕ) : ℕ := mk2 2 a X
def iSat (p e : ℕ) : ℕ := mk2 3 p e
def iAr (p : ℕ) : ℕ := Nat.pair 4 p
def cZ : ℕ := Nat.pair 1 0
def cO : ℕ := Nat.pair 2 0
def cAdd (a b : ℕ) : ℕ := mk2 3 a b
def cMul (a b : ℕ) : ℕ := mk2 4 a b
def cTm (t e : ℕ) : ℕ := mk2 5 t e
def cWit (p e : ℕ) : ℕ := mk2 6 p e
def sVar (i e : ℕ) : ℕ := mk2 1 i e
def sComp (p i e : ℕ) : ℕ := mk2 2 p (Nat.pair i e)
def sWit (p e : ℕ) : ℕ := mk2 3 p e
def eN (i a e : ℕ) : ℕ := mk2 1 i (Nat.pair a e)
def eS (i X e : ℕ) : ℕ := mk2 2 i (Nat.pair X e)
def pos (i : ℕ) : ℕ := 2 * i + 1
def neg (i : ℕ) : ℕ := 2 * i
def triv : List ℕ := [pos (iEq cZ cZ)]

def AXF : Formula :=
  let x0 : NTerm := .var 0
  let x1 : NTerm := .var 1
  ((((Formula.allN 0 (Formula.eq (.add x0 .one) .zero).neg).and
    (Formula.allN 0 (Formula.allN 1 (.imp (.eq (.add x0 .one) (.add x1 .one)) (.eq x0 x1))))).and
   ((Formula.allN 0 (.eq (.add x0 .zero) x0)).and
    (Formula.allN 0 (Formula.allN 1 (.eq (.add x0 (.add x1 .one)) (.add (.add x0 x1) .one)))))).and
  (((Formula.allN 0 (.eq (.mul x0 .zero) .zero)).and
    (Formula.allN 0 (Formula.allN 1 (.eq (.mul x0 (.add x1 .one)) (.add (.mul x0 x1) x0))))).and
   ((Formula.allN 0 (Formula.lt x0 .zero).neg).and
    ((Formula.allN 0 (Formula.allN 1 (fIff (.lt x0 (.add x1 .one)) (fOr (.lt x0 x1) (.eq x0 x1))))).and
     (Formula.allS 0 (.imp (.mem .zero 0) (.imp (Formula.allN 0 (.imp (.mem x0 0)
        (.mem (.add x0 .one) 0))) (Formula.allN 0 (.mem x0 0)))))))))

def AXc : ℕ := encF AXF

def q1 (j : ℕ) : ℕ := (bd j).unpair.1
def q2 (j : ℕ) : ℕ := (bd j).unpair.2.unpair.1
def q3 (j : ℕ) : ℕ := (bd j).unpair.2.unpair.2.unpair.1
def q4 (j : ℕ) : ℕ := (bd j).unpair.2.unpair.2.unpair.2

def TmCl (t e : ℕ) : List ℕ :=
  if tg t = 1 then
    (if tg e = 1 then
      (if b1 e = bd t then [pos (iEq (cTm t e) (b21 e))] else [pos (iEq (cTm t e) (cTm t (b22 e)))])
     else if tg e = 2 then [pos (iEq (cTm t e) (cTm t (b22 e)))]
     else [pos (iEq (cTm t e) cZ)])
  else if tg t = 3 then [pos (iEq (cTm t e) cO)]
  else if tg t = 4 then [pos (iEq (cTm t e) (cAdd (cTm (b1 t) e) (cTm (b2 t) e)))]
  else if tg t = 5 then [pos (iEq (cTm t e) (cMul (cTm (b1 t) e) (cTm (b2 t) e)))]
  else [pos (iEq (cTm t e) cZ)]

def SvCl1 (i e a : ℕ) : List ℕ :=
  if tg e = 2 then
    (if b1 e = i then [neg (iMem a (sVar i e)), pos (iMem a (b21 e))]
     else [neg (iMem a (sVar i e)), pos (iMem a (sVar i (b22 e)))])
  else if tg e = 1 then [neg (iMem a (sVar i e)), pos (iMem a (sVar i (b22 e)))]
  else triv

def SvCl2 (i e a : ℕ) : List ℕ :=
  if tg e = 2 then
    (if b1 e = i then [pos (iMem a (sVar i e)), neg (iMem a (b21 e))]
     else [pos (iMem a (sVar i e)), neg (iMem a (sVar i (b22 e)))])
  else if tg e = 1 then [pos (iMem a (sVar i e)), neg (iMem a (sVar i (b22 e)))]
  else triv

def FA (p e a : ℕ) : List ℕ :=
  if tg p = 1 then [neg (iSat p e), pos (iEq (cTm (b1 p) e) (cTm (b2 p) e))]
  else if tg p = 2 then [neg (iSat p e), pos (iLt (cTm (b1 p) e) (cTm (b2 p) e))]
  else if tg p = 3 then [neg (iSat p e), pos (iMem (cTm (b1 p) e) (sVar (b2 p) e))]
  else if tg p = 4 then [neg (iSat p e), neg (iSat (b1 p) e), pos (iSat (b2 p) e)]
  else if tg p = 5 then [neg (iSat p e), pos (iSat (b2 p) (eN (b1 p) a e))]
  else if tg p = 6 then [neg (iSat p e), pos (iSat (b2 p) (eS (b1 p) a e))]
  else [neg (iSat p e)]

def FB (p e : ℕ) : List ℕ :=
  if tg p = 1 then [pos (iSat p e), neg (iEq (cTm (b1 p) e) (cTm (b2 p) e))]
  else if tg p = 2 then [pos (iSat p e), neg (iLt (cTm (b1 p) e) (cTm (b2 p) e))]
  else if tg p = 3 then [pos (iSat p e), neg (iMem (cTm (b1 p) e) (sVar (b2 p) e))]
  else if tg p = 4 then [pos (iSat p e), pos (iSat (b1 p) e)]
  else if tg p = 5 then [pos (iSat p e), neg (iSat (b2 p) (eN (b1 p) (cWit p e) e))]
  else if tg p = 6 then [pos (iSat p e), neg (iSat (b2 p) (eS (b1 p) (sWit p e) e))]
  else triv

def FC (p e : ℕ) : List ℕ :=
  if tg p = 4 then [pos (iSat p e), neg (iSat (b2 p) e)] else triv

def Ar1 (p : ℕ) : List ℕ :=
  if tg p = 3 ∨ tg p = 6 then [neg (iAr p)]
  else if tg p = 4 then [neg (iAr p), pos (iAr (b1 p))] else triv

def Ar2 (p : ℕ) : List ℕ :=
  if tg p = 4 ∨ tg p = 5 then [neg (iAr p), pos (iAr (b2 p))] else triv

def cl (j : ℕ) : List ℕ :=
  if tg j = 0 then [pos (iEq (q1 j) (q1 j))]
  else if tg j = 1 then [neg (iEq (q1 j) (q2 j)), pos (iEq (q2 j) (q1 j))]
  else if tg j = 2 then [neg (iEq (q1 j) (q2 j)), neg (iEq (q2 j) (q3 j)), pos (iEq (q1 j) (q3 j))]
  else if tg j = 3 then [neg (iEq (q1 j) (q2 j)), neg (iEq (q3 j) (q4 j)),
    pos (iEq (cAdd (q1 j) (q3 j)) (cAdd (q2 j) (q4 j)))]
  else if tg j = 4 then [neg (iEq (q1 j) (q2 j)), neg (iEq (q3 j) (q4 j)),
    pos (iEq (cMul (q1 j) (q3 j)) (cMul (q2 j) (q4 j)))]
  else if tg j = 5 then [neg (iEq (q1 j) (q2 j)), neg (iEq (q3 j) (q4 j)),
    neg (iLt (q1 j) (q3 j)), pos (iLt (q2 j) (q4 j))]
  else if tg j = 6 then [neg (iEq (q1 j) (q2 j)), neg (iMem (q1 j) (q3 j)), pos (iMem (q2 j) (q3 j))]
  else if tg j = 7 then TmCl (q1 j) (q2 j)
  else if tg j = 8 then SvCl1 (q1 j) (q2 j) (q3 j)
  else if tg j = 9 then SvCl2 (q1 j) (q2 j) (q3 j)
  else if tg j = 10 then FA (q1 j) (q2 j) (q3 j)
  else if tg j = 11 then FB (q1 j) (q2 j)
  else if tg j = 12 then FC (q1 j) (q2 j)
  else if tg j = 13 then [neg (iMem (q4 j) (sComp (q1 j) (q2 j) (q3 j))),
    pos (iSat (q1 j) (eN (q2 j) (q4 j) (q3 j)))]
  else if tg j = 14 then [pos (iMem (q4 j) (sComp (q1 j) (q2 j) (q3 j))),
    neg (iSat (q1 j) (eN (q2 j) (q4 j) (q3 j)))]
  else if tg j = 15 then [pos (iSat AXc 0)]
  else if tg j = 16 then Ar1 (q1 j)
  else if tg j = 17 then Ar2 (q1 j)
  else triv

def J (k x1 x2 x3 x4 : ℕ) : ℕ := Nat.pair k (Nat.pair x1 (Nat.pair x2 (Nat.pair x3 x4)))
@[simp] lemma tg_J (k x1 x2 x3 x4 : ℕ) : tg (J k x1 x2 x3 x4) = k := by simp [J, tg]
@[simp] lemma q1_J (k x1 x2 x3 x4 : ℕ) : q1 (J k x1 x2 x3 x4) = x1 := by simp [J, q1, bd]
@[simp] lemma q2_J (k x1 x2 x3 x4 : ℕ) : q2 (J k x1 x2 x3 x4) = x2 := by simp [J, q2, bd]
@[simp] lemma q3_J (k x1 x2 x3 x4 : ℕ) : q3 (J k x1 x2 x3 x4) = x3 := by simp [J, q3, bd]
@[simp] lemma q4_J (k x1 x2 x3 x4 : ℕ) : q4 (J k x1 x2 x3 x4) = x4 := by simp [J, q4, bd]

def LitT (v : ℕ → Bool) (l : ℕ) : Prop := v (l / 2) = decide (l % 2 = 1)
@[simp] lemma LitT_pos (v : ℕ → Bool) (i : ℕ) : LitT v (pos i) ↔ v i = true := by
  have h1 : (2 * i + 1) / 2 = i := by omega
  have h2 : (2 * i + 1) % 2 = 1 := by omega
  simp [LitT, pos, h1, h2]
@[simp] lemma LitT_neg (v : ℕ → Bool) (i : ℕ) : LitT v (neg i) ↔ v i = false := by
  have h1 : (2 * i) / 2 = i := by omega
  have h2 : (2 * i) % 2 = 0 := by omega
  simp [LitT, neg, h1, h2]
def ClT (v : ℕ → Bool) (c : List ℕ) : Prop := ∃ l ∈ c, LitT v l
def AllCl (v : ℕ → Bool) : Prop := ∀ j, ClT v (cl j)

section HM
variable {v : ℕ → Bool} (hv : AllCl v)
include hv

lemma ce_refl (a : ℕ) : v (iEq a a) = true := by
  have := hv (J 0 a 0 0 0); simpa [cl, ClT] using this
lemma ce_symm {a b : ℕ} (h : v (iEq a b) = true) : v (iEq b a) = true := by
  have := hv (J 1 a b 0 0); simp [cl, ClT] at this; simp_all
lemma ce_trans {a b c : ℕ} (h1 : v (iEq a b) = true) (h2 : v (iEq b c) = true) :
    v (iEq a c) = true := by
  have := hv (J 2 a b c 0); simp [cl, ClT] at this; simp_all
lemma ce_add {a b c d : ℕ} (h1 : v (iEq a b) = true) (h2 : v (iEq c d) = true) :
    v (iEq (cAdd a c) (cAdd b d)) = true := by
  have := hv (J 3 a b c d); simp [cl, ClT] at this; simp_all
lemma ce_mul {a b c d : ℕ} (h1 : v (iEq a b) = true) (h2 : v (iEq c d) = true) :
    v (iEq (cMul a c) (cMul b d)) = true := by
  have := hv (J 4 a b c d); simp [cl, ClT] at this; simp_all
lemma ce_lt {a b c d : ℕ} (h1 : v (iEq a b) = true) (h2 : v (iEq c d) = true)
    (h3 : v (iLt a c) = true) : v (iLt b d) = true := by
  have := hv (J 5 a b c d); simp [cl, ClT] at this; simp_all
lemma ce_mem {a b X : ℕ} (h1 : v (iEq a b) = true) (h3 : v (iMem a X) = true) :
    v (iMem b X) = true := by
  have := hv (J 6 a b X 0); simp [cl, ClT] at this; simp_all

def Vset : Setoid ℕ where
  r a b := v (iEq a b) = true
  iseqv := ⟨ce_refl hv, ce_symm hv, ce_trans hv⟩

def MV : Type := Quotient (Vset hv)

def mkV (a : ℕ) : MV hv := Quotient.mk (Vset hv) a

lemma mkV_eq {a b : ℕ} : mkV hv a = mkV hv b ↔ v (iEq a b) = true :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

lemma mkV_surj (x : MV hv) : ∃ a, mkV hv a = x := Quotient.exists_rep x

def ltV (x y : MV hv) : Prop :=
  Quotient.lift₂ (s₁ := Vset hv) (s₂ := Vset hv) (fun a b => v (iLt a b) = true) (fun a b c d h1 h2 =>
    propext ⟨fun h => ce_lt hv h1 h2 h, fun h => ce_lt hv (ce_symm hv h1) (ce_symm hv h2) h⟩) x y

def extV (X : ℕ) : Set (MV hv) :=
  {x | Quotient.lift (s := Vset hv) (fun a => v (iMem a X) = true) (fun a b h =>
    propext ⟨fun h' => ce_mem hv h h', fun h' => ce_mem hv (ce_symm hv h) h'⟩) x}

lemma mem_extV (a X : ℕ) : mkV hv a ∈ extV hv X ↔ v (iMem a X) = true := Iff.rfl
lemma ltV_mk (a b : ℕ) : ltV hv (mkV hv a) (mkV hv b) ↔ v (iLt a b) = true := Iff.rfl

def HV : HenkinModel (MV hv) where
  zero := mkV hv cZ
  one := mkV hv cO
  add := Quotient.map₂ (sa := Vset hv) (sb := Vset hv) (sc := Vset hv) cAdd
    (fun _ _ h1 _ _ h2 => ce_add hv h1 h2)
  mul := Quotient.map₂ (sa := Vset hv) (sb := Vset hv) (sc := Vset hv) cMul
    (fun _ _ h1 _ _ h2 => ce_mul hv h1 h2)
  lt := ltV hv
  sets := Set.range (extV hv)

lemma HV_add (a b : ℕ) : (HV hv).add (mkV hv a) (mkV hv b) = mkV hv (cAdd a b) := rfl
lemma HV_lt (a b : ℕ) : (HV hv).lt (mkV hv a) (mkV hv b) ↔ v (iLt a b) = true := Iff.rfl
lemma HV_mul (a b : ℕ) : (HV hv).mul (mkV hv a) (mkV hv b) = mkV hv (cMul a b) := rfl

def ρV (e : ℕ) : ℕ → MV hv := fun i => mkV hv (cTm (Nat.pair 1 i) e)
def σV (e : ℕ) : ℕ → (HV hv).sets := fun i => ⟨extV hv (sVar i e), Set.mem_range_self _⟩


lemma evalT_V (t : ℕ) : ∀ e, (HV hv).evalT (ρV hv e) (decT t) = mkV hv (cTm t e) := by
  induction t using Nat.strong_induction_on with
  | _ t IH =>
  intro e
  have hc := hv (J 7 t e 0 0)
  simp only [cl, tg_J, q1_J, q2_J] at hc
  simp only [show ¬ (7 = 0) by decide, show ¬ (7 = 1) by decide, show ¬ (7 = 2) by decide,
    show ¬ (7 = 3) by decide, show ¬ (7 = 4) by decide, show ¬ (7 = 5) by decide,
    show ¬ (7 = 6) by decide, if_false, if_true] at hc
  rw [decT]
  unfold TmCl at hc
  by_cases h0 : tg t = 0
  · rw [dif_pos h0]
    simp [h0, ClT] at hc
    simp only [evalT_zero]; exact ((mkV_eq hv).2 hc).symm
  rw [dif_neg h0]
  by_cases h1 : tg t = 1
  · rw [if_pos h1]
    have : t = Nat.pair 1 (bd t) := by rw [← h1]; exact (Nat.pair_unpair t).symm
    simp only [evalT_var, ρV]; rw [← this]
  rw [if_neg h1]
  by_cases h3 : tg t = 3
  · rw [if_pos h3]; simp [h1, h3, ClT] at hc
    simp only [evalT_one]; exact ((mkV_eq hv).2 hc).symm
  rw [if_neg h3]
  by_cases h4 : tg t = 4
  · rw [if_pos h4]; simp [h1, h3, h4, ClT] at hc
    simp only [evalT_add, IH _ (b1_lt h0), IH _ (b2_lt h0), HV_add]
    exact ((mkV_eq hv).2 hc).symm
  rw [if_neg h4]
  by_cases h5 : tg t = 5
  · rw [if_pos h5]; simp [h1, h3, h4, h5, ClT] at hc
    simp only [evalT_mul, IH _ (b1_lt h0), IH _ (b2_lt h0), HV_mul]
    exact ((mkV_eq hv).2 hc).symm
  rw [if_neg h5]
  simp [h1, h3, h4, h5, ClT] at hc
  simp only [evalT_zero]; exact ((mkV_eq hv).2 hc).symm


lemma n7 : ∀ k : ℕ, k ∈ [0,1,2,3,4,5,6] → (7 = k) = False := by decide

lemma ρV_eN (i a e : ℕ) : ρV hv (eN i a e) = Function.update (ρV hv e) i (mkV hv a) := by
  funext j
  have hc := hv (J 7 (Nat.pair 1 j) (eN i a e) 0 0)
  simp [cl, TmCl, eN, ClT] at hc
  simp only [ρV, Function.update_apply]
  by_cases h : j = i
  · subst h; simp at hc; simp; exact (mkV_eq hv).2 hc
  · rw [if_neg (Ne.symm h)] at hc; simp at hc; rw [if_neg h]; simp only [eN]
    exact (mkV_eq hv).2 hc

lemma ρV_eS (i X e : ℕ) : ρV hv (eS i X e) = ρV hv e := by
  funext j
  have hc := hv (J 7 (Nat.pair 1 j) (eS i X e) 0 0)
  simp [cl, TmCl, eS, ClT, List.mem_singleton, exists_eq_left, LitT_pos] at hc
  simp only [ρV, eS]; exact (mkV_eq hv).2 hc

lemma σV_eN (i a e : ℕ) : σV hv (eN i a e) = σV hv e := by
  funext j
  apply Subtype.ext
  ext x
  obtain ⟨b, rfl⟩ := mkV_surj hv x
  have h1 := hv (J 8 j (eN i a e) b 0)
  have h2 := hv (J 9 j (eN i a e) b 0)
  simp [cl, SvCl1, SvCl2, eN, ClT] at h1 h2
  simp only [σV, mem_extV, eN] at *
  constructor
  · intro h; simp_all
  · intro h; simp_all

lemma σV_eS (i X e : ℕ) :
    σV hv (eS i X e) = Function.update (σV hv e) i ⟨extV hv X, Set.mem_range_self _⟩ := by
  funext j
  apply Subtype.ext
  ext x
  obtain ⟨b, rfl⟩ := mkV_surj hv x
  have h1 := hv (J 8 j (eS i X e) b 0)
  have h2 := hv (J 9 j (eS i X e) b 0)
  simp [cl, SvCl1, SvCl2, eS, ClT] at h1 h2
  simp only [σV, Function.update_apply, eS] at *
  by_cases h : j = i
  · subst h; simp at h1 h2; simp only [if_true, mem_extV]
    constructor
    · intro h; simp_all
    · intro h; simp_all
  · rw [if_neg (Ne.symm h)] at h1 h2; rw [if_neg h]; simp only [mem_extV]
    constructor
    · intro h; simp_all
    · intro h; simp_all


lemma satV (p : ℕ) : ∀ e, (HV hv).Sat (decF p) (ρV hv e) (σV hv e) ↔ v (iSat p e) = true := by
  induction p using Nat.strong_induction_on with
  | _ p IH =>
  intro e
  have hA := fun a => hv (J 10 p e a 0)
  have hB := hv (J 11 p e 0 0)
  have hC := hv (J 12 p e 0 0)
  simp only [cl, tg_J, q1_J, q2_J, q3_J] at hA hB hC
  simp only [show ¬ (10 = 0) by decide, show ¬ (10 = 1) by decide, show ¬ (10 = 2) by decide,
    show ¬ (10 = 3) by decide, show ¬ (10 = 4) by decide, show ¬ (10 = 5) by decide,
    show ¬ (10 = 6) by decide, show ¬ (10 = 7) by decide, show ¬ (10 = 8) by decide,
    show ¬ (10 = 9) by decide, if_false, if_true] at hA
  simp only [show ¬ (11 = 0) by decide, show ¬ (11 = 1) by decide, show ¬ (11 = 2) by decide,
    show ¬ (11 = 3) by decide, show ¬ (11 = 4) by decide, show ¬ (11 = 5) by decide,
    show ¬ (11 = 6) by decide, show ¬ (11 = 7) by decide, show ¬ (11 = 8) by decide,
    show ¬ (11 = 9) by decide, show ¬ (11 = 10) by decide, if_false, if_true] at hB
  simp only [show ¬ (12 = 0) by decide, show ¬ (12 = 1) by decide, show ¬ (12 = 2) by decide,
    show ¬ (12 = 3) by decide, show ¬ (12 = 4) by decide, show ¬ (12 = 5) by decide,
    show ¬ (12 = 6) by decide, show ¬ (12 = 7) by decide, show ¬ (12 = 8) by decide,
    show ¬ (12 = 9) by decide, show ¬ (12 = 10) by decide, show ¬ (12 = 11) by decide,
    if_false, if_true] at hC
  unfold FA at hA; unfold FB at hB; unfold FC at hC
  rw [decF]
  by_cases h0 : tg p = 0
  · rw [dif_pos h0]
    have := hA 0; simp [h0, ClT] at this
    simp [this]
  rw [dif_neg h0]
  by_cases h1 : tg p = 1
  · rw [if_pos h1]
    have := hA 0; simp [h1, ClT] at this hB
    simp only [sat_eq, evalT_V hv, mkV_eq hv]
    constructor
    · intro h; simp_all
    · intro h; simp_all
  rw [if_neg h1]
  by_cases h2 : tg p = 2
  · rw [if_pos h2]
    have := hA 0; simp [h1, h2, ClT] at this hB
    simp only [sat_lt, evalT_V hv]
    rw [HV_lt]
    constructor
    · intro h; simp_all
    · intro h; simp_all
  rw [if_neg h2]
  by_cases h3 : tg p = 3
  · rw [if_pos h3]
    have := hA 0; simp [h1, h2, h3, ClT] at this hB
    simp only [sat_mem, evalT_V hv]
    show mkV hv _ ∈ extV hv _ ↔ _
    rw [mem_extV]
    constructor
    · intro h; simp_all
    · intro h; simp_all
  rw [if_neg h3]
  by_cases h4 : tg p = 4
  · rw [if_pos h4]
    have := hA 0; simp [h1, h2, h3, h4, ClT] at this hB hC
    simp only [sat_imp, IH _ (b1_lt h0), IH _ (b2_lt h0)]
    constructor
    · intro h
      rcases hB with hB | hB
      · exact hB
      · rcases hC with hC | hC
        · exact hC
        · exact absurd (h hB) (by simp [hC])
    · intro h hb1
      rcases this with t | t | t
      · simp [t] at h
      · simp [t] at hb1
      · exact t
  rw [if_neg h4]
  by_cases h5 : tg p = 5
  · rw [if_pos h5]
    simp [h1, h2, h3, h4, h5, ClT] at hA hB
    simp only [sat_allN]
    constructor
    · intro h
      rcases hB with hB | hB
      · exact hB
      · have := h (mkV hv (cWit p e))
        rw [← ρV_eN, ← σV_eN hv (b1 p) (cWit p e) e, IH _ (b2_lt h0)] at this
        simp [hB] at this
    · intro h m
      obtain ⟨a, rfl⟩ := mkV_surj hv m
      rw [← ρV_eN, ← σV_eN hv (b1 p) a e, IH _ (b2_lt h0)]
      rcases hA a with t | t
      · simp [t] at h
      · exact t
  rw [if_neg h5]
  by_cases h6 : tg p = 6
  · rw [if_pos h6]
    simp [h1, h2, h3, h4, h5, h6, ClT] at hA hB
    simp only [sat_allS]
    constructor
    · intro h
      rcases hB with hB | hB
      · exact hB
      · have := h ⟨extV hv (sWit p e), Set.mem_range_self _⟩
        rw [← ρV_eS hv (b1 p) (sWit p e) e, ← σV_eS, IH _ (b2_lt h0)] at this
        simp [hB] at this
    · intro h X
      obtain ⟨Y, hY⟩ := X.2
      have hX : X = ⟨extV hv Y, Set.mem_range_self _⟩ := Subtype.ext hY.symm
      rw [hX, ← ρV_eS hv (b1 p) Y e, ← σV_eS, IH _ (b2_lt h0)]
      rcases hA Y with t | t
      · simp [t] at h
      · exact t
  rw [if_neg h6]
  have := hA 0; simp [h1, h2, h3, h4, h5, h6, ClT] at this
  simp [this]


lemma sat_AX : (HV hv).Sat AXF (ρV hv 0) (σV hv 0) := by
  have h := hv (J 15 0 0 0 0)
  simp [cl, ClT] at h
  rw [← satV hv, AXc, decF_encF] at h
  exact h

lemma exists_env (ρ : ℕ → MV hv) (σ : ℕ → (HV hv).sets) (N : ℕ) :
    ∃ e, (∀ k < N, ρV hv e k = ρ k) ∧ (∀ k < N, σV hv e k = σ k) := by
  induction N with
  | zero => exact ⟨0, fun k hk => absurd hk (by omega), fun k hk => absurd hk (by omega)⟩
  | succ N ih =>
    obtain ⟨e, h1, h2⟩ := ih
    obtain ⟨r, hr⟩ := mkV_surj hv (ρ N)
    obtain ⟨Y, hY⟩ := (σ N).2
    refine ⟨eN N r (eS N Y e), fun k hk => ?_, fun k hk => ?_⟩
    · rw [ρV_eN, ρV_eS, Function.update_apply]
      split_ifs with h
      · subst h; exact hr
      · exact h1 k (by omega)
    · rw [σV_eN, σV_eS, Function.update_apply]
      split_ifs with h
      · subst h; exact Subtype.ext hY
      · exact h2 k (by omega)

end HM

section Agree
variable {M : Type} (𝔐 : HenkinModel M)

def vb : NTerm → ℕ
  | .var i => i + 1
  | .zero => 0
  | .one => 0
  | .add t s => max (vb t) (vb s)
  | .mul t s => max (vb t) (vb s)

def fb : Formula → ℕ
  | .eq t s => max (vb t) (vb s)
  | .lt t s => max (vb t) (vb s)
  | .mem t i => max (vb t) (i + 1)
  | .falsum => 0
  | .imp φ ψ => max (fb φ) (fb ψ)
  | .allN i φ => max (i + 1) (fb φ)
  | .allS i φ => max (i + 1) (fb φ)

lemma evalT_agree (t : NTerm) (ρ ρ' : ℕ → M) (h : ∀ k < vb t, ρ k = ρ' k) :
    𝔐.evalT ρ t = 𝔐.evalT ρ' t := by
  induction t with
  | var i => exact h i (by simp [vb])
  | zero => rfl
  | one => rfl
  | add t s ht hs =>
    simp only [evalT_add]
    rw [ht (fun k hk => h k (by simp [vb]; omega)), hs (fun k hk => h k (by simp [vb]; omega))]
  | mul t s ht hs =>
    simp only [evalT_mul]
    rw [ht (fun k hk => h k (by simp [vb]; omega)), hs (fun k hk => h k (by simp [vb]; omega))]

lemma sat_agree (φ : Formula) : ∀ (ρ ρ' : ℕ → M) (σ σ' : ℕ → 𝔐.sets),
    (∀ k < fb φ, ρ k = ρ' k) → (∀ k < fb φ, σ k = σ' k) → (𝔐.Sat φ ρ σ ↔ 𝔐.Sat φ ρ' σ') := by
  induction φ with
  | eq t s =>
    intro ρ ρ' σ σ' h1 _
    simp only [sat_eq]
    rw [evalT_agree 𝔐 t ρ ρ' (fun k hk => h1 k (by simp [fb]; omega)),
      evalT_agree 𝔐 s ρ ρ' (fun k hk => h1 k (by simp [fb]; omega))]
  | lt t s =>
    intro ρ ρ' σ σ' h1 _
    simp only [sat_lt]
    rw [evalT_agree 𝔐 t ρ ρ' (fun k hk => h1 k (by simp [fb]; omega)),
      evalT_agree 𝔐 s ρ ρ' (fun k hk => h1 k (by simp [fb]; omega))]
  | mem t i =>
    intro ρ ρ' σ σ' h1 h2
    simp only [sat_mem]
    rw [evalT_agree 𝔐 t ρ ρ' (fun k hk => h1 k (by simp [fb]; omega)),
      h2 i (by simp [fb])]
  | falsum => intros; rfl
  | imp φ ψ hφ hψ =>
    intro ρ ρ' σ σ' h1 h2
    simp only [sat_imp]
    rw [hφ ρ ρ' σ σ' (fun k hk => h1 k (by simp [fb]; omega)) (fun k hk => h2 k (by simp [fb]; omega)),
      hψ ρ ρ' σ σ' (fun k hk => h1 k (by simp [fb]; omega)) (fun k hk => h2 k (by simp [fb]; omega))]
  | allN i φ hφ =>
    intro ρ ρ' σ σ' h1 h2
    simp only [sat_allN]
    apply forall_congr'; intro m
    apply hφ
    · intro k hk; simp only [Function.update_apply]; split_ifs
      · rfl
      · exact h1 k (by simp [fb]; omega)
    · intro k hk; exact h2 k (by simp [fb]; omega)
  | allS i φ hφ =>
    intro ρ ρ' σ σ' h1 h2
    simp only [sat_allS]
    apply forall_congr'; intro X
    apply hφ
    · intro k hk; exact h1 k (by simp [fb]; omega)
    · intro k hk; simp only [Function.update_apply]; split_ifs
      · rfl
      · exact h2 k (by simp [fb]; omega)

end Agree

section HM2
variable {v : ℕ → Bool} (hv : AllCl v)
include hv

lemma HV_comp (φ : Formula) (i : ℕ) (ρ : ℕ → MV hv) (σ : ℕ → (HV hv).sets) :
    ∃ X ∈ (HV hv).sets, ∀ m, m ∈ X ↔ (HV hv).Sat φ (Function.update ρ i m) σ := by
  obtain ⟨e, h1, h2⟩ := exists_env hv ρ σ (max (fb φ) (i + 1))
  refine ⟨extV hv (sComp (encF φ) i e), Set.mem_range_self _, fun m => ?_⟩
  obtain ⟨a, rfl⟩ := mkV_surj hv m
  have c1 := hv (J 13 (encF φ) i e a)
  have c2 := hv (J 14 (encF φ) i e a)
  simp [cl, ClT] at c1 c2
  rw [mem_extV]
  have key : (HV hv).Sat φ (Function.update ρ i (mkV hv a)) σ ↔ v (iSat (encF φ) (eN i a e)) = true := by
    rw [← satV hv, decF_encF, ρV_eN, σV_eN]
    apply sat_agree
    · intro k hk; simp only [Function.update_apply]; split_ifs
      · rfl
      · exact (h1 k (by omega)).symm
    · intro k hk; exact (h2 k (by omega)).symm
  rw [key]
  constructor
  · intro h; simp_all
  · intro h; simp_all


lemma HV_Z2 : (HV hv).IsZ2Model := by
  have h := sat_AX hv
  simp only [AXF, sat_and, sat_allN, sat_neg, sat_eq, sat_imp, sat_lt, sat_fIff, sat_fOr,
    sat_allS, sat_mem, evalT_add, evalT_mul, evalT_one, evalT_zero, evalT_var,
    Function.update_apply] at h
  obtain ⟨⟨⟨a1, a2⟩, a3, a4⟩, ⟨a5, a6⟩, a7, a8, a9⟩ := h
  refine ⟨fun n => by simpa using a1 n, fun m n => by simpa using a2 m n, fun m => by simpa using a3 m,
    fun m n => by simpa using a4 m n, fun m => by simpa using a5 m, fun m n => by simpa using a6 m n,
    fun m => by simpa using a7 m, fun m n => by simpa using a8 m n, ?_, HV_comp hv⟩
  intro X hX h0 hs n
  have := a9 ⟨X, hX⟩
  simp at this
  exact this h0 hs n

def cImp (q r : ℕ) : ℕ := mk2 4 q r
def cNeg (q : ℕ) : ℕ := cImp q 0
def cAnd (q r : ℕ) : ℕ := cNeg (cImp q (cNeg r))
def cAllN (i q : ℕ) : ℕ := mk2 5 i q
def cExN (i q : ℕ) : ℕ := cNeg (cAllN i (cNeg q))
def cAllS (i q : ℕ) : ℕ := mk2 6 i q
def cMemV (k i : ℕ) : ℕ := mk2 3 (Nat.pair 1 k) i
def wfc (p : ℕ) : ℕ :=
  cAllS 0 (cImp (cExN 1 (cMemV 1 0)) (cExN 1 (cAnd (cMemV 1 0) (cAllN 0 (cImp p (cNeg (cMemV 0 0)))))))

omit hv in
lemma decT_var (k : ℕ) : decT (Nat.pair 1 k) = .var k := by rw [decT]; simp

omit hv in
lemma decF_wfc (p : ℕ) : decF (wfc p) = wfSentence (decF p) := by
  simp [wfc, cAllS, cImp, cExN, cNeg, cAnd, cAllN, cMemV, decF_imp, decF_allN, decF_allS, decF_mem,
    decF_zero, decT_var, wfSentence, Formula.exN, Formula.and, Formula.neg]

lemma HV_refutes (p : ℕ) (hw : v (iSat (wfc p) 0) = false) : ¬ Z2Proves (wfSentence (decF p)) := by
  intro h
  have := h (MV hv) (HV hv) (HV_Z2 hv) (ρV hv 0) (σV hv 0)
  rw [← decF_wfc, satV hv] at this
  simp [hw] at this

end HM2
section StdV

def toS (σ : ℕ → Set ℕ) : ℕ → standardModel.sets := fun i => ⟨σ i, Set.mem_univ _⟩

lemma toS_update (σ : ℕ → Set ℕ) (i : ℕ) (X : Set ℕ) :
    toS (Function.update σ i X) = Function.update (toS σ) i ⟨X, Set.mem_univ _⟩ := by
  funext j; simp only [toS, Function.update_apply]; split_ifs <;> rfl

structure Itp where
  num : ℕ
  set : Set ℕ
  ρ : ℕ → ℕ
  σ : ℕ → Set ℕ

open Classical in
noncomputable def witN (p : ℕ) (ρ : ℕ → ℕ) (σ : ℕ → Set ℕ) : ℕ :=
  if h : ∃ m, ¬ standardModel.Sat (decF (b2 p)) (Function.update ρ (b1 p) m) (toS σ) then h.choose
  else 0

open Classical in
noncomputable def witS (p : ℕ) (ρ : ℕ → ℕ) (σ : ℕ → Set ℕ) : Set ℕ :=
  if h : ∃ X : Set ℕ, ¬ standardModel.Sat (decF (b2 p)) ρ (toS (Function.update σ (b1 p) X)) then
    h.choose else ∅

noncomputable def SI (n : ℕ) : Itp :=
  if h : tg n = 0 then ⟨0, ∅, fun _ => 0, fun _ => ∅⟩ else
  let A := SI (b1 n)
  let B := SI (b2 n)
  let C := SI (b21 n)
  let D := SI (b22 n)
  { num := if tg n = 1 then 0 else if tg n = 2 then 1 else if tg n = 3 then A.num + B.num
      else if tg n = 4 then A.num * B.num
      else if tg n = 5 then standardModel.evalT B.ρ (decT (b1 n))
      else if tg n = 6 then witN (b1 n) B.ρ B.σ else 0
    set := if tg n = 1 then B.σ (b1 n)
      else if tg n = 2 then {m | standardModel.Sat (decF (b1 n)) (Function.update D.ρ (b21 n) m) (toS D.σ)}
      else if tg n = 3 then witS (b1 n) B.ρ B.σ else ∅
    ρ := if tg n = 1 then Function.update D.ρ (b1 n) C.num
      else if tg n = 2 then D.ρ else fun _ => 0
    σ := if tg n = 1 then D.σ
      else if tg n = 2 then Function.update D.σ (b1 n) C.set else fun _ => ∅ }
termination_by n
decreasing_by all_goals first | exact b1_lt h | exact b2_lt h | exact b21_lt h | exact b22_lt h

lemma SI_eq (n : ℕ) (h : tg n ≠ 0) : SI n =
  { num := if tg n = 1 then 0 else if tg n = 2 then 1 else if tg n = 3 then (SI (b1 n)).num + (SI (b2 n)).num
      else if tg n = 4 then (SI (b1 n)).num * (SI (b2 n)).num
      else if tg n = 5 then standardModel.evalT (SI (b2 n)).ρ (decT (b1 n))
      else if tg n = 6 then witN (b1 n) (SI (b2 n)).ρ (SI (b2 n)).σ else 0
    set := if tg n = 1 then (SI (b2 n)).σ (b1 n)
      else if tg n = 2 then {m | standardModel.Sat (decF (b1 n))
        (Function.update (SI (b22 n)).ρ (b21 n) m) (toS (SI (b22 n)).σ)}
      else if tg n = 3 then witS (b1 n) (SI (b2 n)).ρ (SI (b2 n)).σ else ∅
    ρ := if tg n = 1 then Function.update (SI (b22 n)).ρ (b1 n) (SI (b21 n)).num
      else if tg n = 2 then (SI (b22 n)).ρ else fun _ => 0
    σ := if tg n = 1 then (SI (b22 n)).σ
      else if tg n = 2 then Function.update (SI (b22 n)).σ (b1 n) (SI (b21 n)).set
        else fun _ => ∅ } := by
  rw [SI, dif_neg h]

lemma SI_zero_tag (n : ℕ) (h : tg n = 0) : SI n = ⟨0, ∅, fun _ => 0, fun _ => ∅⟩ := by
  rw [SI, dif_pos h]

@[simp] lemma SI_cZ : (SI cZ).num = 0 := by rw [SI_eq _ (by simp [cZ])]; simp [cZ]
@[simp] lemma SI_cO : (SI cO).num = 1 := by rw [SI_eq _ (by simp [cO])]; simp [cO]
@[simp] lemma SI_cAdd (a b : ℕ) : (SI (cAdd a b)).num = (SI a).num + (SI b).num := by
  rw [SI_eq _ (by simp [cAdd])]; simp [cAdd]
@[simp] lemma SI_cMul (a b : ℕ) : (SI (cMul a b)).num = (SI a).num * (SI b).num := by
  rw [SI_eq _ (by simp [cMul])]; simp [cMul]
@[simp] lemma SI_cTm (t e : ℕ) : (SI (cTm t e)).num = standardModel.evalT (SI e).ρ (decT t) := by
  rw [SI_eq _ (by simp [cTm])]; simp [cTm]
@[simp] lemma SI_cWit (p e : ℕ) : (SI (cWit p e)).num = witN p (SI e).ρ (SI e).σ := by
  rw [SI_eq _ (by simp [cWit])]; simp [cWit]
@[simp] lemma SI_sVar (i e : ℕ) : (SI (sVar i e)).set = (SI e).σ i := by
  rw [SI_eq _ (by simp [sVar])]; simp [sVar]
@[simp] lemma SI_sComp (p i e : ℕ) : (SI (sComp p i e)).set =
    {m | standardModel.Sat (decF p) (Function.update (SI e).ρ i m) (toS (SI e).σ)} := by
  rw [SI_eq _ (by simp [sComp])]; simp [sComp]
@[simp] lemma SI_sWit (p e : ℕ) : (SI (sWit p e)).set = witS p (SI e).ρ (SI e).σ := by
  rw [SI_eq _ (by simp [sWit])]; simp [sWit]
@[simp] lemma SI_eN_ρ (i a e : ℕ) : (SI (eN i a e)).ρ = Function.update (SI e).ρ i (SI a).num := by
  rw [SI_eq _ (by simp [eN])]; simp [eN]
@[simp] lemma SI_eN_σ (i a e : ℕ) : (SI (eN i a e)).σ = (SI e).σ := by
  rw [SI_eq _ (by simp [eN])]; simp [eN]
@[simp] lemma SI_eS_ρ (i X e : ℕ) : (SI (eS i X e)).ρ = (SI e).ρ := by
  rw [SI_eq _ (by simp [eS])]; simp [eS]
@[simp] lemma SI_eS_σ (i X e : ℕ) : (SI (eS i X e)).σ = Function.update (SI e).σ i (SI X).set := by
  rw [SI_eq _ (by simp [eS])]; simp [eS]
lemma SI_ρ_junk (e : ℕ) (h1 : tg e ≠ 1) (h2 : tg e ≠ 2) : (SI e).ρ = fun _ => 0 := by
  by_cases h : tg e = 0
  · rw [SI_zero_tag _ h]
  · rw [SI_eq _ h]; simp [h1, h2]

def VP (n : ℕ) : Prop :=
  if tg n = 0 then (SI (b1 n)).num = (SI (b2 n)).num
  else if tg n = 1 then (SI (b1 n)).num < (SI (b2 n)).num
  else if tg n = 2 then (SI (b1 n)).num ∈ (SI (b2 n)).set
  else if tg n = 3 then standardModel.Sat (decF (b1 n)) (SI (b2 n)).ρ (toS (SI (b2 n)).σ)
  else if tg n = 4 then (decF (bd n)).IsArithmetical
  else False

noncomputable def vstd (n : ℕ) : Bool := @decide (VP n) (Classical.propDecidable _)

lemma vstd_iff (n : ℕ) : vstd n = true ↔ VP n := @decide_eq_true_iff _ (Classical.propDecidable _)

@[simp] lemma vstd_eq (a b : ℕ) : vstd (iEq a b) = true ↔ (SI a).num = (SI b).num := by
  rw [vstd_iff]; simp [VP, iEq]
@[simp] lemma vstd_lt (a b : ℕ) : vstd (iLt a b) = true ↔ (SI a).num < (SI b).num := by
  rw [vstd_iff]; simp [VP, iLt]
@[simp] lemma vstd_mem (a X : ℕ) : vstd (iMem a X) = true ↔ (SI a).num ∈ (SI X).set := by
  rw [vstd_iff]; simp [VP, iMem]
@[simp] lemma vstd_sat (p e : ℕ) : vstd (iSat p e) = true ↔
    standardModel.Sat (decF p) (SI e).ρ (toS (SI e).σ) := by
  rw [vstd_iff]; simp [VP, iSat]
@[simp] lemma vstd_ar (p : ℕ) : vstd (iAr p) = true ↔ (decF p).IsArithmetical := by
  rw [vstd_iff]; simp [VP, iAr]


@[simp] lemma std_zero : standardModel.zero = 0 := rfl
@[simp] lemma std_one : standardModel.one = 1 := rfl
@[simp] lemma std_add (a b : ℕ) : standardModel.add a b = a + b := rfl
@[simp] lemma std_mul (a b : ℕ) : standardModel.mul a b = a * b := rfl
@[simp] lemma std_lt (a b : ℕ) : standardModel.lt a b ↔ a < b := Iff.rfl

@[simp] lemma vstd_false (n : ℕ) : vstd n = false ↔ ¬ vstd n = true := by simp

lemma decF_t (p : ℕ) (h : tg p ≠ 0) : decF p =
    if tg p = 1 then .eq (decT (b1 p)) (decT (b2 p))
    else if tg p = 2 then .lt (decT (b1 p)) (decT (b2 p))
    else if tg p = 3 then .mem (decT (b1 p)) (b2 p)
    else if tg p = 4 then .imp (decF (b1 p)) (decF (b2 p))
    else if tg p = 5 then .allN (b1 p) (decF (b2 p))
    else if tg p = 6 then .allS (b1 p) (decF (b2 p))
    else .falsum := by
  rw [decF, dif_neg h]

lemma decT_t (t : ℕ) (h : tg t ≠ 0) : decT t =
    if tg t = 1 then .var (bd t)
    else if tg t = 3 then .one
    else if tg t = 4 then .add (decT (b1 t)) (decT (b2 t))
    else if tg t = 5 then .mul (decT (b1 t)) (decT (b2 t))
    else .zero := by
  rw [decT, dif_neg h]

lemma decT_0 (t : ℕ) (h : tg t = 0) : decT t = .zero := by rw [decT, dif_pos h]
lemma decF_0 (p : ℕ) (h : tg p = 0) : decF p = .falsum := by rw [decF, dif_pos h]

lemma SI_ρ_t1 (e : ℕ) (h : tg e = 1) :
    (SI e).ρ = Function.update (SI (b22 e)).ρ (b1 e) (SI (b21 e)).num := by
  rw [SI_eq e (by omega)]; simp [h]
lemma SI_ρ_t2 (e : ℕ) (h : tg e = 2) : (SI e).ρ = (SI (b22 e)).ρ := by
  rw [SI_eq e (by omega)]; simp [h]
lemma SI_σ_t1 (e : ℕ) (h : tg e = 1) : (SI e).σ = (SI (b22 e)).σ := by
  rw [SI_eq e (by omega)]; simp [h]
lemma SI_σ_t2 (e : ℕ) (h : tg e = 2) :
    (SI e).σ = Function.update (SI (b22 e)).σ (b1 e) (SI (b21 e)).set := by
  rw [SI_eq e (by omega)]; simp [h]
lemma SI_σ_junk (e : ℕ) (h1 : tg e ≠ 1) (h2 : tg e ≠ 2) : (SI e).σ = fun _ => ∅ := by
  by_cases h : tg e = 0
  · rw [SI_zero_tag _ h]
  · rw [SI_eq _ h]; simp [h1, h2]

lemma witN_spec (p : ℕ) (ρ : ℕ → ℕ) (σ : ℕ → Set ℕ)
    (h : ∃ m, ¬ standardModel.Sat (decF (b2 p)) (Function.update ρ (b1 p) m) (toS σ)) :
    ¬ standardModel.Sat (decF (b2 p)) (Function.update ρ (b1 p) (witN p ρ σ)) (toS σ) := by
  rw [witN, dif_pos h]; exact h.choose_spec

lemma witS_spec (p : ℕ) (ρ : ℕ → ℕ) (σ : ℕ → Set ℕ)
    (h : ∃ X : Set ℕ, ¬ standardModel.Sat (decF (b2 p)) ρ (toS (Function.update σ (b1 p) X))) :
    ¬ standardModel.Sat (decF (b2 p)) ρ (toS (Function.update σ (b1 p) (witS p ρ σ))) := by
  rw [witS, dif_pos h]; exact h.choose_spec

lemma std_AX (ρ : ℕ → ℕ) (σ : ℕ → standardModel.sets) : standardModel.Sat AXF ρ σ := by
  simp only [AXF, sat_and, sat_allN, sat_neg, sat_eq, sat_imp, sat_lt, sat_fIff, sat_fOr,
    sat_allS, sat_mem, evalT_add, evalT_mul, evalT_one, evalT_zero, evalT_var,
    Function.update_apply]
  simp only [standardModel]
  refine ⟨⟨⟨fun m => by simp, fun m n => by simp⟩, fun m => by simp, fun m n => by simp; omega⟩,
    ⟨fun m => by simp, fun m n => by simp; ring⟩, fun m => by simp, fun m n => by simp; omega, ?_⟩
  intro X h0 hs n
  simp at h0 hs ⊢
  induction n with
  | zero => exact h0
  | succ n ih => exact hs n ih

lemma std_Tm (t e : ℕ) : ClT vstd (TmCl t e) := by
  unfold TmCl
  by_cases h0 : tg t = 0
  · simp [h0, ClT, decT_0 t h0]
  split_ifs with h1 h2 h3 h4 h5 h6 h7
  · simp [ClT, decT_t t h0, h1, SI_ρ_t1 e h2, h3]
  · simp [ClT, decT_t t h0, h1, SI_ρ_t1 e h2, h3, Function.update_apply, Ne.symm h3]
  · simp [ClT, decT_t t h0, h1, SI_ρ_t2 e h4]
  · simp [ClT, decT_t t h0, h1, SI_ρ_junk e h2 h4]
  · simp [ClT, decT_t t h0, h1, h5]
  · simp [ClT, decT_t t h0, h1, h5, h6]
  · simp [ClT, decT_t t h0, h1, h5, h6, h7]
  · simp [ClT, decT_t t h0, h1, h5, h6, h7]

lemma std_Sv1 (i e a : ℕ) : ClT vstd (SvCl1 i e a) := by
  unfold SvCl1
  split_ifs with h1 h2 h3
  · simp [ClT, SI_σ_t2 e h1, h2] <;> tauto
  · simp [ClT, SI_σ_t2 e h1, Function.update_apply, Ne.symm h2] <;> tauto
  · simp [ClT, SI_σ_t1 e h3] <;> tauto
  · simp [ClT, triv]

lemma std_Sv2 (i e a : ℕ) : ClT vstd (SvCl2 i e a) := by
  unfold SvCl2
  split_ifs with h1 h2 h3
  · simp [ClT, SI_σ_t2 e h1, h2] <;> tauto
  · simp [ClT, SI_σ_t2 e h1, Function.update_apply, Ne.symm h2] <;> tauto
  · simp [ClT, SI_σ_t1 e h3] <;> tauto
  · simp [ClT, triv]

lemma std_FA (p e a : ℕ) : ClT vstd (FA p e a) := by
  unfold FA
  by_cases h0 : tg p = 0
  · simp [h0, ClT, decF_0 p h0]
  split_ifs with h1 h2 h3 h4 h5 h6
  · simp [ClT, decF_t p h0, h1]; tauto
  · simp [ClT, decF_t p h0, h1, h2]; omega
  · simp [ClT, decF_t p h0, h1, h2, h3, toS]; tauto
  · simp [ClT, decF_t p h0, h1, h2, h3, h4]; tauto
  · simp [ClT, decF_t p h0, h1, h2, h3, h4, h5]
    by_contra hc; push Not at hc; exact hc.2 (hc.1 _)
  · simp [ClT, decF_t p h0, h1, h2, h3, h4, h5, h6, toS_update]
    by_contra hc; push Not at hc; exact hc.2 (hc.1 _ (Set.mem_univ _))
  · simp [ClT, decF_t p h0, h1, h2, h3, h4, h5, h6]

lemma std_FB (p e : ℕ) : ClT vstd (FB p e) := by
  unfold FB
  by_cases h0 : tg p = 0
  · simp [h0, ClT, triv]
  split_ifs with h1 h2 h3 h4 h5 h6
  · simp [ClT, decF_t p h0, h1]; tauto
  · simp [ClT, decF_t p h0, h1, h2]; omega
  · simp [ClT, decF_t p h0, h1, h2, h3, toS]; tauto
  · simp [ClT, decF_t p h0, h1, h2, h3, h4]; tauto
  · simp [ClT, decF_t p h0, h1, h2, h3, h4, h5]
    by_contra hc; push Not at hc
    exact witN_spec p _ _ hc.1 hc.2
  · simp [ClT, decF_t p h0, h1, h2, h3, h4, h5, h6, toS_update]
    by_contra hc; push Not at hc
    have := witS_spec p (SI e).ρ (SI e).σ (by
      obtain ⟨X, hm, hX⟩ := hc.1; exact ⟨X, by rw [toS_update]; exact hX⟩)
    rw [toS_update] at this
    exact this hc.2
  · simp [ClT, triv]

lemma std_FC (p e : ℕ) : ClT vstd (FC p e) := by
  unfold FC
  split_ifs with h4
  · have h0 : tg p ≠ 0 := by omega
    simp [ClT, decF_t p h0, h4]; tauto
  · simp [ClT, triv]

lemma std_Ar1 (p : ℕ) : ClT vstd (Ar1 p) := by
  unfold Ar1
  split_ifs with h1 h2
  · have h0 : tg p ≠ 0 := by omega
    rcases h1 with h1 | h1 <;> simp [ClT, decF_t p h0, h1, Formula.IsArithmetical]
  · have h0 : tg p ≠ 0 := by omega
    simp [ClT, decF_t p h0, h2, Formula.IsArithmetical]; tauto
  · simp [ClT, triv]

lemma std_Ar2 (p : ℕ) : ClT vstd (Ar2 p) := by
  unfold Ar2
  split_ifs with h1
  · have h0 : tg p ≠ 0 := by omega
    rcases h1 with h1 | h1 <;> simp [ClT, decF_t p h0, h1, Formula.IsArithmetical] <;> tauto
  · simp [ClT, triv]

lemma std_all : AllCl vstd := by
  intro j
  unfold cl
  generalize tg j = k
  generalize q1 j = x1
  generalize q2 j = x2
  generalize q3 j = x3
  generalize q4 j = x4
  rcases Nat.lt_or_ge k 18 with hk | hk
  · interval_cases k
    · simp [ClT]
    · simp [ClT]; tauto
    · simp [ClT]; omega
    · simp [ClT]; omega
    · simp [ClT]; by_contra hc; push Not at hc; rw [hc.1, hc.2.1] at hc; exact hc.2.2 rfl
    · simp [ClT]; omega
    · simp [ClT]; by_contra hc; push Not at hc; rw [← hc.1] at hc; exact hc.2.2 hc.2.1
    · simpa using std_Tm x1 x2
    · simpa using std_Sv1 x1 x2 x3
    · simpa using std_Sv2 x1 x2 x3
    · simpa using std_FA x1 x2 x3
    · simpa using std_FB x1 x2
    · simpa using std_FC x1 x2
    · simp [ClT]; tauto
    · simp [ClT]; tauto
    · simp [ClT, AXc, decF_encF, std_AX]
    · simpa using std_Ar1 x1
    · simpa using std_Ar2 x1
  · have : ∀ i < 18, k ≠ i := fun i hi => by omega
    simp [this, ClT, triv]

end StdV
section PrimCl
variable {α : Type} [Primcodable α]

lemma pr_tg : Primrec tg := Primrec.fst.comp Primrec.unpair
lemma pr_bd : Primrec bd := Primrec.snd.comp Primrec.unpair
lemma pr_b1 : Primrec b1 := Primrec.fst.comp (Primrec.unpair.comp pr_bd)
lemma pr_b2 : Primrec b2 := Primrec.snd.comp (Primrec.unpair.comp pr_bd)
lemma pr_b21 : Primrec b21 := Primrec.fst.comp (Primrec.unpair.comp pr_b2)
lemma pr_b22 : Primrec b22 := Primrec.snd.comp (Primrec.unpair.comp pr_b2)
lemma pr_q1 : Primrec q1 := Primrec.fst.comp (Primrec.unpair.comp pr_bd)
lemma pr_q2 : Primrec q2 :=
  Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp pr_bd)))
lemma pr_q3 : Primrec q3 := Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp
  (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp pr_bd)))))
lemma pr_q4 : Primrec q4 := Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp
  (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp pr_bd)))))

lemma pr_mk2 (c : ℕ) {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => mk2 c (f a) (g a)) :=
  Primrec₂.natPair.comp (Primrec.const c) (Primrec₂.natPair.comp hf hg)
lemma pr_pair {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => Nat.pair (f a) (g a)) := Primrec₂.natPair.comp hf hg

lemma pr_pos {f : α → ℕ} (hf : Primrec f) : Primrec (fun a => pos (f a)) :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hf) (Primrec.const 1)
lemma pr_neg {f : α → ℕ} (hf : Primrec f) : Primrec (fun a => neg (f a)) :=
  Primrec.nat_mul.comp (Primrec.const 2) hf

lemma pr_l1 {f : α → ℕ} (hf : Primrec f) : Primrec (fun a => [f a]) :=
  Primrec.list_cons.comp hf (Primrec.const [])
lemma pr_l2 {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec (fun a => [f a, g a]) :=
  Primrec.list_cons.comp hf (pr_l1 hg)
lemma pr_l3 {f g h : α → ℕ} (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec (fun a => [f a, g a, h a]) := Primrec.list_cons.comp hf (pr_l2 hg hh)
lemma pr_l4 {f g h k : α → ℕ} (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) (hk : Primrec k) :
    Primrec (fun a => [f a, g a, h a, k a]) := Primrec.list_cons.comp hf (pr_l3 hg hh hk)

lemma pr_eqc {f : α → ℕ} (hf : Primrec f) (c : ℕ) : PrimrecPred (fun a => f a = c) :=
  Primrec.eq.comp hf (Primrec.const c)

lemma pr_iEq {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec (fun a => iEq (f a) (g a)) :=
  pr_mk2 0 hf hg
lemma pr_iLt {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec (fun a => iLt (f a) (g a)) :=
  pr_mk2 1 hf hg
lemma pr_iMem {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec (fun a => iMem (f a) (g a)) :=
  pr_mk2 2 hf hg
lemma pr_iSat {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec (fun a => iSat (f a) (g a)) :=
  pr_mk2 3 hf hg
lemma pr_iAr {f : α → ℕ} (hf : Primrec f) : Primrec (fun a => iAr (f a)) :=
  pr_pair (Primrec.const 4) hf
lemma pr_cAdd {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec (fun a => cAdd (f a) (g a)) :=
  pr_mk2 3 hf hg
lemma pr_cMul {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec (fun a => cMul (f a) (g a)) :=
  pr_mk2 4 hf hg
lemma pr_cTm {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec (fun a => cTm (f a) (g a)) :=
  pr_mk2 5 hf hg
lemma pr_cWit {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec (fun a => cWit (f a) (g a)) :=
  pr_mk2 6 hf hg
lemma pr_sVar {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec (fun a => sVar (f a) (g a)) :=
  pr_mk2 1 hf hg
lemma pr_sWit {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec (fun a => sWit (f a) (g a)) :=
  pr_mk2 3 hf hg
lemma pr_sComp {f g h : α → ℕ} (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec (fun a => sComp (f a) (g a) (h a)) := pr_mk2 2 hf (pr_pair hg hh)
lemma pr_eN {f g h : α → ℕ} (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec (fun a => eN (f a) (g a) (h a)) := pr_mk2 1 hf (pr_pair hg hh)
lemma pr_eS {f g h : α → ℕ} (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec (fun a => eS (f a) (g a) (h a)) := pr_mk2 2 hf (pr_pair hg hh)

lemma pr_triv : Primrec (fun _ : α => triv) := Primrec.const _

lemma pr_TmCl {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => TmCl (f a) (g a)) := by
  unfold TmCl
  have tf := pr_tg.comp hf; have tg' := pr_tg.comp hg
  have ctm := pr_cTm hf hg
  refine Primrec.ite (pr_eqc tf 1) ?_ ?_
  · refine Primrec.ite (pr_eqc tg' 1) ?_ ?_
    · refine Primrec.ite (Primrec.eq.comp (pr_b1.comp hg) (pr_bd.comp hf)) ?_ ?_
      · exact pr_l1 (pr_pos (pr_iEq ctm (pr_b21.comp hg)))
      · exact pr_l1 (pr_pos (pr_iEq ctm (pr_cTm hf (pr_b22.comp hg))))
    · refine Primrec.ite (pr_eqc tg' 2) ?_ ?_
      · exact pr_l1 (pr_pos (pr_iEq ctm (pr_cTm hf (pr_b22.comp hg))))
      · exact pr_l1 (pr_pos (pr_iEq ctm (Primrec.const cZ)))
  refine Primrec.ite (pr_eqc tf 3) (pr_l1 (pr_pos (pr_iEq ctm (Primrec.const cO)))) ?_
  refine Primrec.ite (pr_eqc tf 4)
    (pr_l1 (pr_pos (pr_iEq ctm (pr_cAdd (pr_cTm (pr_b1.comp hf) hg) (pr_cTm (pr_b2.comp hf) hg))))) ?_
  refine Primrec.ite (pr_eqc tf 5)
    (pr_l1 (pr_pos (pr_iEq ctm (pr_cMul (pr_cTm (pr_b1.comp hf) hg) (pr_cTm (pr_b2.comp hf) hg))))) ?_
  exact pr_l1 (pr_pos (pr_iEq ctm (Primrec.const cZ)))

lemma pr_SvCl1 {f g h : α → ℕ} (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec (fun a => SvCl1 (f a) (g a) (h a)) := by
  unfold SvCl1
  have tg' := pr_tg.comp hg
  refine Primrec.ite (pr_eqc tg' 2) ?_ ?_
  · refine Primrec.ite (Primrec.eq.comp (pr_b1.comp hg) hf) ?_ ?_
    · exact pr_l2 (pr_neg (pr_iMem hh (pr_sVar hf hg))) (pr_pos (pr_iMem hh (pr_b21.comp hg)))
    · exact pr_l2 (pr_neg (pr_iMem hh (pr_sVar hf hg))) (pr_pos (pr_iMem hh (pr_sVar hf (pr_b22.comp hg))))
  refine Primrec.ite (pr_eqc tg' 1) ?_ pr_triv
  exact pr_l2 (pr_neg (pr_iMem hh (pr_sVar hf hg))) (pr_pos (pr_iMem hh (pr_sVar hf (pr_b22.comp hg))))

lemma pr_SvCl2 {f g h : α → ℕ} (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec (fun a => SvCl2 (f a) (g a) (h a)) := by
  unfold SvCl2
  have tg' := pr_tg.comp hg
  refine Primrec.ite (pr_eqc tg' 2) ?_ ?_
  · refine Primrec.ite (Primrec.eq.comp (pr_b1.comp hg) hf) ?_ ?_
    · exact pr_l2 (pr_pos (pr_iMem hh (pr_sVar hf hg))) (pr_neg (pr_iMem hh (pr_b21.comp hg)))
    · exact pr_l2 (pr_pos (pr_iMem hh (pr_sVar hf hg))) (pr_neg (pr_iMem hh (pr_sVar hf (pr_b22.comp hg))))
  refine Primrec.ite (pr_eqc tg' 1) ?_ pr_triv
  exact pr_l2 (pr_pos (pr_iMem hh (pr_sVar hf hg))) (pr_neg (pr_iMem hh (pr_sVar hf (pr_b22.comp hg))))

lemma pr_FA {f g h : α → ℕ} (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec (fun a => FA (f a) (g a) (h a)) := by
  unfold FA
  have tf := pr_tg.comp hf
  have s := pr_neg (pr_iSat hf hg)
  have c1 := pr_cTm (pr_b1.comp hf) hg; have c2 := pr_cTm (pr_b2.comp hf) hg
  refine Primrec.ite (pr_eqc tf 1) (pr_l2 s (pr_pos (pr_iEq c1 c2))) ?_
  refine Primrec.ite (pr_eqc tf 2) (pr_l2 s (pr_pos (pr_iLt c1 c2))) ?_
  refine Primrec.ite (pr_eqc tf 3) (pr_l2 s (pr_pos (pr_iMem c1 (pr_sVar (pr_b2.comp hf) hg)))) ?_
  refine Primrec.ite (pr_eqc tf 4) (pr_l3 s (pr_neg (pr_iSat (pr_b1.comp hf) hg))
    (pr_pos (pr_iSat (pr_b2.comp hf) hg))) ?_
  refine Primrec.ite (pr_eqc tf 5) (pr_l2 s (pr_pos (pr_iSat (pr_b2.comp hf)
    (pr_eN (pr_b1.comp hf) hh hg)))) ?_
  refine Primrec.ite (pr_eqc tf 6) (pr_l2 s (pr_pos (pr_iSat (pr_b2.comp hf)
    (pr_eS (pr_b1.comp hf) hh hg)))) ?_
  exact pr_l1 s

lemma pr_FB {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => FB (f a) (g a)) := by
  unfold FB
  have tf := pr_tg.comp hf
  have s := pr_pos (pr_iSat hf hg)
  have c1 := pr_cTm (pr_b1.comp hf) hg; have c2 := pr_cTm (pr_b2.comp hf) hg
  refine Primrec.ite (pr_eqc tf 1) (pr_l2 s (pr_neg (pr_iEq c1 c2))) ?_
  refine Primrec.ite (pr_eqc tf 2) (pr_l2 s (pr_neg (pr_iLt c1 c2))) ?_
  refine Primrec.ite (pr_eqc tf 3) (pr_l2 s (pr_neg (pr_iMem c1 (pr_sVar (pr_b2.comp hf) hg)))) ?_
  refine Primrec.ite (pr_eqc tf 4) (pr_l2 s (pr_pos (pr_iSat (pr_b1.comp hf) hg))) ?_
  refine Primrec.ite (pr_eqc tf 5) (pr_l2 s (pr_neg (pr_iSat (pr_b2.comp hf)
    (pr_eN (pr_b1.comp hf) (pr_cWit hf hg) hg)))) ?_
  refine Primrec.ite (pr_eqc tf 6) (pr_l2 s (pr_neg (pr_iSat (pr_b2.comp hf)
    (pr_eS (pr_b1.comp hf) (pr_sWit hf hg) hg)))) ?_
  exact pr_triv

lemma pr_FC {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => FC (f a) (g a)) := by
  unfold FC
  exact Primrec.ite (pr_eqc (pr_tg.comp hf) 4)
    (pr_l2 (pr_pos (pr_iSat hf hg)) (pr_neg (pr_iSat (pr_b2.comp hf) hg))) pr_triv

lemma pr_Ar1 {f : α → ℕ} (hf : Primrec f) : Primrec (fun a => Ar1 (f a)) := by
  unfold Ar1
  have tf := pr_tg.comp hf
  refine Primrec.ite ((pr_eqc tf 3).or (pr_eqc tf 6)) (pr_l1 (pr_neg (pr_iAr hf))) ?_
  exact Primrec.ite (pr_eqc tf 4) (pr_l2 (pr_neg (pr_iAr hf)) (pr_pos (pr_iAr (pr_b1.comp hf)))) pr_triv

lemma pr_Ar2 {f : α → ℕ} (hf : Primrec f) : Primrec (fun a => Ar2 (f a)) := by
  unfold Ar2
  have tf := pr_tg.comp hf
  exact Primrec.ite ((pr_eqc tf 4).or (pr_eqc tf 5))
    (pr_l2 (pr_neg (pr_iAr hf)) (pr_pos (pr_iAr (pr_b2.comp hf)))) pr_triv

lemma pr_cl : Primrec cl := by
  unfold cl
  have k := pr_tg
  have x1 := pr_q1; have x2 := pr_q2; have x3 := pr_q3; have x4 := pr_q4
  refine Primrec.ite (pr_eqc k 0) (pr_l1 (pr_pos (pr_iEq x1 x1))) ?_
  refine Primrec.ite (pr_eqc k 1) (pr_l2 (pr_neg (pr_iEq x1 x2)) (pr_pos (pr_iEq x2 x1))) ?_
  refine Primrec.ite (pr_eqc k 2) (pr_l3 (pr_neg (pr_iEq x1 x2)) (pr_neg (pr_iEq x2 x3))
    (pr_pos (pr_iEq x1 x3))) ?_
  refine Primrec.ite (pr_eqc k 3) (pr_l3 (pr_neg (pr_iEq x1 x2)) (pr_neg (pr_iEq x3 x4))
    (pr_pos (pr_iEq (pr_cAdd x1 x3) (pr_cAdd x2 x4)))) ?_
  refine Primrec.ite (pr_eqc k 4) (pr_l3 (pr_neg (pr_iEq x1 x2)) (pr_neg (pr_iEq x3 x4))
    (pr_pos (pr_iEq (pr_cMul x1 x3) (pr_cMul x2 x4)))) ?_
  refine Primrec.ite (pr_eqc k 5) (pr_l4 (pr_neg (pr_iEq x1 x2)) (pr_neg (pr_iEq x3 x4))
    (pr_neg (pr_iLt x1 x3)) (pr_pos (pr_iLt x2 x4))) ?_
  refine Primrec.ite (pr_eqc k 6) (pr_l3 (pr_neg (pr_iEq x1 x2)) (pr_neg (pr_iMem x1 x3))
    (pr_pos (pr_iMem x2 x3))) ?_
  refine Primrec.ite (pr_eqc k 7) (pr_TmCl x1 x2) ?_
  refine Primrec.ite (pr_eqc k 8) (pr_SvCl1 x1 x2 x3) ?_
  refine Primrec.ite (pr_eqc k 9) (pr_SvCl2 x1 x2 x3) ?_
  refine Primrec.ite (pr_eqc k 10) (pr_FA x1 x2 x3) ?_
  refine Primrec.ite (pr_eqc k 11) (pr_FB x1 x2) ?_
  refine Primrec.ite (pr_eqc k 12) (pr_FC x1 x2) ?_
  refine Primrec.ite (pr_eqc k 13) (pr_l2 (pr_neg (pr_iMem x4 (pr_sComp x1 x2 x3)))
    (pr_pos (pr_iSat x1 (pr_eN x2 x4 x3)))) ?_
  refine Primrec.ite (pr_eqc k 14) (pr_l2 (pr_pos (pr_iMem x4 (pr_sComp x1 x2 x3)))
    (pr_neg (pr_iSat x1 (pr_eN x2 x4 x3)))) ?_
  refine Primrec.ite (pr_eqc k 15) (Primrec.const _) ?_
  refine Primrec.ite (pr_eqc k 16) (pr_Ar1 x1) ?_
  exact Primrec.ite (pr_eqc k 17) (pr_Ar2 x1) pr_triv

end PrimCl
section Cert

def BL (n : ℕ) : List (List Bool) :=
  Nat.rec [[]] (fun _ L => L.flatMap (fun l => [false :: l, true :: l])) n

lemma mem_BL : ∀ n (l : List Bool), l.length = n → l ∈ BL n := by
  intro n
  induction n with
  | zero => intro l hl; simp [BL, List.length_eq_zero_iff.1 hl]
  | succ n ih =>
    intro l hl
    obtain ⟨b, l', rfl⟩ : ∃ b l', l = b :: l' := by
      cases l with
      | nil => simp at hl
      | cons b l' => exact ⟨b, l', rfl⟩
    have := ih l' (by simpa using hl)
    simp only [BL, List.mem_flatMap] at this ⊢
    refine ⟨l', this, ?_⟩
    cases b <;> simp

def litOK (l : List Bool) (n x : ℕ) : Prop := n ≤ x / 2 ∨ l.getD (x / 2) false = decide (x % 2 = 1)

def goodL (p n : ℕ) (l : List Bool) : Prop :=
  (∀ j < n, ∃ x ∈ cl j, litOK l n x) ∧ litOK l n (neg (iSat (wfc p) 0))

def cert (h : ℕ) : Prop := ∀ l ∈ BL h.unpair.2, ¬ goodL h.unpair.1 h.unpair.2 l

lemma cert_sound (p n : ℕ) (hc : cert (Nat.pair p n)) :
    standardModel.Sat (wfSentence (decF p)) (SI 0).ρ (toS (SI 0).σ) := by
  by_contra H
  let l := (List.range n).map vstd
  have hl : l ∈ BL n := mem_BL n l (by simp [l])
  have hget : ∀ i, i < n → l.getD i false = vstd i := by
    intro i hi; simp [l, List.getD_eq_getElem?_getD, hi]
  apply hc l (by simpa using hl)
  simp only [Nat.unpair_pair]
  have lit : ∀ x, LitT vstd x → litOK l n x := by
    intro x hx
    by_cases h : n ≤ x / 2
    · exact Or.inl h
    · exact Or.inr (by rw [hget _ (by omega)]; exact hx)
  refine ⟨fun j _ => ?_, lit _ ?_⟩
  · obtain ⟨x, hx, ht⟩ := std_all j
    exact ⟨x, hx, lit x ht⟩
  · rw [LitT_neg, vstd_false, vstd_sat, decF_wfc]; exact H

def goodV (p n : ℕ) (v : ℕ → Bool) : Prop :=
  (∀ j < n, ∃ x ∈ cl j, n ≤ x / 2 ∨ v (x / 2) = decide (x % 2 = 1)) ∧
    (n ≤ neg (iSat (wfc p) 0) / 2 ∨ v (neg (iSat (wfc p) 0) / 2) = decide (neg (iSat (wfc p) 0) % 2 = 1))

lemma isClosed_lit (A : Prop) (i : ℕ) (b : Bool) : IsClosed {v : ℕ → Bool | A ∨ v i = b} := by
  by_cases hA : A
  · simp [hA]
  · simp only [hA, false_or]; exact isClosed_eq (continuous_apply i) continuous_const

lemma isClosed_exL (L : List ℕ) (Q : ℕ → (ℕ → Bool) → Prop) (hQ : ∀ x, IsClosed {v | Q x v}) :
    IsClosed {v | ∃ x ∈ L, Q x v} := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have : {v | ∃ x ∈ a :: L, Q x v} = {v | Q a v} ∪ {v | ∃ x ∈ L, Q x v} := by
      ext v; simp
    rw [this]; exact (hQ a).union ih

lemma isClosed_goodV (p n : ℕ) : IsClosed {v | goodV p n v} := by
  unfold goodV
  rw [Set.setOf_and]
  refine IsClosed.inter ?_ (isClosed_lit _ _ _)
  have : {v : ℕ → Bool | ∀ j < n, ∃ x ∈ cl j, n ≤ x / 2 ∨ v (x / 2) = decide (x % 2 = 1)} =
      ⋂ j, ⋂ (_ : j < n), {v | ∃ x ∈ cl j, n ≤ x / 2 ∨ v (x / 2) = decide (x % 2 = 1)} := by
    ext v; simp
  rw [this]
  exact isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_exL _ _ (fun x => isClosed_lit _ _ _)

lemma compactness (p : ℕ) (H : ∀ n, ¬ cert (Nat.pair p n)) :
    ∃ v, AllCl v ∧ v (iSat (wfc p) 0) = false := by
  have hne : ∀ n, ({v | goodV p n v} : Set (ℕ → Bool)).Nonempty := by
    intro n
    have := H n
    simp only [cert, Nat.unpair_pair, not_forall, not_not] at this
    obtain ⟨l, -, hl⟩ := this
    exact ⟨fun i => l.getD i false, hl⟩
  have hmono : ∀ n, ({v | goodV p (n + 1) v} : Set (ℕ → Bool)) ⊆ {v | goodV p n v} := by
    intro n v ⟨h1, h2⟩
    refine ⟨fun j hj => ?_, ?_⟩
    · obtain ⟨x, hx, h⟩ := h1 j (by omega)
      exact ⟨x, hx, by rcases h with h | h; exact Or.inl (by omega); exact Or.inr h⟩
    · rcases h2 with h | h; exact Or.inl (by omega); exact Or.inr h
  obtain ⟨v, hv⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => {v | goodV p n v}) hmono hne (isClosed_goodV p 0).isCompact (isClosed_goodV p)
  simp only [Set.mem_iInter, Set.mem_setOf_eq] at hv
  refine ⟨v, fun j => ?_, ?_⟩
  · obtain ⟨x, hx, h⟩ := (hv (j + 1 + (cl j).sum)).1 j (by omega)
    have : x ≤ (cl j).sum := List.le_sum_of_mem hx
    rcases h with h | h
    · omega
    · exact ⟨x, hx, h⟩
  · rcases (hv (neg (iSat (wfc p) 0) / 2 + 1)).2 with h | h
    · omega
    · have e1 : neg (iSat (wfc p) 0) / 2 = iSat (wfc p) 0 := by simp [neg]
      have e2 : neg (iSat (wfc p) 0) % 2 = 0 := by simp [neg]
      rw [e1, e2] at h; simpa using h

theorem prov_cert (p : ℕ) (h : Z2Proves (wfSentence (decF p))) : ∃ n, cert (Nat.pair p n) := by
  by_contra H
  push Not at H
  obtain ⟨v, hv, hw⟩ := compactness p H
  exact HV_refutes hv p hw h

end Cert
section Omega
variable {v : ℕ → Bool} (hv : AllCl v) (I : ℕ → ℕ)
  (hZ : I cZ = 0) (hO : I cO = 1) (hA : ∀ a b, I (cAdd a b) = I a + I b)
  (hM : ∀ a b, I (cMul a b) = I a * I b) (hE : ∀ a b, v (iEq a b) = true ↔ I a = I b)
  (hL : ∀ a b, v (iLt a b) = true ↔ I a < I b)
include hv hZ hO hA hM hE

def ρI (e : ℕ) : ℕ → ℕ := fun i => I (cTm (Nat.pair 1 i) e)

lemma termI (t : ℕ) : ∀ e, I (cTm t e) = standardModel.evalT (ρI I e) (decT t) := by
  induction t using Nat.strong_induction_on with
  | _ t IH =>
  intro e
  have hc := hv (J 7 t e 0 0)
  simp only [cl, tg_J, q1_J, q2_J] at hc
  simp only [show ¬ (7 = 0) by decide, show ¬ (7 = 1) by decide, show ¬ (7 = 2) by decide,
    show ¬ (7 = 3) by decide, show ¬ (7 = 4) by decide, show ¬ (7 = 5) by decide,
    show ¬ (7 = 6) by decide, if_false, if_true] at hc
  unfold TmCl at hc
  by_cases h0 : tg t = 0
  · rw [decT_0 t h0]; simp [h0, ClT, hE] at hc; simp [hc, hZ]
  rw [decT_t t h0]
  by_cases h1 : tg t = 1
  · rw [if_pos h1]
    have : t = Nat.pair 1 (bd t) := by rw [← h1]; exact (Nat.pair_unpair t).symm
    simp only [evalT_var, ρI]; rw [← this]
  rw [if_neg h1]
  by_cases h3 : tg t = 3
  · rw [if_pos h3]; simp [h1, h3, ClT, hE] at hc; simp [hc, hO]
  rw [if_neg h3]
  by_cases h4 : tg t = 4
  · rw [if_pos h4]; simp [h1, h3, h4, ClT, hE, hA] at hc
    simp [hc, ← IH _ (b1_lt h0), ← IH _ (b2_lt h0)]
  rw [if_neg h4]
  by_cases h5 : tg t = 5
  · rw [if_pos h5]; simp [h1, h3, h4, h5, ClT, hE, hM] at hc
    simp [hc, ← IH _ (b1_lt h0), ← IH _ (b2_lt h0)]
  rw [if_neg h5]
  simp [h1, h3, h4, h5, ClT, hE] at hc; simp [hc, hZ]

lemma ρI_eN (i a e : ℕ) : ρI I (eN i a e) = Function.update (ρI I e) i (I a) := by
  funext j
  have hc := hv (J 7 (Nat.pair 1 j) (eN i a e) 0 0)
  simp [cl, TmCl, eN, ClT] at hc
  simp only [ρI, Function.update_apply, eN]
  by_cases h : j = i
  · subst h; simp at hc; simp; exact (hE _ _).1 hc
  · rw [if_neg (Ne.symm h)] at hc; simp at hc; rw [if_neg h]; exact (hE _ _).1 hc

lemma ρI_zero : ρI I 0 = fun _ => 0 := by
  funext j
  have hc := hv (J 7 (Nat.pair 1 j) 0 0 0)
  have t0 : tg 0 = 0 := by simp [tg]
  simp [cl, TmCl, ClT, t0] at hc
  simp only [ρI]; rw [(hE _ _).1 hc, hZ]

def numC : ℕ → ℕ
  | 0 => cZ
  | n + 1 => cAdd (numC n) cO

omit hv hM hE in
lemma I_numC (n : ℕ) : I (numC n) = n := by
  induction n with
  | zero => simp [numC, hZ]
  | succ n ih => simp [numC, hA, ih, hO]

include hL in
lemma PT (σ : ℕ → standardModel.sets) (q : ℕ) : ∀ e, v (iAr q) = true →
    (standardModel.Sat (decF q) (ρI I e) σ ↔ v (iSat q e) = true) := by
  induction q using Nat.strong_induction_on with
  | _ p IH =>
  intro e har
  have hA' := fun a => hv (J 10 p e a 0)
  have hB := hv (J 11 p e 0 0)
  have hC := hv (J 12 p e 0 0)
  have r1 := hv (J 16 p 0 0 0)
  have r2 := hv (J 17 p 0 0 0)
  simp only [cl, tg_J, q1_J, q2_J, q3_J] at hA' hB hC r1 r2
  simp only [show ¬ (10 = 0) by decide, show ¬ (10 = 1) by decide, show ¬ (10 = 2) by decide,
    show ¬ (10 = 3) by decide, show ¬ (10 = 4) by decide, show ¬ (10 = 5) by decide,
    show ¬ (10 = 6) by decide, show ¬ (10 = 7) by decide, show ¬ (10 = 8) by decide,
    show ¬ (10 = 9) by decide, if_false, if_true] at hA'
  simp only [show ¬ (11 = 0) by decide, show ¬ (11 = 1) by decide, show ¬ (11 = 2) by decide,
    show ¬ (11 = 3) by decide, show ¬ (11 = 4) by decide, show ¬ (11 = 5) by decide,
    show ¬ (11 = 6) by decide, show ¬ (11 = 7) by decide, show ¬ (11 = 8) by decide,
    show ¬ (11 = 9) by decide, show ¬ (11 = 10) by decide, if_false, if_true] at hB
  simp only [show ¬ (12 = 0) by decide, show ¬ (12 = 1) by decide, show ¬ (12 = 2) by decide,
    show ¬ (12 = 3) by decide, show ¬ (12 = 4) by decide, show ¬ (12 = 5) by decide,
    show ¬ (12 = 6) by decide, show ¬ (12 = 7) by decide, show ¬ (12 = 8) by decide,
    show ¬ (12 = 9) by decide, show ¬ (12 = 10) by decide, show ¬ (12 = 11) by decide,
    if_false, if_true] at hC
  simp only [show ¬ (16 = 0) by decide, show ¬ (16 = 1) by decide,
    show ¬ (16 = 2) by decide, show ¬ (16 = 3) by decide, show ¬ (16 = 4) by decide,
    show ¬ (16 = 5) by decide, show ¬ (16 = 6) by decide, show ¬ (16 = 7) by decide,
    show ¬ (16 = 8) by decide, show ¬ (16 = 9) by decide, show ¬ (16 = 10) by decide,
    show ¬ (16 = 11) by decide, show ¬ (16 = 12) by decide, show ¬ (16 = 13) by decide,
    show ¬ (16 = 14) by decide, show ¬ (16 = 15) by decide, if_false, if_true] at r1
  simp only [show ¬ (17 = 0) by decide, show ¬ (17 = 1) by decide,
    show ¬ (17 = 2) by decide, show ¬ (17 = 3) by decide, show ¬ (17 = 4) by decide,
    show ¬ (17 = 5) by decide, show ¬ (17 = 6) by decide, show ¬ (17 = 7) by decide,
    show ¬ (17 = 8) by decide, show ¬ (17 = 9) by decide, show ¬ (17 = 10) by decide,
    show ¬ (17 = 11) by decide, show ¬ (17 = 12) by decide, show ¬ (17 = 13) by decide,
    show ¬ (17 = 14) by decide, show ¬ (17 = 15) by decide, show ¬ (17 = 16) by decide,
    if_false, if_true] at r2
  unfold FA at hA'; unfold FB at hB; unfold FC at hC; unfold Ar1 at r1; unfold Ar2 at r2
  by_cases h0 : tg p = 0
  · rw [decF_0 p h0]
    have := hA' 0; simp [h0, ClT] at this
    simp [this]
  rw [decF_t p h0]
  by_cases h1 : tg p = 1
  · rw [if_pos h1]
    have := hA' 0; simp [h1, ClT] at this hB
    simp only [sat_eq, ← termI hv I hZ hO hA hM hE]
    rw [← hE]
    constructor
    · intro h; simp_all
    · intro h; simp_all
  rw [if_neg h1]
  by_cases h2 : tg p = 2
  · rw [if_pos h2]
    have := hA' 0; simp [h1, h2, ClT] at this hB
    simp only [sat_lt, ← termI hv I hZ hO hA hM hE, std_lt]
    rw [← hL]
    constructor
    · intro h; simp_all
    · intro h; simp_all
  rw [if_neg h2]
  by_cases h3 : tg p = 3
  · simp [h3, ClT] at r1; simp [har] at r1
  rw [if_neg h3]
  by_cases h4 : tg p = 4
  · rw [if_pos h4]
    have := hA' 0; simp [h1, h2, h3, h4, ClT] at this hB hC r1 r2
    simp [har] at r1 r2
    simp only [sat_imp, IH _ (b1_lt h0) e r1, IH _ (b2_lt h0) e r2]
    constructor
    · intro h
      rcases hB with hB | hB
      · exact hB
      · rcases hC with hC | hC
        · exact hC
        · exact absurd (h hB) (by simp [hC])
    · intro h hb1
      rcases this with t | t | t
      · simp [t] at h
      · simp [t] at hb1
      · exact t
  rw [if_neg h4]
  by_cases h5 : tg p = 5
  · rw [if_pos h5]
    simp [h1, h2, h3, h4, h5, ClT] at hA' hB r2
    simp [har] at r2
    simp only [sat_allN]
    constructor
    · intro h
      rcases hB with hB | hB
      · exact hB
      · have := h (I (cWit p e))
        rw [← ρI_eN hv I hZ hO hA hM hE, IH _ (b2_lt h0) _ r2] at this
        simp [hB] at this
    · intro h m
      rw [← I_numC I hZ hO hA m, ← ρI_eN hv I hZ hO hA hM hE, IH _ (b2_lt h0) _ r2]
      rcases hA' (numC m) with t | t
      · simp [t] at h
      · exact t
  rw [if_neg h5]
  by_cases h6 : tg p = 6
  · simp [h6, ClT] at r1; simp [har] at r1
  rw [if_neg h6]
  have := hA' 0; simp [h1, h2, h3, h4, h5, h6, ClT] at this
  simp [this]

end Omega
section Tree

def Ent (s : List ℕ) (c : ℕ) : ℕ := s.getD (c + 1) 0
def Vb (s : List ℕ) (c : ℕ) : Bool := decide ((Ent s c).unpair.1 ≠ 0)
def Iv (s : List ℕ) (c : ℕ) : ℕ := (Ent s c).unpair.2.unpair.1
def Av (s : List ℕ) (c : ℕ) : ℕ := (Ent s c).unpair.2.unpair.2
def mm (s : List ℕ) : ℕ := s.length - 1
def hd (s : List ℕ) : ℕ := s.getD 0 0
def Pp (s : List ℕ) : ℕ := (hd s).unpair.1
def dq (s : List ℕ) (k : ℕ) : ℕ := iSat (Pp s) (eN 0 (Av s (k + 1)) (eN 1 (Av s k) 0))

def CKs (s : List ℕ) (k : ℕ) : Prop := ∃ x ∈ cl k, mm s ≤ x / 2 ∨ Vb s (x / 2) = decide (x % 2 = 1)

def ICs (s : List ℕ) (k : ℕ) : Prop :=
  (cZ < mm s → Iv s cZ = 0) ∧ (cO < mm s → Iv s cO = 1) ∧
  (cAdd k.unpair.1 k.unpair.2 < mm s → k.unpair.1 < mm s → k.unpair.2 < mm s →
    Iv s (cAdd k.unpair.1 k.unpair.2) = Iv s k.unpair.1 + Iv s k.unpair.2) ∧
  (cMul k.unpair.1 k.unpair.2 < mm s → k.unpair.1 < mm s → k.unpair.2 < mm s →
    Iv s (cMul k.unpair.1 k.unpair.2) = Iv s k.unpair.1 * Iv s k.unpair.2) ∧
  (iEq k.unpair.1 k.unpair.2 < mm s → k.unpair.1 < mm s → k.unpair.2 < mm s →
    (Vb s (iEq k.unpair.1 k.unpair.2) = true ↔ Iv s k.unpair.1 = Iv s k.unpair.2)) ∧
  (iLt k.unpair.1 k.unpair.2 < mm s → k.unpair.1 < mm s → k.unpair.2 < mm s →
    (Vb s (iLt k.unpair.1 k.unpair.2) = true ↔ Iv s k.unpair.1 < Iv s k.unpair.2))

def DCs (s : List ℕ) (k : ℕ) : Prop := k + 1 < mm s → dq s k < mm s → Vb s (dq s k) = true

def ArOK (s : List ℕ) : Prop := iAr (Pp s) < mm s → Vb s (iAr (Pp s)) = true

def valid (s : List ℕ) : Prop :=
  s = [] ∨ (cert (hd s) ∧ ArOK s ∧ ∀ k < mm s, CKs s k ∧ ICs s k ∧ DCs s k)

section Path
variable (g : ℕ → ℕ)

def pre (n : ℕ) : List ℕ := (List.range n).map g

lemma pre_getD (n i : ℕ) (h : i < n) : (pre g n).getD i 0 = g i := by
  simp [pre, List.getD_eq_getElem?_getD, h]
lemma mm_pre (n : ℕ) : mm (pre g (n + 2)) = n + 1 := by simp [mm, pre]
lemma hd_pre (n : ℕ) : hd (pre g (n + 2)) = g 0 := by unfold hd; exact pre_getD g _ 0 (by omega)
lemma Ent_pre (n c : ℕ) (h : c < n + 1) : Ent (pre g (n + 2)) c = g (c + 1) := by
  unfold Ent; exact pre_getD g _ _ (by omega)

def gv (i : ℕ) : Bool := decide ((g (i + 1)).unpair.1 ≠ 0)
def gI (i : ℕ) : ℕ := (g (i + 1)).unpair.2.unpair.1
def gA (i : ℕ) : ℕ := (g (i + 1)).unpair.2.unpair.2

lemma Vb_pre (n c : ℕ) (h : c < n + 1) : Vb (pre g (n + 2)) c = gv g c := by
  simp [Vb, gv, Ent_pre g n c h]
lemma Iv_pre (n c : ℕ) (h : c < n + 1) : Iv (pre g (n + 2)) c = gI g c := by
  simp [Iv, gI, Ent_pre g n c h]
lemma Av_pre (n c : ℕ) (h : c < n + 1) : Av (pre g (n + 2)) c = gA g c := by
  simp [Av, gA, Ent_pre g n c h]

theorem no_path (hval : ∀ n, valid (pre g (n + 2))) : False := by
  have V : ∀ n, cert (g 0) ∧ ArOK (pre g (n + 2)) ∧ ∀ k < n + 1,
      CKs (pre g (n + 2)) k ∧ ICs (pre g (n + 2)) k ∧ DCs (pre g (n + 2)) k := by
    intro n
    rcases hval n with h | ⟨h1, h2, h3⟩
    · simp [pre] at h
    · rw [hd_pre] at h1; rw [mm_pre] at h3; exact ⟨h1, h2, h3⟩
  set p := (g 0).unpair.1
  have hP : ∀ n, Pp (pre g (n + 2)) = p := fun n => by simp [Pp, hd_pre, p]
  -- the valuation
  have hv : AllCl (gv g) := by
    intro j
    obtain ⟨N, hN⟩ : ∃ N, N = j + (cl j).sum + 1 := ⟨_, rfl⟩
    obtain ⟨x, hx, h⟩ := ((V N).2.2 j (by omega)).1
    have : x ≤ (cl j).sum := List.le_sum_of_mem hx
    rw [mm_pre] at h
    rcases h with h | h
    · omega
    · rw [Vb_pre g N _ (by omega)] at h; exact ⟨x, hx, h⟩
  have IC : ∀ a b, ∃ N, Nat.pair a b < N + 1 ∧ cZ < N + 1 ∧ cO < N + 1 ∧ cAdd a b < N + 1 ∧
      cMul a b < N + 1 ∧ iEq a b < N + 1 ∧ iLt a b < N + 1 ∧ a < N + 1 ∧ b < N + 1 ∧
      ICs (pre g (N + 2)) (Nat.pair a b) := by
    intro a b
    obtain ⟨N, hN⟩ : ∃ N, N = Nat.pair a b + cZ + cO + cAdd a b + cMul a b + iEq a b + iLt a b + a + b :=
      ⟨_, rfl⟩
    exact ⟨N, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      ((V N).2.2 (Nat.pair a b) (by omega)).2.1⟩
  have hZ : gI g cZ = 0 := by
    obtain ⟨N, -, h0, -, -, -, -, -, -, -, hI⟩ := IC 0 0
    have := hI.1; rw [mm_pre] at this
    rw [← Iv_pre g N cZ h0]; exact this h0
  have hO : gI g cO = 1 := by
    obtain ⟨N, -, -, h0, -, -, -, -, -, -, hI⟩ := IC 0 0
    have := hI.2.1; rw [mm_pre] at this
    rw [← Iv_pre g N cO h0]; exact this h0
  have hA : ∀ a b, gI g (cAdd a b) = gI g a + gI g b := by
    intro a b
    obtain ⟨N, -, -, -, h1, -, -, -, ha, hb, hI⟩ := IC a b
    have := hI.2.2.1; simp only [mm_pre, Nat.unpair_pair] at this
    rw [← Iv_pre g N _ h1, ← Iv_pre g N a ha, ← Iv_pre g N b hb]
    exact this h1 ha hb
  have hM : ∀ a b, gI g (cMul a b) = gI g a * gI g b := by
    intro a b
    obtain ⟨N, -, -, -, -, h1, -, -, ha, hb, hI⟩ := IC a b
    have := hI.2.2.2.1; simp only [mm_pre, Nat.unpair_pair] at this
    rw [← Iv_pre g N _ h1, ← Iv_pre g N a ha, ← Iv_pre g N b hb]
    exact this h1 ha hb
  have hE : ∀ a b, gv g (iEq a b) = true ↔ gI g a = gI g b := by
    intro a b
    obtain ⟨N, -, -, -, -, -, h1, -, ha, hb, hI⟩ := IC a b
    have := hI.2.2.2.2.1; simp only [mm_pre, Nat.unpair_pair] at this
    rw [← Iv_pre g N a ha, ← Iv_pre g N b hb, ← Vb_pre g N _ h1]
    exact this h1 ha hb
  have hL : ∀ a b, gv g (iLt a b) = true ↔ gI g a < gI g b := by
    intro a b
    obtain ⟨N, -, -, -, -, -, -, h1, ha, hb, hI⟩ := IC a b
    have := hI.2.2.2.2.2; simp only [mm_pre, Nat.unpair_pair] at this
    rw [← Iv_pre g N a ha, ← Iv_pre g N b hb, ← Vb_pre g N _ h1]
    exact this h1 ha hb
  have har : gv g (iAr p) = true := by
    have := (V (iAr p)).2.1
    simp only [ArOK, mm_pre, hP] at this
    rw [← Vb_pre g (iAr p) _ (by omega)]; exact this (by omega)
  have hdesc : ∀ k, gv g (iSat p (eN 0 (gA g (k + 1)) (eN 1 (gA g k) 0))) = true := by
    intro k
    obtain ⟨q, hq⟩ : ∃ q, q = iSat p (eN 0 (gA g (k + 1)) (eN 1 (gA g k) 0)) := ⟨_, rfl⟩
    rw [← hq]
    have := ((V (k + 1 + q)).2.2 k (by omega)).2.2
    simp only [DCs, dq, mm_pre, hP, Av_pre g _ _ (show k + 1 < k + 1 + q + 1 by omega),
      Av_pre g _ _ (show k < k + 1 + q + 1 by omega), ← hq] at this
    rw [← Vb_pre g (k + 1 + q) _ (by omega)]; exact this (by omega) (by omega)
  -- soundness of the certificate
  have hs := cert_sound p (g 0).unpair.2 (by rw [Nat.pair_unpair]; exact (V 0).1)
  rw [SI_zero_tag 0 (by simp [tg])] at hs
  simp only [wfSentence, sat_allS, sat_imp, sat_exN, sat_and, sat_allN, sat_neg, sat_mem,
    evalT_var] at hs
  obtain ⟨m, hm, hmin⟩ := hs ⟨Set.range (fun k => gI g (gA g k)), Set.mem_univ _⟩
    ⟨gI g (gA g 0), by simp [Function.update_apply]⟩
  simp [Function.update_apply] at hm
  obtain ⟨k, rfl⟩ := hm
  apply hmin (gI g (gA g (k + 1)))
  · have h1 := (PT hv (gI g) hZ hO hA hM hE hL (Function.update (toS fun _ => ∅) 0
      ⟨Set.range (fun k => gI g (gA g k)), Set.mem_univ _⟩) p _ har).2 (hdesc k)
    rw [ρI_eN hv _ hZ hO hA hM hE, ρI_eN hv _ hZ hO hA hM hE, ρI_zero hv _ hZ hO hA hM hE] at h1
    convert h1 using 2
  · simp [Function.update_apply]

end Path

lemma valid_of_agree {s t : List ℕ} (hs : s ≠ []) (htn : t ≠ []) (ht : valid t) (hh : hd s = hd t)
    (hm : mm s ≤ mm t) (he : ∀ c < mm s, Ent s c = Ent t c) : valid s := by
  rcases ht with ht | ⟨hc, har, hk⟩
  · exact absurd ht htn
  right
  have hV : ∀ c < mm s, Vb s c = Vb t c := fun c hc => by simp [Vb, he c hc]
  have hI : ∀ c < mm s, Iv s c = Iv t c := fun c hc => by simp [Iv, he c hc]
  have hA : ∀ c < mm s, Av s c = Av t c := fun c hc => by simp [Av, he c hc]
  have hP : Pp s = Pp t := by simp [Pp, hh]
  refine ⟨hh ▸ hc, fun h => ?_, fun k hk' => ⟨?_, ?_, ?_⟩⟩
  · rw [hV _ h, hP]; exact har (by rw [← hP]; omega)
  · obtain ⟨x, hx, h⟩ := (hk k (by omega)).1
    refine ⟨x, hx, ?_⟩
    by_cases h' : mm s ≤ x / 2
    · exact Or.inl h'
    · right; rw [hV _ (by omega)]; rcases h with h | h; omega; exact h
  · obtain ⟨i1, i2, i3, i4, i5, i6⟩ := (hk k (by omega)).2.1
    refine ⟨fun h => ?_, fun h => ?_, fun h ha hb => ?_, fun h ha hb => ?_, fun h ha hb => ?_,
      fun h ha hb => ?_⟩
    · rw [hI _ h]; exact i1 (by omega)
    · rw [hI _ h]; exact i2 (by omega)
    · rw [hI _ h, hI _ ha, hI _ hb]; exact i3 (by omega) (by omega) (by omega)
    · rw [hI _ h, hI _ ha, hI _ hb]; exact i4 (by omega) (by omega) (by omega)
    · rw [hV _ h, hI _ ha, hI _ hb]; exact i5 (by omega) (by omega) (by omega)
    · rw [hV _ h, hI _ ha, hI _ hb]; exact i6 (by omega) (by omega) (by omega)
  · intro h1 h2
    have hd' : dq s k = dq t k := by simp only [dq, hP, hA _ h1, hA _ (show k < mm s by omega)]
    rw [hV _ h2, hd']
    exact (hk k (by omega)).2.2 (by omega) (by rw [← hd']; omega)

lemma valid_take (t : List ℕ) (ht : valid t) (n : ℕ) : valid (t.take n) := by
  by_cases hs : t.take n = []
  · rw [hs]; exact Or.inl rfl
  have htn : t ≠ [] := by rintro rfl; simp at hs
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hs
    · exact h
  refine valid_of_agree hs htn ht ?_ ?_ ?_
  · simp [hd, List.getD_eq_getElem?_getD, List.getElem?_take, hn]
  · simp [mm]; omega
  · intro c hc
    simp only [mm, List.length_take] at hc
    simp [Ent, List.getD_eq_getElem?_getD, List.getElem?_take, show c + 1 < n by omega]

def KB : List ℕ → List ℕ → Prop
  | _ :: _, [] => True
  | [], _ => False
  | x :: s, y :: t => x < y ∨ (x = y ∧ KB s t)

lemma KB_not_of_prefix : ∀ {s t : List ℕ}, s <+: t → ¬ KB s t
  | [], _, _ => by simp [KB]
  | x :: s, [], h => by simp at h
  | x :: s, y :: t, h => by
    rw [List.cons_prefix_cons] at h
    obtain ⟨rfl, h⟩ := h
    simp only [KB, lt_irrefl, true_and, false_or]
    exact KB_not_of_prefix h

lemma KB_ext_lt : ∀ {s u : List ℕ} {i j : ℕ}, KB u (s ++ [i]) → s ++ [j] <+: u →
    ¬ (s ++ [i] <+: u) → j < i
  | [], u, i, j, h1, h2, h3 => by
    obtain ⟨u', rfl⟩ : ∃ u', u = j :: u' := by
      cases u with
      | nil => simp at h2
      | cons y u' => simp [List.cons_prefix_cons] at h2; exact ⟨u', by rw [h2]⟩
    simp only [List.nil_append, KB] at h1
    rcases h1 with h1 | ⟨rfl, -⟩
    · exact h1
    · simp at h3
  | x :: s, u, i, j, h1, h2, h3 => by
    obtain ⟨u', rfl⟩ : ∃ u', u = x :: u' := by
      cases u with
      | nil => simp at h2
      | cons y u' => simp [List.cons_prefix_cons] at h2; exact ⟨u', by rw [h2.1]⟩
    simp only [List.cons_append, KB, lt_irrefl, true_and, false_or] at h1
    simp only [List.cons_append, List.cons_prefix_cons, true_and] at h2 h3
    exact KB_ext_lt h1 h2 h3

lemma KB_left : ∀ {s u : List ℕ} {i : ℕ}, KB u (s ++ [i]) → ¬ s <+: u → KB u s
  | [], u, i, _, h2 => absurd (List.nil_prefix) h2
  | x :: s, [], i, h1, _ => by simp [KB] at h1
  | x :: s, y :: u, i, h1, h2 => by
    simp only [List.cons_append, KB] at h1 ⊢
    rcases h1 with h1 | ⟨rfl, h1⟩
    · exact Or.inl h1
    · right; refine ⟨rfl, KB_left h1 ?_⟩
      intro h; exact h2 (List.cons_prefix_cons.2 ⟨rfl, h⟩)

lemma ext_of_prefix {s u : List ℕ} (h : s <+: u) (hne : u ≠ s) : ∃ j, s ++ [j] <+: u := by
  obtain ⟨r, rfl⟩ := h
  cases r with
  | nil => simp at hne
  | cons j r => exact ⟨j, ⟨r, by simp⟩⟩

lemma KB_tri : ∀ s t : List ℕ, s ≠ t → KB s t ∨ KB t s
  | [], [], h => absurd rfl h
  | [], y :: t, _ => Or.inr (by simp [KB])
  | x :: s, [], _ => Or.inl (by simp [KB])
  | x :: s, y :: t, h => by
    rcases lt_trichotomy x y with hxy | rfl | hxy
    · exact Or.inl (Or.inl hxy)
    · have : s ≠ t := fun e => h (by rw [e])
      rcases KB_tri s t this with h' | h'
      · exact Or.inl (Or.inr ⟨rfl, h'⟩)
      · exact Or.inr (Or.inr ⟨rfl, h'⟩)
    · exact Or.inr (Or.inl hxy)

def Ext (t s : List ℕ) : Prop := valid t ∧ ∃ i, t = s ++ [i]

lemma Ext_wf : WellFounded Ext := by
  refine ⟨fun x => ?_⟩
  by_contra hx
  obtain ⟨f, -, hf⟩ := not_acc_iff_exists_descending_chain.mp hx
  have hlen : ∀ n, (f n).length = (f 0).length + n := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => obtain ⟨-, i, hi⟩ := hf n; rw [hi]; simp [ih]; omega
  have hpre1 : ∀ n, f n <+: f (n + 1) := fun n => by
    obtain ⟨-, i, hi⟩ := hf n; rw [hi]; exact List.prefix_append _ _
  have hpre : ∀ n k, f n <+: f (n + k) := by
    intro n k; induction k with
    | zero => exact List.prefix_refl _
    | succ k ih => exact ih.trans (hpre1 _)
  obtain ⟨g, hgd⟩ : ∃ g : ℕ → ℕ, g = fun k => (f (k + 1)).getD k 0 := ⟨_, rfl⟩
  have hg : ∀ k m, k + 1 ≤ m → (f m).getD k 0 = g k := by
    intro k m hkm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
    have hp := hpre (k + 1) d
    have hk : k < (f (k + 1)).length := by rw [hlen (k + 1)]; omega
    simp only [hgd, List.getD_eq_getElem?_getD]
    obtain ⟨r, hr⟩ := hp
    rw [← hr, List.getElem?_append_left hk]
  apply no_path g
  intro n
  have hv : valid (f (n + 2)) := (hf (n + 1)).1
  have : pre g (n + 2) = (f (n + 2)).take (n + 2) := by
    apply List.ext_getElem
    · simp only [pre, List.length_map, List.length_range, List.length_take]; rw [hlen (n + 2)]; omega
    · intro i h1 h2
      have hi : i < n + 2 := by simpa [pre] using h1
      rw [List.getElem_take]
      show ((List.range (n + 2)).map g)[i]'(by simpa using hi) = _
      rw [List.getElem_map, List.getElem_range]
      have := hg i (n + 2) (by omega)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen (n + 2)]; omega)] at this
      simp only [Option.getD_some] at this
      exact this.symm
  rw [this]; exact valid_take _ hv _

def RL (u t : List ℕ) : Prop := valid u ∧ KB u t

lemma acc_valid : ∀ t, valid t → Acc RL t := by
  suffices P : ∀ s, valid s → (∀ u, valid u → KB u s → ¬ s <+: u → Acc RL u) →
      ∀ t, valid t → s <+: t → Acc RL t by
    intro t ht
    exact P [] (Or.inl rfl) (fun u _ _ h => absurd List.nil_prefix h) t ht List.nil_prefix
  intro s
  induction s using Ext_wf.induction with
  | _ s IH =>
  intro hs H
  have Q : ∀ i, ∀ t, valid t → s ++ [i] <+: t → Acc RL t := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i IHi =>
    intro t ht hst
    have hsi : valid (s ++ [i]) := by
      obtain ⟨r, rfl⟩ := hst
      have := valid_take _ ht (s ++ [i]).length
      rwa [List.take_left] at this
    refine IH (s ++ [i]) ⟨hsi, i, rfl⟩ hsi ?_ t ht hst
    intro u hu hku hnp
    by_cases hsu : s <+: u
    · have hne : u ≠ s := by
        rintro rfl
        exact KB_not_of_prefix (List.prefix_append _ _) hku
      obtain ⟨j, hj⟩ := ext_of_prefix hsu hne
      exact IHi j (KB_ext_lt hku hj hnp) u hu hj
    · exact H u hu (KB_left hku hsu) hsu
  intro t ht hst
  by_cases hts : t = s
  · subst hts
    refine Acc.intro _ (fun u ⟨hu, hku⟩ => ?_)
    by_cases htu : t <+: u
    · have hne : u ≠ t := by rintro rfl; exact KB_not_of_prefix (List.prefix_refl _) hku
      obtain ⟨j, hj⟩ := ext_of_prefix htu hne
      exact Q j u hu hj
    · exact H u hu hku htu
  · obtain ⟨j, hj⟩ := ext_of_prefix hst hts
    exact Q j t ht hj

end Tree

section PrimTree
variable {α : Type} [Primcodable α]

lemma pp_imp {p q : α → Prop} (hp : PrimrecPred p) (hq : PrimrecPred q) :
    PrimrecPred (fun a => p a → q a) :=
  (hp.not.or hq).of_eq (fun a => by tauto)
lemma pp_iff {p q : α → Prop} (hp : PrimrecPred p) (hq : PrimrecPred q) :
    PrimrecPred (fun a => p a ↔ q a) :=
  ((hp.and hq).or (hp.not.and hq.not)).of_eq (fun a => by tauto)
lemma pp_lt {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : PrimrecPred (fun a => f a < g a) :=
  Primrec.nat_lt.comp hf hg
lemma pp_le {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : PrimrecPred (fun a => f a ≤ g a) :=
  Primrec.nat_le.comp hf hg
lemma pp_eq {β : Type} [Primcodable β] {f g : α → β} (hf : Primrec f) (hg : Primrec g) :
    PrimrecPred (fun a => f a = g a) := Primrec.eq.comp hf hg

lemma pp_forall_lt {β : Type} [Primcodable β] {R : ℕ → β → Prop} (hR : PrimrecRel R) {f : α → ℕ}
    {g : α → β} (hf : Primrec f) (hg : Primrec g) : PrimrecPred (fun a => ∀ x < f a, R x (g a)) := by
  have := hR.forall_mem_list.comp (Primrec.list_range.comp hf) hg
  exact this.of_eq (fun a => by simp)

lemma pr_BL : Primrec BL := by
  unfold BL
  apply Primrec.nat_rec₁
  have hg : Primrec₂ (fun (_ : ℕ × List (List Bool)) (l : List Bool) => [false :: l, true :: l]) :=
    (Primrec.list_cons.comp (Primrec.list_cons.comp (Primrec.const false) Primrec.snd)
      (Primrec.list_cons.comp (Primrec.list_cons.comp (Primrec.const true) Primrec.snd)
        (Primrec.const []))).to₂
  exact (Primrec.list_flatMap Primrec.snd hg).to₂

lemma pr_litOK {L : α → List Bool} {n x : α → ℕ} (hL : Primrec L) (hn : Primrec n) (hx : Primrec x) :
    PrimrecPred (fun a => litOK (L a) (n a) (x a)) := by
  unfold litOK
  have hx2 := Primrec.nat_div.comp hx (Primrec.const 2)
  refine (pp_le hn hx2).or (pp_eq ((Primrec.list_getD false).comp hL hx2) ?_)
  exact (pp_eq (Primrec.nat_mod.comp hx (Primrec.const 2)) (Primrec.const 1)).decide

lemma pr_cImp {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec (fun a => cImp (f a) (g a)) :=
  pr_mk2 4 hf hg
lemma pr_cNeg {f : α → ℕ} (hf : Primrec f) : Primrec (fun a => cNeg (f a)) :=
  pr_cImp hf (Primrec.const 0)
lemma pr_cAnd {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec (fun a => cAnd (f a) (g a)) :=
  pr_cNeg (pr_cImp hf (pr_cNeg hg))
lemma pr_cAllN (i : ℕ) {f : α → ℕ} (hf : Primrec f) : Primrec (fun a => cAllN i (f a)) :=
  pr_mk2 5 (Primrec.const i) hf
lemma pr_cExN (i : ℕ) {f : α → ℕ} (hf : Primrec f) : Primrec (fun a => cExN i (f a)) :=
  pr_cNeg (pr_cAllN i (pr_cNeg hf))
lemma pr_cAllS (i : ℕ) {f : α → ℕ} (hf : Primrec f) : Primrec (fun a => cAllS i (f a)) :=
  pr_mk2 6 (Primrec.const i) hf
lemma pr_wfc {f : α → ℕ} (hf : Primrec f) : Primrec (fun a => wfc (f a)) :=
  pr_cAllS 0 (pr_cImp (Primrec.const _) (pr_cExN 1 (pr_cAnd (Primrec.const _)
    (pr_cAllN 0 (pr_cImp hf (Primrec.const _))))))

lemma pr_goodL : PrimrecPred (fun q : ℕ × ℕ × List Bool => goodL q.1 q.2.1 q.2.2) := by
  unfold goodL
  refine PrimrecPred.and ?_ (pr_litOK (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)
    (pr_neg (pr_iSat (pr_wfc Primrec.fst) (Primrec.const 0))))
  have h2 : PrimrecRel (fun (x : ℕ) (q : ℕ × ℕ × List Bool) => litOK q.2.2 q.2.1 x) :=
    pr_litOK (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) Primrec.fst
  have h1 : PrimrecRel (fun (j : ℕ) (q : ℕ × ℕ × List Bool) => ∃ x ∈ cl j, litOK q.2.2 q.2.1 x) :=
    h2.exists_mem_list.comp (pr_cl.comp Primrec.fst) Primrec.snd
  have := pp_forall_lt h1 (Primrec.fst.comp Primrec.snd) (Primrec.id (α := ℕ × ℕ × List Bool))
  exact this

lemma pr_cert : PrimrecPred cert := by
  have h1 : PrimrecRel (fun (l : List Bool) (h : ℕ) => ¬ goodL h.unpair.1 h.unpair.2 l) :=
    (pr_goodL.comp (Primrec.pair (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
      (Primrec.pair (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)) Primrec.fst))).not
  have := h1.forall_mem_list.comp (pr_BL.comp (Primrec.snd.comp Primrec.unpair)) (Primrec.id (α := ℕ))
  exact this

variable {s : α → List ℕ} {c : α → ℕ}

lemma pr_Ent (hs : Primrec s) (hc : Primrec c) : Primrec (fun a => Ent (s a) (c a)) :=
  ((Primrec.list_getD 0).comp hs (Primrec.succ.comp hc)).of_eq fun a => rfl
lemma pr_Vb (hs : Primrec s) (hc : Primrec c) : Primrec (fun a => Vb (s a) (c a)) :=
  ((pp_eq (Primrec.fst.comp (Primrec.unpair.comp (pr_Ent hs hc))) (Primrec.const 0)).not.decide).of_eq
    fun a => by simp [Vb]
lemma pr_Iv (hs : Primrec s) (hc : Primrec c) : Primrec (fun a => Iv (s a) (c a)) :=
  Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp (pr_Ent hs hc))))
lemma pr_Av (hs : Primrec s) (hc : Primrec c) : Primrec (fun a => Av (s a) (c a)) :=
  Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp (pr_Ent hs hc))))
lemma pr_mm (hs : Primrec s) : Primrec (fun a => mm (s a)) :=
  Primrec.nat_sub.comp (Primrec.list_length.comp hs) (Primrec.const 1)
lemma pr_hd (hs : Primrec s) : Primrec (fun a => hd (s a)) :=
  (Primrec.list_getD 0).comp hs (Primrec.const 0)
lemma pr_Pp (hs : Primrec s) : Primrec (fun a => Pp (s a)) :=
  Primrec.fst.comp (Primrec.unpair.comp (pr_hd hs))
lemma pr_dq (hs : Primrec s) (hc : Primrec c) : Primrec (fun a => dq (s a) (c a)) :=
  pr_iSat (pr_Pp hs) (pr_eN (Primrec.const 0) (pr_Av hs (Primrec.succ.comp hc))
    (pr_eN (Primrec.const 1) (pr_Av hs hc) (Primrec.const 0)))

lemma pr_CKs : PrimrecPred (fun q : List ℕ × ℕ => CKs q.1 q.2) := by
  have hR : PrimrecRel (fun (x : ℕ) (q : List ℕ × ℕ) =>
      mm q.1 ≤ x / 2 ∨ Vb q.1 (x / 2) = decide (x % 2 = 1)) := by
    have hx2 : Primrec (fun r : ℕ × (List ℕ × ℕ) => r.1 / 2) :=
      Primrec.nat_div.comp Primrec.fst (Primrec.const 2)
    exact (pp_le (pr_mm (Primrec.fst.comp Primrec.snd)) hx2).or
      (pp_eq (pr_Vb (Primrec.fst.comp Primrec.snd) hx2)
        (pp_eq (Primrec.nat_mod.comp Primrec.fst (Primrec.const 2)) (Primrec.const 1)).decide)
  have := hR.exists_mem_list.comp (pr_cl.comp Primrec.snd) (Primrec.id (α := List ℕ × ℕ))
  exact this

lemma pr_ICs : PrimrecPred (fun q : List ℕ × ℕ => ICs q.1 q.2) := by
  have hs : Primrec (fun q : List ℕ × ℕ => q.1) := Primrec.fst
  have k1 : Primrec (fun q : List ℕ × ℕ => q.2.unpair.1) := Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
  have k2 : Primrec (fun q : List ℕ × ℕ => q.2.unpair.2) := Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
  have m := pr_mm hs
  have i1 := pp_imp (pp_lt (Primrec.const cZ) m) (pp_eq (pr_Iv hs (Primrec.const cZ)) (Primrec.const 0))
  have i2 := pp_imp (pp_lt (Primrec.const cO) m) (pp_eq (pr_Iv hs (Primrec.const cO)) (Primrec.const 1))
  have i3 := pp_imp (pp_lt (pr_cAdd k1 k2) m) (pp_imp (pp_lt k1 m) (pp_imp (pp_lt k2 m)
    (pp_eq (pr_Iv hs (pr_cAdd k1 k2)) (Primrec.nat_add.comp (pr_Iv hs k1) (pr_Iv hs k2)))))
  have i4 := pp_imp (pp_lt (pr_cMul k1 k2) m) (pp_imp (pp_lt k1 m) (pp_imp (pp_lt k2 m)
    (pp_eq (pr_Iv hs (pr_cMul k1 k2)) (Primrec.nat_mul.comp (pr_Iv hs k1) (pr_Iv hs k2)))))
  have i5 := pp_imp (pp_lt (pr_iEq k1 k2) m) (pp_imp (pp_lt k1 m) (pp_imp (pp_lt k2 m)
    (pp_iff (pp_eq (pr_Vb hs (pr_iEq k1 k2)) (Primrec.const true)) (pp_eq (pr_Iv hs k1) (pr_Iv hs k2)))))
  have i6 := pp_imp (pp_lt (pr_iLt k1 k2) m) (pp_imp (pp_lt k1 m) (pp_imp (pp_lt k2 m)
    (pp_iff (pp_eq (pr_Vb hs (pr_iLt k1 k2)) (Primrec.const true)) (pp_lt (pr_Iv hs k1) (pr_Iv hs k2)))))
  exact (i1.and (i2.and (i3.and (i4.and (i5.and i6))))).of_eq fun q => Iff.rfl

lemma pr_DCs : PrimrecPred (fun q : List ℕ × ℕ => DCs q.1 q.2) := by
  have hs : Primrec (fun q : List ℕ × ℕ => q.1) := Primrec.fst
  have hk : Primrec (fun q : List ℕ × ℕ => q.2) := Primrec.snd
  exact (pp_imp (pp_lt (Primrec.succ.comp hk) (pr_mm hs)) (pp_imp (pp_lt (pr_dq hs hk) (pr_mm hs))
    (pp_eq (pr_Vb hs (pr_dq hs hk)) (Primrec.const true)))).of_eq fun q => Iff.rfl

lemma pr_valid : PrimrecPred valid := by
  have hQ : PrimrecRel (fun (k : ℕ) (s : List ℕ) => CKs s k ∧ ICs s k ∧ DCs s k) := by
    have hp : Primrec (fun q : ℕ × List ℕ => (q.2, q.1)) := Primrec.pair Primrec.snd Primrec.fst
    exact (pr_CKs.comp hp).and ((pr_ICs.comp hp).and (pr_DCs.comp hp))
  have hA : PrimrecPred ArOK :=
    (pp_imp (pp_lt (pr_iAr (pr_Pp Primrec.id)) (pr_mm Primrec.id))
      (pp_eq (pr_Vb Primrec.id (pr_iAr (pr_Pp Primrec.id))) (Primrec.const true))).of_eq
      fun q => Iff.rfl
  have h3 := pp_forall_lt hQ (pr_mm (Primrec.id (α := List ℕ))) (Primrec.id (α := List ℕ))
  have := (pp_eq (Primrec.id (α := List ℕ)) (Primrec.const [])).or
    ((pr_cert.comp (pr_hd (Primrec.id (α := List ℕ)))).and (hA.and h3))
  exact this

end PrimTree

section Order

lemma fa_succ {P : ℕ → Prop} {n : ℕ} : (∀ j < n + 1, P j) ↔ P 0 ∧ ∀ j < n, P (j + 1) :=
  ⟨fun h => ⟨h 0 (by omega), fun j hj => h _ (by omega)⟩, fun ⟨h0, h⟩ j hj => by
    cases j with
    | zero => exact h0
    | succ j => exact h j (by omega)⟩

lemma ex_succ {P : ℕ → Prop} {n : ℕ} : (∃ j < n + 1, P j) ↔ P 0 ∨ ∃ j < n, P (j + 1) :=
  ⟨fun ⟨j, hj, h⟩ => by
    cases j with
    | zero => exact Or.inl h
    | succ j => exact Or.inr ⟨j, by omega, h⟩,
   fun h => h.elim (fun h => ⟨0, by omega, h⟩) (fun ⟨j, hj, h⟩ => ⟨j + 1, by omega, h⟩)⟩

def KBf (s t : List ℕ) : Prop :=
  (t.length < s.length ∧ ∀ j < t.length, s.getD j 0 = t.getD j 0) ∨
    ∃ i < s.length, i < t.length ∧ (∀ j < i, s.getD j 0 = t.getD j 0) ∧ s.getD i 0 < t.getD i 0

lemma KB_iff : ∀ s t : List ℕ, KB s t ↔ KBf s t
  | [], t => by simp [KB, KBf]
  | x :: s, [] => by simp [KB, KBf]
  | x :: s, y :: t => by
    rw [show KB (x :: s) (y :: t) = (x < y ∨ (x = y ∧ KB s t)) from rfl, KB_iff s t]
    unfold KBf
    simp only [List.length_cons, fa_succ, ex_succ, List.getD_cons_zero, List.getD_cons_succ,
      Nat.add_lt_add_iff_right, Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, true_and,
      Nat.zero_lt_succ]
    constructor
    · rintro (h | ⟨rfl, (⟨h1, h2⟩ | ⟨i, hi, hi2, h3, h4⟩)⟩)
      · exact Or.inr (Or.inl h)
      · exact Or.inl ⟨h1, rfl, h2⟩
      · exact Or.inr (Or.inr ⟨i, hi, hi2, ⟨rfl, h3⟩, h4⟩)
    · rintro (⟨h1, rfl, h2⟩ | h | ⟨i, hi, hi2, ⟨rfl, h3⟩, h4⟩)
      · exact Or.inr ⟨rfl, Or.inl ⟨h1, h2⟩⟩
      · exact Or.inl h
      · exact Or.inr ⟨rfl, Or.inr ⟨i, hi, hi2, h3, h4⟩⟩

lemma pr_KB : PrimrecRel KB := by
  have hE : PrimrecRel (fun (j : ℕ) (q : List ℕ × List ℕ) => q.1.getD j 0 = q.2.getD j 0) :=
    pp_eq ((Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.snd) Primrec.fst)
      ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.snd) Primrec.fst)
  have hl1 : Primrec (fun q : List ℕ × List ℕ => q.1.length) := Primrec.list_length.comp Primrec.fst
  have hl2 : Primrec (fun q : List ℕ × List ℕ => q.2.length) := Primrec.list_length.comp Primrec.snd
  have hL := (pp_lt hl2 hl1).and (pp_forall_lt hE hl2 (Primrec.id (α := List ℕ × List ℕ)))
  have hI : PrimrecRel (fun (i : ℕ) (q : List ℕ × List ℕ) => i < q.2.length ∧
      (∀ j < i, q.1.getD j 0 = q.2.getD j 0) ∧ q.1.getD i 0 < q.2.getD i 0) :=
    (pp_lt Primrec.fst (hl2.comp Primrec.snd)).and ((pp_forall_lt hE Primrec.fst Primrec.snd).and
      (pp_lt ((Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.snd) Primrec.fst)
        ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.snd) Primrec.fst)))
  have hR := (hI.exists_mem_list.comp (Primrec.list_range.comp hl1) (Primrec.id (α := List ℕ × List ℕ)))
  have := hL.or hR
  exact this.of_eq (fun q => by rw [KB_iff, KBf]; simp)

def dl (n : ℕ) : List ℕ := (Encodable.decode (α := List ℕ) n).getD []

lemma dl_eq (n : ℕ) : dl n = Denumerable.ofNat (List ℕ) n := by
  simp [dl, Denumerable.decode_eq_ofNat]

lemma dl_inj {a b : ℕ} (h : dl a = dl b) : a = b := by
  rw [dl_eq, dl_eq] at h
  have := congrArg Encodable.encode h
  rwa [Denumerable.encode_ofNat, Denumerable.encode_ofNat] at this

lemma dl_enc (s : List ℕ) : dl (Encodable.encode s) = s := by
  rw [dl_eq, Denumerable.ofNat_encode]

lemma pr_dl : Primrec dl := Primrec.option_getD.comp Primrec.decode (Primrec.const [])

def Lrel (a b : ℕ) : Prop :=
  (valid (dl a) ∧ valid (dl b) ∧ KB (dl a) (dl b)) ∨ (¬ valid (dl a) ∧ valid (dl b)) ∨
    (¬ valid (dl a) ∧ ¬ valid (dl b) ∧ a < b)

lemma acc_invalid : ∀ a, ¬ valid (dl a) → Acc Lrel a := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a IH =>
  intro ha
  refine Acc.intro _ (fun b hb => ?_)
  rcases hb with ⟨-, h, -⟩ | ⟨-, h⟩ | ⟨hb, -, hlt⟩
  · exact absurd h ha
  · exact absurd h ha
  · exact IH b hlt hb

lemma acc_valid' (t : List ℕ) (ht : Acc RL t) : ∀ a, dl a = t → Acc Lrel a := by
  induction ht with
  | intro t _ IH =>
  intro a ha
  refine Acc.intro _ (fun b hb => ?_)
  rcases hb with ⟨hvb, -, hk⟩ | ⟨hb, -⟩ | ⟨hb, -, -⟩
  · exact IH (dl b) ⟨hvb, ha ▸ hk⟩ b rfl
  · exact acc_invalid b hb
  · exact acc_invalid b hb

lemma Lrel_wf : WellFounded Lrel := by
  refine ⟨fun a => ?_⟩
  by_cases h : valid (dl a)
  · exact acc_valid' (dl a) (acc_valid _ h) a rfl
  · exact acc_invalid a h

lemma KB_irrefl (s : List ℕ) : ¬ KB s s := KB_not_of_prefix (List.prefix_refl s)

instance Lrel_wo : IsWellOrder ℕ Lrel where
  wf := Lrel_wf
  trichotomous a b h1 h2 := by
    by_contra hne
    have hd : dl a ≠ dl b := fun e => hne (dl_inj e)
    unfold Lrel at h1 h2
    by_cases ha : valid (dl a) <;> by_cases hb : valid (dl b)
    · rcases KB_tri _ _ hd with h | h
      · exact h1 (Or.inl ⟨ha, hb, h⟩)
      · exact h2 (Or.inl ⟨hb, ha, h⟩)
    · exact h2 (Or.inr (Or.inl ⟨hb, ha⟩))
    · exact h1 (Or.inr (Or.inl ⟨ha, hb⟩))
    · rcases lt_trichotomy a b with h | h | h
      · exact h1 (Or.inr (Or.inr ⟨ha, hb, h⟩))
      · exact hne h
      · exact h2 (Or.inr (Or.inr ⟨hb, ha, h⟩))

lemma Lrel_computable : ComputablePred (fun p : ℕ × ℕ => Lrel p.1 p.2) := by
  have va := pr_valid.comp (pr_dl.comp (Primrec.fst (α := ℕ) (β := ℕ)))
  have vb := pr_valid.comp (pr_dl.comp (Primrec.snd (α := ℕ) (β := ℕ)))
  have kb := pr_KB.comp (pr_dl.comp (Primrec.fst (α := ℕ) (β := ℕ))) (pr_dl.comp Primrec.snd)
  have := (va.and (vb.and kb)).or ((va.not.and vb).or (va.not.and (vb.not.and
    (pp_lt (Primrec.fst (α := ℕ) (β := ℕ)) Primrec.snd))))
  obtain ⟨_, h⟩ := this
  exact ⟨_, h.to_comp⟩

lemma Lrel_cwo : IsComputableWellOrder Lrel := ⟨Lrel_wo, Lrel_computable⟩

end Order

section Rank
open Ordinal

lemma SI_numC (n : ℕ) : (SI (numC n)).num = n := by
  induction n with
  | zero => simp [numC]
  | succ n ih => simp [numC, ih]

noncomputable def sE (g : ℕ → ℕ) (c : ℕ) : ℕ := Nat.pair (if vstd c then 1 else 0) (Nat.pair (SI c).num (numC (g c)))

noncomputable def sN (h : ℕ) (g : ℕ → ℕ) (m : ℕ) : List ℕ := h :: (List.range m).map (sE g)

lemma sN_len (h : ℕ) (g : ℕ → ℕ) (m : ℕ) : mm (sN h g m) = m := by simp [mm, sN]
lemma sN_hd (h : ℕ) (g : ℕ → ℕ) (m : ℕ) : hd (sN h g m) = h := by simp [hd, sN]
lemma sN_Ent (h : ℕ) (g : ℕ → ℕ) (m c : ℕ) (hc : c < m) : Ent (sN h g m) c = sE g c := by
  simp [Ent, sN, List.getD_eq_getElem?_getD, hc]
lemma sN_Vb (h : ℕ) (g : ℕ → ℕ) (m c : ℕ) (hc : c < m) : Vb (sN h g m) c = vstd c := by
  rw [Vb, sN_Ent h g m c hc, sE]; cases vstd c <;> simp
lemma sN_Iv (h : ℕ) (g : ℕ → ℕ) (m c : ℕ) (hc : c < m) : Iv (sN h g m) c = (SI c).num := by
  rw [Iv, sN_Ent h g m c hc, sE]; simp
lemma sN_Av (h : ℕ) (g : ℕ → ℕ) (m c : ℕ) (hc : c < m) : Av (sN h g m) c = numC (g c) := by
  rw [Av, sN_Ent h g m c hc, sE]; simp

lemma KB_append (s l : List ℕ) (hl : l ≠ []) : KB (s ++ l) s := by
  induction s with
  | nil => cases l with
    | nil => exact absurd rfl hl
    | cons a l => simp [KB]
  | cons x s ih => exact Or.inr ⟨rfl, ih⟩

lemma sN_succ (h : ℕ) (g g' : ℕ → ℕ) (m : ℕ) (he : ∀ k < m, g' k = g k) :
    sN h g' (m + 1) = sN h g m ++ [sE g' m] := by
  simp only [sN, List.range_succ, List.map_append, List.map_cons, List.map_nil, List.cons_append]
  congr 2
  apply List.map_congr_left
  intro c hc
  simp only [List.mem_range] at hc
  simp [sE, he c hc]

variable (r : ℕ → ℕ → Prop) (φ : Formula) (hdef : Defines φ r) (har : φ.IsArithmetical)
  (n : ℕ) (hcert : cert (Nat.pair (encF φ) n))
include hdef har hcert

lemma sN_valid (g : ℕ → ℕ) (m : ℕ) (hg : ∀ k, k + 1 < m → r (g (k + 1)) (g k)) :
    valid (sN (Nat.pair (encF φ) n) g m) := by
  right
  have hP : Pp (sN (Nat.pair (encF φ) n) g m) = encF φ := by simp [Pp, sN_hd]
  refine ⟨by rw [sN_hd]; exact hcert, ?_, fun k hk => ⟨?_, ?_, ?_⟩⟩
  · intro h
    rw [sN_len] at h
    rw [hP, sN_Vb _ _ _ _ (by rwa [hP] at h), vstd_ar, decF_encF]; exact har
  · rw [sN_len] at hk
    obtain ⟨x, hx, hl⟩ := std_all k
    refine ⟨x, hx, ?_⟩
    rw [sN_len]
    by_cases h : m ≤ x / 2
    · exact Or.inl h
    · right; rw [sN_Vb _ _ _ _ (by omega)]; exact hl
  · simp only [ICs, sN_len]
    refine ⟨fun h => ?_, fun h => ?_, fun h ha hb => ?_, fun h ha hb => ?_, fun h ha hb => ?_,
      fun h ha hb => ?_⟩
    · rw [sN_Iv _ _ _ _ h]; simp
    · rw [sN_Iv _ _ _ _ h]; simp
    · rw [sN_Iv _ _ _ _ h, sN_Iv _ _ _ _ ha, sN_Iv _ _ _ _ hb]; simp
    · rw [sN_Iv _ _ _ _ h, sN_Iv _ _ _ _ ha, sN_Iv _ _ _ _ hb]; simp
    · rw [sN_Vb _ _ _ _ h, sN_Iv _ _ _ _ ha, sN_Iv _ _ _ _ hb]; simp
    · rw [sN_Vb _ _ _ _ h, sN_Iv _ _ _ _ ha, sN_Iv _ _ _ _ hb]; simp
  · intro h1 h2
    rw [sN_len] at h1 h2 hk
    rw [sN_Vb _ _ _ _ h2]
    simp only [dq, hP, sN_Av _ _ _ _ h1, sN_Av _ _ _ _ hk]
    rw [vstd_sat, decF_encF]
    simp only [SI_eN_ρ, SI_eN_σ, SI_numC]
    rw [Function.update_comm (by decide : (1 : ℕ) ≠ 0), hdef]
    exact hg k h1

lemma rank_le [IsWellOrder ℕ r] : ∀ x, ∀ (g : ℕ → ℕ) (m : ℕ), g m = x →
    (∀ k, k + 1 < m + 1 → r (g (k + 1)) (g k)) →
    typein r x ≤ typein Lrel (Encodable.encode (sN (Nat.pair (encF φ) n) g (m + 1))) := by
  intro x
  induction x using (IsWellFounded.wf (r := r)).induction with
  | _ x IH =>
  intro g m hx hg
  apply le_of_forall_lt
  intro c hc
  obtain ⟨y, rfl⟩ := typein_surj r (lt_trans hc (typein_lt_type r x))
  have hyx : r y x := (typein_lt_typein r).1 hc
  let g' : ℕ → ℕ := fun k => if k = m + 1 then y else g k
  have he : ∀ k < m + 1, g' k = g k := fun k hk => by simp [g', show k ≠ m + 1 by omega]
  have hg' : ∀ k, k + 1 < m + 1 + 1 → r (g' (k + 1)) (g' k) := by
    intro k hk
    by_cases hkm : k = m
    · subst hkm; simp [g', hx, hyx]
    · rw [he _ (by omega), he _ (by omega)]; exact hg k (by omega)
  have h1 := IH y hyx g' (m + 1) (by simp [g']) hg'
  refine lt_of_le_of_lt h1 ((typein_lt_typein Lrel).2 ?_)
  left
  refine ⟨?_, ?_, ?_⟩
  · rw [dl_enc]; exact sN_valid r φ hdef har n hcert g' _ hg'
  · rw [dl_enc]; exact sN_valid r φ hdef har n hcert g _ hg
  · rw [dl_enc, dl_enc, sN_succ _ g g' _ he]
    exact KB_append _ _ (by simp)

lemma type_le [IsWellOrder ℕ r] : type r ≤ typein Lrel (Encodable.encode ([] : List ℕ)) := by
  apply le_of_forall_lt
  intro c hc
  obtain ⟨x, rfl⟩ := typein_surj r hc
  refine lt_of_le_of_lt (rank_le r φ hdef har n hcert x (fun _ => x) 0 rfl (by intro k hk; omega))
    ((typein_lt_typein Lrel).2 ?_)
  left
  refine ⟨?_, ?_, ?_⟩
  · rw [dl_enc]; exact sN_valid r φ hdef har n hcert _ _ (by intro k hk; omega)
  · rw [dl_enc]; exact Or.inl rfl
  · rw [dl_enc, dl_enc]; simp [sN, KB]

end Rank

section Upper
open Ordinal

lemma bdd_ck : BddAbove {o | ∃ (r : ℕ → ℕ → Prop) (h : IsComputableWellOrder r),
    @Ordinal.type ℕ r h.1 = o} := by
  let f : {r : ℕ → ℕ → Prop // IsWellOrder ℕ r} → Ordinal.{0} := fun r => @Ordinal.type ℕ r.1 r.2
  have hsub : {o | ∃ (r : ℕ → ℕ → Prop) (h : IsComputableWellOrder r),
      @Ordinal.type ℕ r h.1 = o} ⊆ Set.range f := by
    rintro o ⟨r, h, rfl⟩; exact ⟨⟨r, h.1⟩, rfl⟩
  haveI : Small.{0} (Set.range f) := small_range f
  haveI := small_subset hsub
  exact Ordinal.bddAbove_of_small

theorem upper : z2Ordinal < omega1CK := by
  have h1 : z2Ordinal ≤ typein Lrel (Encodable.encode ([] : List ℕ)) := by
    apply csSup_le'
    rintro o ⟨r, hc, φ, har, hdef, hprov, rfl⟩
    haveI := hc.1
    have hp : Z2Proves (wfSentence (decF (encF φ))) := by rw [decF_encF]; exact hprov
    obtain ⟨n, hn⟩ := prov_cert _ hp
    exact type_le r φ hdef har n hn
  have h2 : type Lrel ≤ omega1CK := le_csSup bdd_ck ⟨Lrel, Lrel_cwo, rfl⟩
  exact lt_of_le_of_lt h1 (lt_of_lt_of_le (typein_lt_type Lrel _) h2)

end Upper
end OMA.Aux75

theorem OMA.solution : type_of% @OMA.S_wp_proof_theoretic_ordinal.main :=
  ⟨OMA.Aux75.lower, OMA.Aux75.upper⟩
