import OMAStatements.S_mo_234325
import Mathlib.Tactic

namespace W17P234325
open OMA.S_mo_234325

variable {k : Type} [Field k] {m : ℕ}

/-- The 2-cocycle expression. -/
def cocExpr (L : LieStruct k m) (B : Fin m → Fin m → k) (i j l : Fin m) : k :=
  ∑ s : Fin m, (L.c i j s * B s l + L.c j l s * B s i + L.c l i s * B s j)

/-- The CYBE expression. -/
def cybeExpr (L : LieStruct k m) (R : Fin m → Fin m → k) (a b c : Fin m) : k :=
  ∑ p : Fin m, ∑ q : Fin m,
    (R p b * R q c * L.c p q a + R a p * R q c * L.c p q b + R a p * R b q * L.c p q c)

lemma RB_t {B R : Fin m → Fin m → k} (hR : IsSkew R) (hinv : IsMatInv B R) (x y : Fin m) :
    ∑ i : Fin m, R x i * B y i = -(if y = x then 1 else 0) := by
  have h : ∀ i : Fin m, R x i * B y i = -(B y i * R i x) := by
    intro i
    rw [hR x i]
    ring
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_neg_distrib, hinv.1 y x]

lemma collapse1 {B R : Fin m → Fin m → k} (hR : IsSkew R) (hinv : IsMatInv B R)
    (g : Fin m → k) (x : Fin m) :
    ∑ l : Fin m, ∑ s : Fin m, g s * (R x l * B s l) = - g x := by
  rw [Finset.sum_comm]
  have h : ∀ s : Fin m, ∑ l : Fin m, g s * (R x l * B s l)
      = g s * (-(if s = x then 1 else 0)) := by
    intro s
    rw [← Finset.mul_sum, RB_t hR hinv]
  rw [Finset.sum_congr rfl (fun s _ => h s)]
  simp

lemma invert {B R : Fin m → Fin m → k} (hinv : IsMatInv B R) (f : Fin m → k) (x : Fin m) :
    ∑ a : Fin m, B x a * (∑ i : Fin m, R a i * f i) = f x := by
  have h : ∀ a : Fin m, B x a * (∑ i : Fin m, R a i * f i)
      = ∑ i : Fin m, (B x a * R a i) * f i := by
    intro a
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [Finset.sum_congr rfl (fun a _ => h a), Finset.sum_comm]
  have h2 : ∀ i : Fin m, ∑ a : Fin m, (B x a * R a i) * f i
      = (if x = i then 1 else 0) * f i := by
    intro i
    rw [← Finset.sum_mul, hinv.1 x i]
  rw [Finset.sum_congr rfl (fun i _ => h2 i)]
  simp

lemma main_identity (L : LieStruct k m) (B R : Fin m → Fin m → k)
    (hB : IsSkew B) (hR : IsSkew R) (hinv : IsMatInv B R) (a b c : Fin m) :
    ∑ i : Fin m, ∑ j : Fin m, ∑ l : Fin m, (R a i * R b j * R c l) * cocExpr L B i j l
      = - cybeExpr L R a b c := by
  -- split the triple sum into the three pieces
  have hsplit : ∀ i j l : Fin m, (R a i * R b j * R c l) * cocExpr L B i j l
      = ((R a i * R b j * R c l) * ∑ s : Fin m, (L.c i j s * B s l))
      + ((R a i * R b j * R c l) * ∑ s : Fin m, (L.c j l s * B s i))
      + ((R a i * R b j * R c l) * ∑ s : Fin m, (L.c l i s * B s j)) := by
    intro i j l
    rw [cocExpr, Finset.sum_add_distrib, Finset.sum_add_distrib, mul_add, mul_add]
  have pieceA : ∀ i j : Fin m,
      ∑ l : Fin m, ((R a i * R b j * R c l) * ∑ s : Fin m, (L.c i j s * B s l))
        = -(R a i * R b j * L.c i j c) := by
    intro i j
    have h1 : ∀ l : Fin m, ((R a i * R b j * R c l) * ∑ s : Fin m, (L.c i j s * B s l))
        = ∑ s : Fin m, (R a i * R b j * L.c i j s) * (R c l * B s l) := by
      intro l
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun s _ => by ring)
    rw [Finset.sum_congr rfl (fun l _ => h1 l), collapse1 hR hinv]
  have pieceB : ∀ j l : Fin m,
      ∑ i : Fin m, ((R a i * R b j * R c l) * ∑ s : Fin m, (L.c j l s * B s i))
        = -(R b j * R c l * L.c j l a) := by
    intro j l
    have h1 : ∀ i : Fin m, ((R a i * R b j * R c l) * ∑ s : Fin m, (L.c j l s * B s i))
        = ∑ s : Fin m, (R b j * R c l * L.c j l s) * (R a i * B s i) := by
      intro i
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun s _ => by ring)
    rw [show (∑ i : Fin m, ((R a i * R b j * R c l) * ∑ s : Fin m, (L.c j l s * B s i)))
        = ∑ i : Fin m, ∑ s : Fin m, (R b j * R c l * L.c j l s) * (R a i * B s i) from
      Finset.sum_congr rfl (fun i _ => h1 i), collapse1 hR hinv]
  have pieceC : ∀ i l : Fin m,
      ∑ j : Fin m, ((R a i * R b j * R c l) * ∑ s : Fin m, (L.c l i s * B s j))
        = -(R a i * R c l * L.c l i b) := by
    intro i l
    have h1 : ∀ j : Fin m, ((R a i * R b j * R c l) * ∑ s : Fin m, (L.c l i s * B s j))
        = ∑ s : Fin m, (R a i * R c l * L.c l i s) * (R b j * B s j) := by
      intro j
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun s _ => by ring)
    rw [show (∑ j : Fin m, ((R a i * R b j * R c l) * ∑ s : Fin m, (L.c l i s * B s j)))
        = ∑ j : Fin m, ∑ s : Fin m, (R a i * R c l * L.c l i s) * (R b j * B s j) from
      Finset.sum_congr rfl (fun j _ => h1 j), collapse1 hR hinv]
  have hA : (∑ i : Fin m, ∑ j : Fin m, ∑ l : Fin m,
        ((R a i * R b j * R c l) * ∑ s : Fin m, (L.c i j s * B s l)))
      = ∑ i : Fin m, ∑ j : Fin m, -(R a i * R b j * L.c i j c) :=
    Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => pieceA i j))
  have hB2 : (∑ i : Fin m, ∑ j : Fin m, ∑ l : Fin m,
        ((R a i * R b j * R c l) * ∑ s : Fin m, (L.c j l s * B s i)))
      = ∑ j : Fin m, ∑ l : Fin m, -(R b j * R c l * L.c j l a) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun l _ => pieceB j l)
  have hC2 : (∑ i : Fin m, ∑ j : Fin m, ∑ l : Fin m,
        ((R a i * R b j * R c l) * ∑ s : Fin m, (L.c l i s * B s j)))
      = ∑ i : Fin m, ∑ l : Fin m, -(R a i * R c l * L.c l i b) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun l _ => pieceC i l)
  have hneg : ∀ (f : Fin m → Fin m → k),
      (∑ x : Fin m, ∑ y : Fin m, -(f x y)) = -(∑ x : Fin m, ∑ y : Fin m, f x y) := by
    intro f
    simp only [Finset.sum_neg_distrib]
  have e1 : (∑ p : Fin m, ∑ q : Fin m, R p b * R q c * L.c p q a)
      = ∑ j : Fin m, ∑ l : Fin m, (R b j * R c l * L.c j l a) := by
    refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
    rw [hR p b, hR q c]
    ring
  have e2 : (∑ p : Fin m, ∑ q : Fin m, R a p * R q c * L.c p q b)
      = ∑ i : Fin m, ∑ l : Fin m, (R a i * R c l * L.c l i b) := by
    refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
    rw [hR q c, L.skew p q b]
    ring
  have hcybe : - cybeExpr L R a b c
      = (∑ i : Fin m, ∑ j : Fin m, -(R a i * R b j * L.c i j c))
        + (∑ j : Fin m, ∑ l : Fin m, -(R b j * R c l * L.c j l a))
        + (∑ i : Fin m, ∑ l : Fin m, -(R a i * R c l * L.c l i b)) := by
    rw [hneg, hneg, hneg, ← e1, ← e2, cybeExpr]
    simp only [Finset.sum_add_distrib]
    ring
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl
      (fun j _ => Finset.sum_congr rfl (fun l _ => hsplit i j l)))]
  simp only [Finset.sum_add_distrib]
  rw [hA, hB2, hC2, hcybe]

lemma triple_invert (B R : Fin m → Fin m → k) (hinv : IsMatInv B R)
    (F : Fin m → Fin m → Fin m → k)
    (hS : ∀ a b c : Fin m,
      ∑ i : Fin m, ∑ j : Fin m, ∑ l : Fin m, (R a i * R b j * R c l) * F i j l = 0)
    (i j l : Fin m) : F i j l = 0 := by
  have step1 : ∀ (b c x : Fin m),
      (∑ j : Fin m, ∑ l : Fin m, (R b j * R c l) * F x j l) = 0 := by
    intro b c x
    have key := invert hinv
      (fun i' => ∑ j : Fin m, ∑ l : Fin m, (R b j * R c l) * F i' j l) x
    have hzero : ∀ a : Fin m,
        (∑ i' : Fin m, R a i' * (∑ j : Fin m, ∑ l : Fin m, (R b j * R c l) * F i' j l)) = 0 := by
      intro a
      have h1 : ∀ i' : Fin m, R a i' * (∑ j : Fin m, ∑ l : Fin m, (R b j * R c l) * F i' j l)
          = ∑ j : Fin m, ∑ l : Fin m, (R a i' * R b j * R c l) * F i' j l := by
        intro i'
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun l _ => by ring)
      rw [Finset.sum_congr rfl (fun i' _ => h1 i')]
      exact hS a b c
    rw [← key]
    simp [hzero]
  have step2 : ∀ (c x y : Fin m), (∑ l : Fin m, R c l * F x y l) = 0 := by
    intro c x y
    have key := invert hinv (fun j' => ∑ l : Fin m, R c l * F x j' l) y
    have hzero : ∀ b : Fin m,
        (∑ j' : Fin m, R b j' * (∑ l : Fin m, R c l * F x j' l)) = 0 := by
      intro b
      have h1 : ∀ j' : Fin m, R b j' * (∑ l : Fin m, R c l * F x j' l)
          = ∑ l : Fin m, (R b j' * R c l) * F x j' l := by
        intro j'
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun l _ => by ring)
      rw [Finset.sum_congr rfl (fun j' _ => h1 j')]
      exact step1 b c x
    rw [← key]
    simp [hzero]
  have key := invert hinv (fun l' => F i j l') l
  have hzero : ∀ c : Fin m, (∑ l' : Fin m, R c l' * F i j l') = 0 := fun c => step2 c i j
  rw [← key]
  simp [hzero]

lemma correspondence (L : LieStruct k m) (B R : Fin m → Fin m → k)
    (hB : IsSkew B) (hR : IsSkew R) (hinv : IsMatInv B R) :
    Is2Cocycle L B ↔ IsCYBE L R := by
  constructor
  · rintro ⟨-, hcoc⟩
    refine ⟨hR, fun a b c => ?_⟩
    have h := main_identity L B R hB hR hinv a b c
    have hz : (∑ i : Fin m, ∑ j : Fin m, ∑ l : Fin m,
        (R a i * R b j * R c l) * cocExpr L B i j l) = 0 := by
      have hcoc0 : ∀ i j l : Fin m, cocExpr L B i j l = 0 := fun i j l => hcoc i j l
      simp [hcoc0]
    rw [hz] at h
    show cybeExpr L R a b c = 0
    exact neg_eq_zero.mp h.symm
  · rintro ⟨-, hcyb⟩
    refine ⟨hB, fun i j l => ?_⟩
    have hS : ∀ a b c : Fin m, (∑ i : Fin m, ∑ j : Fin m, ∑ l : Fin m,
        (R a i * R b j * R c l) * cocExpr L B i j l) = 0 := by
      intro a b c
      rw [main_identity L B R hB hR hinv a b c]
      have hz : cybeExpr L R a b c = 0 := hcyb a b c
      rw [hz, neg_zero]
    exact triple_invert B R hinv (cocExpr L B) hS i j l

lemma coboundary_cocycle (L : LieStruct k m) (ℓ : Fin m → k) :
    Is2Cocycle L (coboundaryForm L ℓ) := by
  constructor
  · intro i j
    show (∑ s : Fin m, L.c i j s * ℓ s) = -(∑ s : Fin m, L.c j i s * ℓ s)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [L.skew i j s]
    ring
  · intro i j l
    have h : ∀ s : Fin m, (L.c i j s * coboundaryForm L ℓ s l
        + L.c j l s * coboundaryForm L ℓ s i + L.c l i s * coboundaryForm L ℓ s j)
        = ∑ t : Fin m,
          (L.c i j s * L.c s l t + L.c j l s * L.c s i t + L.c l i s * L.c s j t) * ℓ t := by
      intro s
      show (L.c i j s * (∑ t : Fin m, L.c s l t * ℓ t)
        + L.c j l s * (∑ t : Fin m, L.c s i t * ℓ t)
        + L.c l i s * (∑ t : Fin m, L.c s j t * ℓ t)) = _
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun t _ => by ring)
    rw [Finset.sum_congr rfl (fun s _ => h s), Finset.sum_comm]
    have h2 : ∀ t : Fin m, (∑ s : Fin m,
        (L.c i j s * L.c s l t + L.c j l s * L.c s i t + L.c l i s * L.c s j t) * ℓ t) = 0 := by
      intro t
      rw [← Finset.sum_mul, L.jacobi i j l t, zero_mul]
    rw [Finset.sum_congr rfl (fun t _ => h2 t)]
    simp

def c2 : Fin 2 → Fin 2 → Fin 2 → ℚ :=
  ![![![0,0], ![0,2]],
    ![![0,-2], ![0,0]]]

def L2 : LieStruct ℚ 2 where
  c := c2
  skew := by
    intro i j s
    fin_cases i <;> fin_cases j <;> fin_cases s <;> simp [c2]
  jacobi := by
    intro i j l t
    fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases t <;>
      simp [c2, Fin.sum_univ_two]

def e2 : Fin 2 → SL3 :=
  ![⟨![![1,0,0],![0,-1,0],![0,0,0]], by simp⟩,
    ⟨![![0,1,0],![0,0,0],![0,0,0]], by simp⟩]

def l2 : Fin 2 → ℚ := ![0, 1/2]

def R2 : Fin 2 → Fin 2 → ℚ := ![![0,-1],![1,0]]

lemma sub2 : IsSL3Subalgebra L2 e2 := by
  constructor
  · intro f hf i
    have h00 := hf 0 0
    have h01 := hf 0 1
    simp [e2, Fin.sum_univ_two] at h00 h01
    fin_cases i <;> simp [h00, h01]
  · intro i j u v
    fin_cases i <;> fin_cases j <;> fin_cases u <;> fin_cases v <;>
      simp [sl3Comm, e2, L2, c2, Fin.sum_univ_three, Fin.sum_univ_two] <;> norm_num

lemma skew2 : IsSkew R2 := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [R2]

lemma matinv2 : IsMatInv (coboundaryForm L2 l2) R2 := by
  constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    simp [coboundaryForm, L2, c2, R2, l2, Fin.sum_univ_two] <;> norm_num

def c4 : Fin 4 → Fin 4 → Fin 4 → ℚ :=
  ![![![0,0,0,0], ![0,2,0,0], ![0,0,1,0], ![0,0,0,1]],
    ![![0,-2,0,0], ![0,0,0,0], ![0,0,0,0], ![0,0,0,0]],
    ![![0,0,-1,0], ![0,0,0,0], ![0,0,0,0], ![0,1,0,0]],
    ![![0,0,0,-1], ![0,0,0,0], ![0,-1,0,0], ![0,0,0,0]]]

def L4 : LieStruct ℚ 4 where
  c := c4
  skew := by
    intro i j s
    fin_cases i <;> fin_cases j <;> fin_cases s <;> simp [c4]
  jacobi := by
    intro i j l t
    fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases t <;>
      simp [c4, Fin.sum_univ_four] <;> norm_num

def e4 : Fin 4 → SL3 :=
  ![⟨![![1,0,0],![0,0,0],![0,0,-1]], by simp⟩,
    ⟨![![0,0,1],![0,0,0],![0,0,0]], by simp⟩,
    ⟨![![0,1,0],![0,0,0],![0,0,0]], by simp⟩,
    ⟨![![0,0,0],![0,0,1],![0,0,0]], by simp⟩]

def l4 : Fin 4 → ℚ := ![0, 1/2, 0, 0]

def R4 : Fin 4 → Fin 4 → ℚ := ![![0,-1,0,0],![1,0,0,0],![0,0,0,-2],![0,0,2,0]]

lemma sub4 : IsSL3Subalgebra L4 e4 := by
  constructor
  · intro f hf i
    have h00 := hf 0 0
    have h02 := hf 0 2
    have h01 := hf 0 1
    have h12 := hf 1 2
    simp [e4, Fin.sum_univ_four] at h00 h02 h01 h12
    fin_cases i <;> simp [h00, h01, h02, h12]
  · intro i j u v
    fin_cases i <;> fin_cases j <;> fin_cases u <;> fin_cases v <;>
      simp [sl3Comm, e4, L4, c4, Fin.sum_univ_three, Fin.sum_univ_four] <;> norm_num

lemma skew4 : IsSkew R4 := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [R4]

lemma matinv4 : IsMatInv (coboundaryForm L4 l4) R4 := by
  constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    simp [coboundaryForm, L4, c4, R4, l4, Fin.sum_univ_four] <;> norm_num

end W17P234325

open W17P234325 OMA.S_mo_234325 in
theorem OMA.solution : type_of% @OMA.S_mo_234325.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k _ m L B R hB hR hinv
    exact correspondence L B R hB hR hinv
  · intro k _ m L ℓ
    refine ⟨coboundary_cocycle L ℓ, fun R hR hinv => ?_⟩
    exact (correspondence L (coboundaryForm L ℓ) R (coboundary_cocycle L ℓ).1 hR hinv).mp
      (coboundary_cocycle L ℓ)
  · exact ⟨L2, e2, l2, R2, sub2, skew2, matinv2,
      (correspondence L2 (coboundaryForm L2 l2) R2 (coboundary_cocycle L2 l2).1 skew2
        matinv2).mp (coboundary_cocycle L2 l2)⟩
  · exact ⟨L4, e4, l4, R4, sub4, skew4, matinv4,
      (correspondence L4 (coboundaryForm L4 l4) R4 (coboundary_cocycle L4 l4).1 skew4
        matinv4).mp (coboundary_cocycle L4 l4)⟩
