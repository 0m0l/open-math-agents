import OMAStatements.S_arxiv_2610_40076
/-! Disproof of arXiv:2610.40076v1 (9D Reeb calculus on O_q(SO_8/L_S)) at q = 2 via V(ϖ₁) and 46 block-diagonal relations. -/
namespace OMA.S_arxiv_2610_40076.Disproof
open OMA.S_arxiv_2610_40076 WeightModule
abbrev S2 := Fin 8 × Fin 8
abbrev S4 := S2 × S2
abbrev KIdx := Fin 20 ⊕ (Fin 13 × Fin 2)
def wWt (w : Word) (i : Node) : ℤ := (w.map (cartan i)).sum
def ShWt {K : Type*} [Semiring K] {X : Type*} (V : WeightModule K X) : Prop :=
  ∀ i j x y c, (y, c) ∈ V.pos j x -> V.weight i x = V.weight i y + cartan i j
lemma shT {K : Type*} [Field K] {X Y : Type*} {V : WeightModule K X} {W : WeightModule K Y}
    (q : K) (hV : ShWt V) (hW : ShWt W) : ShWt (V.tensor W q) := by
  intro i j ⟨x1, x2⟩ ⟨y1, y2⟩ c hm; simp only [tensor, List.mem_append, List.mem_map] at hm
  rcases hm with ⟨⟨z1, c1⟩, hz, he⟩ | ⟨⟨z2, c2⟩, hz, he⟩
  · rcases Prod.mk.inj he with ⟨hxy, _⟩; rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
    have := hV i j x1 z1 c1 hz; simp only [tensor]; omega
  · rcases Prod.mk.inj he with ⟨hxy, _⟩; rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
    have := hW i j x2 z2 c2 hz; simp only [tensor]; omega
lemma cZW {K : Type*} [Semiring K] {X : Type*} {V : WeightModule K X} (hS : ShWt V) {v : X -> K}
    (hv : ∀ i y, v y ≠ 0 -> V.weight i y = 0) (w : Word) (x : X)
    (hne : ∃ i, V.weight i x ≠ wWt w i) : V.coeff v w x = 0 := by
  induction w generalizing x with
  | nil => rcases hne with ⟨i, hi⟩; by_contra h; exact hi (by simpa [wWt] using hv i x h)
  | cons j w ih =>
    rcases hne with ⟨i, hi⟩; change ((V.pos j x).map fun (y, c) => c * V.coeff v w y).sum = 0
    apply List.sum_eq_zero; intro z hz; simp only [List.mem_map] at hz; rcases hz with ⟨⟨y, c⟩, hm, rfl⟩
    have hs := hS i j x y c hm
    have hy : V.weight i y ≠ wWt w i := by
      intro he; apply hi; simp only [wWt, List.map_cons, List.sum_cons] at *; omega
    rw [ih y ⟨i, hy⟩, mul_zero]
def ExpWt (p : Expansion) (wt : Node -> ℤ) : Prop := ∀ wc ∈ p, ∀ i, wWt wc.1 i = wt i
lemma pZW {K : Type*} [Field K] {X : Type*} {V : WeightModule K X} (hS : ShWt V) {v : X -> K}
    (hv : ∀ i y, v y ≠ 0 -> V.weight i y = 0) (p : Expansion) (wt : Node -> ℤ)
    (hp : ExpWt p wt) (q : K) (x : X) (hne : ∃ i, V.weight i x ≠ wt i) :
    pairing (fun w => V.coeff v w x) p q = 0 := by
  unfold pairing; apply List.sum_eq_zero; intro z hz; simp only [List.mem_map] at hz
  rcases hz with ⟨⟨w, c⟩, hm, rfl⟩; rcases hne with ⟨i, hi⟩
  rw [cZW hS hv w x ⟨i, by rw [hp (w, c) hm i]; exact hi⟩, mul_zero]
def fW (i : Fin 9) (k : Node) : ℤ := match i with
  | 0 => cartan k 1 | 1 => cartan k 0 + cartan k 1 | 2 => cartan k 2 + cartan k 1
  | 3 => cartan k 3 + cartan k 1 | 4 => cartan k 0 + cartan k 2 + cartan k 1
  | 5 => cartan k 0 + cartan k 3 + cartan k 1 | 6 => cartan k 2 + cartan k 3 + cartan k 1
  | 7 => cartan k 0 + cartan k 2 + cartan k 3 + cartan k 1
  | 8 => cartan k 0 + 2 * cartan k 1 + cartan k 2 + cartan k 3
def fL : Fin 9 -> ℕ := ![1, 2, 2, 2, 3, 3, 3, 4, 5]
lemma frW : ∀ i : Fin 9, ExpWt (frame i) (fW i) := by unfold ExpWt; decide
lemma fPr : ∀ i : Fin 9, ∀ wc ∈ frame i,
    wc.1.length = fL i ∧ 0 ≤ wc.2.exponent ∧ wc.2.exponent ≤ 3 ∧ wc.2.denominatorPower ≤ 2 := by decide
lemma pEwt (ij : Index) : ExpWt (pairExpansion ij) (fun k => fW ij.1 k + fW ij.2 k) := by
  intro wc hm k; simp only [pairExpansion, List.mem_flatMap, List.mem_map] at hm
  rcases hm with ⟨⟨a, c⟩, ha, ⟨b, d⟩, hb, rfl⟩; simp only [wWt, List.map_append, List.sum_append]
  rw [← wWt, ← wWt, frW ij.1 (a, c) ha k, frW ij.2 (b, d) hb k]
lemma pEpr (ij : Index) : ∀ wc ∈ pairExpansion ij,
    wc.1.length = fL ij.1 + fL ij.2 ∧ 0 ≤ wc.2.exponent ∧ wc.2.exponent ≤ 6 ∧ wc.2.denominatorPower ≤ 4 := by
  intro wc hm; simp only [pairExpansion, List.mem_flatMap, List.mem_map] at hm
  rcases hm with ⟨⟨a, c⟩, ha, ⟨b, d⟩, hb, rfl⟩
  have h1 := fPr ij.1 (a, c) ha; have h2 := fPr ij.2 (b, d) hb
  dsimp only at h1 h2 ⊢; simp only [List.length_append]; omega
def wV : Node -> Fin 8 -> ℤ
  | 0,0 => 1 | 0,1 => -1 | 0,6 => 1 | 0,7 => -1 | 1,1 => 1 | 1,2 => -1 | 1,5 => 1 | 1,6 => -1
  | 2,2 => 1 | 2,3 => -1 | 2,4 => 1 | 2,5 => -1 | 3,2 => 1 | 3,3 => 1 | 3,4 => -1 | 3,5 => -1 | _,_ => 0
def nxt : Node -> Fin 8 -> Option (Fin 8)
  | 0,0 => some 1 | 0,6 => some 7 | 1,1 => some 2 | 1,5 => some 6
  | 2,2 => some 3 | 2,4 => some 5 | 3,2 => some 4 | 3,3 => some 5 | _,_ => none
def pV (i : Node) (a : Fin 8) : List (Fin 8 × ℤ) := match nxt i a with | some b => [(b, 1)] | none => []
def nV : Node -> Fin 8 -> List (Fin 8 × ℤ)
  | 0,1 => [(0,1)] | 0,7 => [(6,1)] | 1,2 => [(1,1)] | 1,6 => [(5,1)]
  | 2,3 => [(2,1)] | 2,5 => [(4,1)] | 3,4 => [(2,1)] | 3,5 => [(3,1)] | _,_ => []
noncomputable def VC : WeightModule ℂ (Fin 8) where
  weight := wV
  pos i x := (pV i x).map fun (y, c) => (y, (c : ℂ))
  neg i x := (nV i x).map fun (y, c) => (y, (c : ℂ))
noncomputable def VVC : WeightModule ℂ S2 := VC.tensor VC 2
noncomputable def M4C : WeightModule ℂ S4 := VVC.tensor VVC 2
def w4 (i : Node) (x : S4) : ℤ := wV i x.1.1 + wV i x.1.2 + (wV i x.2.1 + wV i x.2.2)
lemma M4w (i : Node) (x : S4) : M4C.weight i x = w4 i x := rfl
def vbZ (x : S2) : ℤ := if x = (6, 1) then -2 else if x = (7, 0) then 1 else 0
noncomputable def vbC (x : S2) : ℂ := (vbZ x : ℂ)
noncomputable def vIC (x : S4) : ℂ := vbC x.1 * vbC x.2
def p2 : ℤ -> ℤ | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16 | 5 => 32 | _ => 64
def p5 : ℕ -> ℤ | 0 => 625 | 1 => 125 | 2 => 25 | 3 => 5 | _ => 1
lemma p2e (k : ℤ) (h0 : 0 ≤ k) (h6 : k ≤ 6) : (p2 k : ℂ) = (2 : ℂ) ^ k := by interval_cases k <;> norm_num [p2]
lemma sZ {α : Type*} (L : List α) (f : α -> ℤ) (g : α -> ℂ) (k : ℂ)
    (h : ∀ a ∈ L, (f a : ℂ) = k * g a) : ((L.map f).sum : ℂ) = k * (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, Int.cast_add, mul_add]; rw [h a (by simp), ih fun b hb => h b (by simp [hb])]
lemma aIC {X : Type*} (a : X -> List (X × ℤ)) (v : X -> ℤ) (x : X) :
    act (fun z => (a z).map fun (y, c) => (y, (c : ℂ))) (fun z => (v z : ℂ)) x = ((act a v x : ℤ) : ℂ) := by
  simp only [act]; generalize a x = L
  induction L with
  | nil => simp
  | cons hd tl ih => rcases hd with ⟨y, c⟩; simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul, ih]
lemma wVR : ∀ i : Node, ∀ x : Fin 8, wV i x = -1 ∨ wV i x = 0 ∨ wV i x = 1 := by decide
lemma p2w (i : Node) (x : Fin 8) : (p2 (wV i x + 1) : ℂ) = 2 * (2 : ℂ) ^ wV i x := by
  rw [p2e _ (by rcases wVR i x with h|h|h <;> omega) (by rcases wVR i x with h|h|h <;> omega), zpow_add₀ (by norm_num), zpow_one]; ring
lemma qNW (i : Node) (x : Fin 8) : ((2 : ℂ) ^ wV i x - (2 : ℂ) ^ (-wV i x)) / ((2 : ℂ) - (2 : ℂ)⁻¹) = (wV i x : ℂ) := by
  rcases wVR i x with h | h | h <;> rw [h] <;> norm_num
def PZ (i : Node) := act (pV i)
def NZ (i : Node) := act (nV i)
abbrev bvZ (y : Fin 8) : Fin 8 -> ℤ := basisVector y
lemma VC1 : VC.typeOne (2 : ℂ) := by
  have hP : ∀ k (v : Fin 8 -> ℤ), act (VC.pos k) (fun z => (v z : ℂ)) = fun z => (PZ k v z : ℂ) := fun k v => funext fun z => aIC (pV k) v z
  have hN : ∀ k (v : Fin 8 -> ℤ), act (VC.neg k) (fun z => (v z : ℂ)) = fun z => (NZ k v z : ℂ) := fun k v => funext fun z => aIC (nV k) v z
  have hb : ∀ y : Fin 8, (basisVector (K := ℂ) y) = fun z => (bvZ y z : ℂ) := fun y => funext fun z => by simp only [basisVector]; split_ifs <;> simp
  have h1 : ∀ i j x y, PZ j (bvZ y) x ≠ 0 -> wV i x = wV i y + cartan i j := by decide
  have h2 : ∀ i j x y, NZ j (bvZ y) x ≠ 0 -> wV i x = wV i y - cartan i j := by decide
  have h3 : ∀ i j x y, PZ i (NZ j (bvZ y)) x - NZ j (PZ i (bvZ y)) x = if i = j ∧ x = y then wV i x else 0 := by decide
  have h4 : ∀ i j x y, cartan i j = 0 → PZ i (PZ j (bvZ y)) x = PZ j (PZ i (bvZ y)) x ∧ NZ i (NZ j (bvZ y)) x = NZ j (NZ i (bvZ y)) x := by decide
  have h5 : ∀ i j x y, cartan i j = -1 →
      2 * PZ i (PZ i (PZ j (bvZ y))) x - 5 * PZ i (PZ j (PZ i (bvZ y))) x + 2 * PZ j (PZ i (PZ i (bvZ y))) x = 0 ∧
      2 * NZ i (NZ i (NZ j (bvZ y))) x - 5 * NZ i (NZ j (NZ i (bvZ y))) x + 2 * NZ j (NZ i (NZ i (bvZ y))) x = 0 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ⟨i, j, x, y⟩ hne; simp only [hb, hP] at hne; exact h1 i j x y (by exact_mod_cast hne)
  · intro ⟨i, j, x, y⟩ hne; simp only [hb, hN] at hne; exact h2 i j x y (by exact_mod_cast hne)
  · intro ⟨i, j, x, y⟩; simp only [hb, hP, hN]
    change (PZ i (NZ j (bvZ y)) x : ℂ) - (NZ j (PZ i (bvZ y)) x : ℂ) =
      if i = j ∧ x = y then ((2 : ℂ) ^ wV i x - (2 : ℂ) ^ (-wV i x)) / ((2 : ℂ) - (2 : ℂ)⁻¹) else 0
    rw [qNW]; have := congrArg (Int.cast (R := ℂ)) (h3 i j x y); push_cast at this; split_ifs at this ⊢ <;> simpa using this
  · intro ⟨i, j, x, y⟩ hc; simp only [hb, hP, hN]; obtain ⟨hp, hn⟩ := h4 i j x y hc; exact ⟨by exact_mod_cast hp, by exact_mod_cast hn⟩
  · intro ⟨i, j, x, y⟩ hc; simp only [hb, hP, hN]; obtain ⟨hp, hn⟩ := h5 i j x y hc
    have hpq := congrArg (Int.cast (R := ℂ)) hp; push_cast at hpq
    have hnq := congrArg (Int.cast (R := ℂ)) hn; push_cast at hnq
    exact ⟨by linear_combination hpq / 2, by linear_combination hnq / 2⟩
lemma VCs : ShWt VC := by
  intro i j x y c hm; simp only [VC, List.mem_map] at hm; rcases hm with ⟨⟨y', c'⟩, hm', he⟩; rcases Prod.mk.inj he with ⟨rfl, _⟩
  have h : ∀ i j x, (pV j x).all (fun p => wV i x == wV i p.1 + cartan i j) = true := by decide
  exact beq_iff_eq.mp (List.all_eq_true.mp (h i j x) (y', c') hm')
def p2V (i : Node) (x : S2) : List (S2 × ℤ) :=
  ((pV i x.1).map fun (y, c) => ((y, x.2), c * p2 (wV i x.2 + 1))) ++ ((pV i x.2).map fun (y, c) => ((x.1, y), 2 * c))
def n2V (i : Node) (x : S2) : List (S2 × ℤ) :=
  ((nV i x.1).map fun (y, c) => ((y, x.2), 2 * c)) ++ ((nV i x.2).map fun (y, c) => ((x.1, y), c * p2 (1 - wV i x.1)))
lemma ap2Z (i : Node) (v : S2 -> ℤ) (x : S2) : ((act (p2V i) v x : ℤ) : ℂ) = 2 * act (VVC.pos i) (fun z => (v z : ℂ)) x := by
  simp only [act, p2V, VVC, tensor, VC, List.map_append, List.map_map, List.sum_append, Int.cast_add, mul_add]
  congr 1
  · exact sZ _ _ _ 2 fun ⟨y, c⟩ _ => by simp only [Function.comp_apply, Int.cast_mul, p2w]; ring
  · exact sZ _ _ _ 2 fun ⟨y, c⟩ _ => by simp only [Function.comp_apply, Int.cast_mul, Int.cast_ofNat]; ring
lemma an2Z (i : Node) (v : S2 -> ℤ) (x : S2) : ((act (n2V i) v x : ℤ) : ℂ) = 2 * act (VVC.neg i) (fun z => (v z : ℂ)) x := by
  have hp : (p2 (1 - wV i x.1) : ℂ) = 2 * (2 : ℂ) ^ (-wV i x.1) := by
    rw [p2e _ (by rcases wVR i x.1 with h|h|h <;> omega) (by rcases wVR i x.1 with h|h|h <;> omega),
      show (1 - wV i x.1 : ℤ) = (-wV i x.1) + 1 by omega, zpow_add₀ (by norm_num), zpow_one]; ring
  simp only [act, n2V, VVC, tensor, VC, List.map_append, List.map_map, List.sum_append, Int.cast_add, mul_add]
  congr 1
  · exact sZ _ _ _ 2 fun ⟨y, c⟩ _ => by simp only [Function.comp_apply, Int.cast_mul, Int.cast_ofNat]; ring
  · exact sZ _ _ _ 2 fun ⟨y, c⟩ _ => by simp only [Function.comp_apply, Int.cast_mul, hp]; ring
lemma VVCf : VVC.leviFixed vbC := by
  have hw : ∀ i : Node, ∀ x : S2, vbZ x ≠ 0 -> wV i x.1 + wV i x.2 = 0 := by decide
  have hpn : ∀ i : Node, i ≠ 1 -> ∀ x : S2, act (p2V i) vbZ x = 0 ∧ act (n2V i) vbZ x = 0 := by decide
  refine ⟨fun i x hne => hw i x (by rw [vbC] at hne; exact_mod_cast hne), fun i hi x => ?_⟩
  obtain ⟨hp, hn⟩ := hpn i hi x
  have hp' := ap2Z i vbZ x; rw [hp, Int.cast_zero] at hp'
  have hn' := an2Z i vbZ x; rw [hn, Int.cast_zero] at hn'
  change act (VVC.pos i) (fun z => (vbZ z : ℂ)) x = 0 ∧ act (VVC.neg i) (fun z => (vbZ z : ℂ)) x = 0
  exact ⟨by linear_combination -hp' / 2, by linear_combination -hn' / 2⟩
lemma M4s : ShWt M4C := shT 2 (shT 2 VCs VCs) (shT 2 VCs VCs)
lemma v0 (i : Node) (y : S4) (hy : vIC y ≠ 0) : M4C.weight i y = 0 := by
  have h1 := VVCf.1 i y.1 (left_ne_zero_of_mul hy); have h2 := VVCf.1 i y.2 (right_ne_zero_of_mul hy)
  change VVC.weight i y.1 + VVC.weight i y.2 = 0; omega
def mo {α β : Type*} [Zero β] (o : Option α) (f : α -> β) : β := match o with | some a => f a | none => 0
lemma mo0 {α : Type*} (o : Option α) (f : α -> ℂ) (h : ∀ a, o = some a -> f a = 0) : mo o f = 0 := by
  cases o with | none => rfl | some a => exact h a rfl
lemma moZ {α : Type*} (o : Option α) (f : α -> ℤ) (g : α -> ℂ) (k : ℂ) (h : ∀ a, (f a : ℂ) = k * g a) :
    ((mo o f : ℤ) : ℂ) = k * mo o g := by cases o <;> simp [mo, h]
def cZ : Word -> S4 -> ℤ
  | [], ((a, b), (c, d)) => vbZ (a, b) * vbZ (c, d)
  | i :: w, ((a, b), (c, d)) =>
    if 1 < b.val ∨ 1 < d.val then 0 else
    let k := p2 (wV i c + wV i d + 2)
    (mo (nxt i a) (fun a' => p2 (wV i b + 1) * k * cZ w ((a', b), (c, d))) +
     mo (nxt i b) (fun b' => 2 * k * cZ w ((a, b'), (c, d)))) +
    (mo (nxt i c) (fun c' => 4 * p2 (wV i d + 1) * cZ w ((a, b), (c', d))) +
     mo (nxt i d) (fun d' => 8 * cZ w ((a, b), (c, d'))))
noncomputable abbrev mc (w : Word) (a b c d : Fin 8) : ℂ := M4C.coeff vIC w ((a, b), (c, d))
lemma nxt_le : ∀ (i : Node) (a b : Fin 8), nxt i a = some b -> a.val ≤ b.val := by decide
lemma vbZ_hi : ∀ a b : Fin 8, 1 < b.val -> vbZ (a, b) = 0 := by decide
lemma M4step (i : Node) (w : Word) (a b c d : Fin 8) :
    mc (i :: w) a b c d =
      (mo (nxt i a) (fun a' => (2 : ℂ) ^ wV i b * (2 : ℂ) ^ (wV i c + wV i d) * mc w a' b c d) +
       mo (nxt i b) (fun b' => (2 : ℂ) ^ (wV i c + wV i d) * mc w a b' c d)) +
      (mo (nxt i c) (fun c' => (2 : ℂ) ^ wV i d * mc w a b c' d) +
       mo (nxt i d) (fun d' => mc w a b c d')) := by
  dsimp only [mc]
  change ((M4C.pos i ((a, b), (c, d))).map fun p => p.2 * M4C.coeff vIC w p.1).sum = _
  generalize M4C.coeff vIC w = f
  simp only [M4C, VVC, VC, tensor, pV, List.map_append, List.sum_append, List.map_map]
  congr 1
  · congr 1
    · cases nxt i a <;> simp [mo, mul_assoc]
    · cases nxt i b <;> simp [mo]
  · congr 1
    · cases nxt i c <;> simp [mo]
    · cases nxt i d <;> simp [mo]
lemma M4z (w : Word) (a b c d : Fin 8) (h : 1 < b.val ∨ 1 < d.val) : mc w a b c d = 0 := by
  induction w generalizing a b c d with
  | nil => rcases h with hb | hd <;> simp [mc, WeightModule.coeff, vIC, vbC, vbZ_hi _ _ ‹_›]
  | cons i w ih =>
    rw [M4step,
      mo0 _ _ fun a' _ => by rw [ih a' b c d h, mul_zero],
      mo0 _ _ fun b' hn => by rw [ih a b' c d (h.imp (fun hb => lt_of_lt_of_le hb (nxt_le i b b' hn)) id), mul_zero],
      mo0 _ _ fun c' _ => by rw [ih a b c' d h, mul_zero],
      mo0 _ _ fun d' hn => ih a b c d' (h.imp id (fun hd => lt_of_lt_of_le hd (nxt_le i d d' hn)))]
    ring
lemma cZe (w : Word) (x : S4) : (cZ w x : ℂ) = (8 : ℂ) ^ w.length * M4C.coeff vIC w x := by
  rcases x with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  induction w generalizing a b c d with
  | nil => simp [cZ, vIC, vbC, WeightModule.coeff]
  | cons i w ih =>
    by_cases hhi : 1 < b.val ∨ 1 < d.val
    · simp only [cZ, if_pos hhi, Int.cast_zero, M4z (i :: w) a b c d hhi, mul_zero]
    · simp only [cZ, if_neg hhi, M4step, List.length_cons, pow_succ, Int.cast_add]
      have hpk : (p2 (wV i c + wV i d + 2) : ℂ) = 4 * (2 : ℂ) ^ (wV i c + wV i d) := by
        have h0 : 0 ≤ wV i c + wV i d + 2 := by rcases wVR i c with h1|h1|h1 <;> rcases wVR i d with h2|h2|h2 <;> omega
        have h6 : wV i c + wV i d + 2 ≤ 6 := by rcases wVR i c with h1|h1|h1 <;> rcases wVR i d with h2|h2|h2 <;> omega
        rw [p2e _ h0 h6, zpow_add₀ (by norm_num)]; norm_num; ring
      rw [moZ (nxt i a) _ (fun a' => (2 : ℂ) ^ wV i b * (2 : ℂ) ^ (wV i c + wV i d) * mc w a' b c d)
            ((8 : ℂ) ^ w.length * 8) (fun a' => by push_cast; rw [p2w, hpk, ih a' b c d]; ring),
          moZ (nxt i b) _ (fun b' => (2 : ℂ) ^ (wV i c + wV i d) * mc w a b' c d)
            ((8 : ℂ) ^ w.length * 8) (fun b' => by push_cast; rw [hpk, ih a b' c d]; ring),
          moZ (nxt i c) _ (fun c' => (2 : ℂ) ^ wV i d * mc w a b c' d)
            ((8 : ℂ) ^ w.length * 8) (fun c' => by push_cast; rw [p2w, ih a b c' d]; ring),
          moZ (nxt i d) _ (fun d' => mc w a b c d')
            ((8 : ℂ) ^ w.length * 8) (fun d' => by push_cast; rw [ih a b c d']; ring)]
      ring
def vZ (c : Coefficient) : ℤ := c.n * p2 c.exponent * p2 c.denominatorPower * p5 c.denominatorPower
lemma v2Ze (c : Coefficient) (he0 : 0 ≤ c.exponent) (he6 : c.exponent ≤ 6) (hd : c.denominatorPower ≤ 4) :
    (vZ c : ℂ) = 625 * c.value (2 : ℂ) := by
  have hd' : (p2 c.denominatorPower : ℂ) * (p5 c.denominatorPower : ℂ) = 625 / ((2 : ℂ) + (2 : ℂ)⁻¹) ^ c.denominatorPower := by
    have : c.denominatorPower ≤ 4 := hd; interval_cases c.denominatorPower <;> norm_num [p2, p5]
  simp only [vZ, Coefficient.value, Int.cast_mul, p2e c.exponent he0 he6]
  linear_combination (c.n : ℂ) * (2 : ℂ) ^ c.exponent * hd'
def eZ (x : S4) (ij : Index) : ℤ := ((pairExpansion ij).map fun (w, c) => vZ c * cZ w x).sum
noncomputable def cC (x : S4) : Word -> ℂ := fun w => M4C.coeff vIC w x
noncomputable def qm (x : S4) : Index -> ℂ := quadraticMap 2 (cC x)
lemma eZe (x : S4) (ij : Index) : (eZ x ij : ℂ) = 625 * (8 : ℂ) ^ (fL ij.1 + fL ij.2) * qm x ij := by
  have hp := pEpr ij
  simp only [qm, quadraticMap, LinearMap.pi_apply, evaluate, LinearMap.coe_mk, AddHom.coe_mk, eZ, pairing, cC]
  generalize pairExpansion ij = L at hp ⊢
  induction L with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨w, c⟩; have h1 := hp (w, c) (by simp); have h2 := ih fun wc hwc => hp wc (List.mem_cons_of_mem _ hwc)
    simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul]
    rw [h2, v2Ze c h1.2.1 h1.2.2.1 h1.2.2.2, cZe w x, h1.1]; ring
def r1D : Fin 20 -> S4 × Index := ![
  (((5,1),(5,1)),(0,0)),(((3,1),(5,1)),(0,3)),(((3,1),(3,1)),(3,3)),(((4,1),(5,1)),(0,2)),
  (((2,1),(3,1)),(3,6)),(((4,1),(4,1)),(2,2)),(((2,1),(4,1)),(2,6)),(((2,1),(2,1)),(6,6)),
  (((5,0),(5,1)),(0,1)),(((3,0),(3,1)),(3,5)),(((4,0),(4,1)),(2,4)),(((2,0),(2,1)),(6,7)),
  (((5,0),(5,0)),(1,1)),(((3,0),(5,0)),(1,5)),(((3,0),(3,0)),(5,5)),(((4,0),(5,0)),(1,4)),
  (((2,0),(3,0)),(5,7)),(((4,0),(4,0)),(4,4)),(((2,0),(4,0)),(4,7)),(((2,0),(2,0)),(7,7))]
def r2D : Fin 13 -> (S4 × S4) × (Index × Index) := ![
  ((((1,1),(6,1)),((2,1),(5,1))),((0,6),(2,3))),((((3,0),(5,1)),((3,1),(5,0))),((0,5),(1,3))),
  ((((4,0),(5,1)),((4,1),(5,0))),((0,4),(1,2))),((((2,0),(3,1)),((2,1),(3,0))),((3,7),(5,6))),
  ((((2,0),(4,1)),((2,1),(4,0))),((2,7),(4,6))),((((0,1),(5,1)),((1,0),(5,1))),((0,8),(8,0))),
  ((((0,1),(3,1)),((1,0),(3,1))),((3,8),(8,3))),((((0,1),(4,1)),((1,0),(4,1))),((2,8),(8,2))),
  ((((0,1),(2,1)),((1,0),(2,1))),((6,8),(8,6))),((((0,0),(6,1)),((2,0),(5,0))),((1,7),(4,5))),
  ((((0,0),(5,1)),((0,1),(5,0))),((1,8),(8,1))),((((0,0),(3,1)),((0,1),(3,0))),((5,8),(8,5))),
  ((((0,0),(4,1)),((0,1),(4,0))),((4,8),(8,4)))]
def wSt : KIdx -> S4
  | Sum.inl m => (r1D m).1 | Sum.inr (m, 0) => (r2D m).1.1 | Sum.inr (m, 1) => (r2D m).1.2
lemma wN0 : ∀ k : KIdx, ∃ i : Node, w4 i (wSt k) ≠ 0 := by decide
lemma wNF : ∀ k : KIdx, ∀ f : Fin 9, ∃ i : Node, w4 i (wSt k) ≠ fW f i := by decide
lemma r1o : ∀ m : Fin 20, ∀ k : KIdx, k ≠ Sum.inl m → ∃ i : Node, w4 i (wSt k) ≠ fW (r1D m).2.1 i + fW (r1D m).2.2 i := by decide
lemma r2o : ∀ m : Fin 13, ∀ k : KIdx, k ≠ Sum.inr (m, 0) -> k ≠ Sum.inr (m, 1) →
    (∃ i : Node, w4 i (wSt k) ≠ fW (r2D m).2.1.1 i + fW (r2D m).2.1.2 i) ∧
    (∃ i : Node, w4 i (wSt k) ≠ fW (r2D m).2.2.1 i + fW (r2D m).2.2.2 i) := by decide
lemma r1Z (m : Fin 20) : eZ (r1D m).1 (r1D m).2 ≠ 0 := by fin_cases m <;> decide +kernel
def dZ (m : Fin 13) : ℤ :=
  eZ (r2D m).1.1 (r2D m).2.1 * eZ (r2D m).1.2 (r2D m).2.2 - eZ (r2D m).1.1 (r2D m).2.2 * eZ (r2D m).1.2 (r2D m).2.1
lemma r2dZ (m : Fin 13) : dZ m ≠ 0 := by fin_cases m <;> decide +kernel
lemma cPr (x : S4) : cC x ∈ products 2 := ⟨8, 8, 8, 8, VC, VC, VC, VC, VC1, VC1, VC1, VC1, vbC, vbC, x, VVCf, VVCf, rfl⟩
lemma cCl (k : KIdx) : cC (wSt k) ∈ classifying 2 := by
  refine ⟨⟨Submodule.subset_span (Or.inr (cPr (wSt k))), ?_⟩, ?_⟩
  · change pairing (cC (wSt k)) [([], ⟨1, 0, 0⟩)] 2 = 0
    simp only [pairing, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, cC]
    rw [cZW M4s v0 [] (wSt k) (by simpa [wWt, M4w] using wN0 k), mul_zero]
  · change cC (wSt k) ∈ ⨅ i, (evaluate (frame i) 2).ker
    rw [Submodule.mem_iInf]; intro f; change pairing (cC (wSt k)) (frame f) 2 = 0
    exact pZW M4s v0 (frame f) (fW f) (frW f) 2 (wSt k) (by simpa [M4w] using wNF k f)
lemma r1n (m : Fin 20) : qm (r1D m).1 (r1D m).2 ≠ 0 := by
  intro hz; have h := eZe (r1D m).1 (r1D m).2; rw [hz, mul_zero] at h; exact r1Z m (by exact_mod_cast h)
lemma r2d (m : Fin 13) :
    qm (r2D m).1.1 (r2D m).2.1 * qm (r2D m).1.2 (r2D m).2.2 - qm (r2D m).1.1 (r2D m).2.2 * qm (r2D m).1.2 (r2D m).2.1 ≠ 0 := by
  intro hz; set d := r2D m
  have hZ : (dZ m : ℂ) = 0 := by
    simp only [dZ, Int.cast_sub, Int.cast_mul]
    rw [eZe d.1.1 d.2.1, eZe d.1.2 d.2.2, eZe d.1.1 d.2.2, eZe d.1.2 d.2.1]
    linear_combination (625 * (8 : ℂ) ^ (fL d.2.1.1 + fL d.2.1.2)) * (625 * (8 : ℂ) ^ (fL d.2.2.1 + fL d.2.2.2)) * hz
  exact r2dZ m (by exact_mod_cast hZ)
lemma dZI {a b u11 u12 u21 u22 : ℂ} (h1 : a * u11 + b * u21 = 0) (h2 : a * u12 + b * u22 = 0)
    (hd : u11 * u22 - u12 * u21 ≠ 0) : a = 0 ∧ b = 0 := by
  have ha : a * (u11 * u22 - u12 * u21) = 0 := by linear_combination u22 * h1 - u21 * h2
  have hb : b * (u11 * u22 - u12 * u21) = 0 := by linear_combination u11 * h2 - u12 * h1
  exact ⟨(mul_eq_zero.mp ha).resolve_right hd, (mul_eq_zero.mp hb).resolve_right hd⟩
lemma wLI : LinearIndependent ℂ (fun k : KIdx => qm (wSt k)) := by
  rw [Fintype.linearIndependent_iff]; intro g hg k
  cases k with
  | inl m =>
    have hs := congrFun hg (r1D m).2; simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hs
    have hz : ∀ l ∈ Finset.univ, l ≠ Sum.inl m → g l * qm (wSt l) (r1D m).2 = 0 := by
      intro l _ hne
      have hq : qm (wSt l) (r1D m).2 = 0 := pZW M4s v0 (pairExpansion (r1D m).2) _ (pEwt _) 2 (wSt l) (by simpa [M4w] using r1o m l hne)
      rw [hq, mul_zero]
    rw [Finset.sum_eq_single (Sum.inl m) hz (by simp)] at hs; exact (mul_eq_zero.mp hs).resolve_right (r1n m)
  | inr p =>
    rcases p with ⟨m, b⟩
    have hs1 := congrFun hg (r2D m).2.1; have hs2 := congrFun hg (r2D m).2.2
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hs1 hs2
    have hc : ∀ (ij : Index) (ho : ∀ l : KIdx, l ≠ Sum.inr (m, 0) -> l ≠ Sum.inr (m, 1) →
          ∃ i : Node, w4 i (wSt l) ≠ fW ij.1 i + fW ij.2 i),
        ∑ l : KIdx, g l * qm (wSt l) ij = g (Sum.inr (m, 0)) * qm (r2D m).1.1 ij + g (Sum.inr (m, 1)) * qm (r2D m).1.2 ij := by
      intro ij ho
      rw [← Finset.sum_subset (show ({Sum.inr (m, 0), Sum.inr (m, 1)} : Finset KIdx) ⊆ Finset.univ by simp)]
      · rw [Finset.sum_pair (by intro h; cases h)]; rfl
      · intro l _ hl; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
        have hq : qm (wSt l) ij = 0 := pZW M4s v0 (pairExpansion ij) _ (pEwt _) 2 (wSt l) (by simpa [M4w] using ho l hl.1 hl.2)
        rw [hq, mul_zero]
    rw [hc (r2D m).2.1 (fun l h0 h1 => (r2o m l h0 h1).1)] at hs1
    rw [hc (r2D m).2.2 (fun l h0 h1 => (r2o m l h0 h1).2)] at hs2
    obtain ⟨h0, h1⟩ := dZI hs1 hs2 (r2d m)
    fin_cases b
    · exact h0
    · exact h1
lemma fr46 : 46 ≤ Module.finrank ℂ (relations 2) := by
  let v : KIdx -> relations 2 := fun k => ⟨quadraticMap 2 (cC (wSt k)), Submodule.mem_map_of_mem (cCl k)⟩
  have hli : LinearIndependent ℂ v := LinearIndependent.of_comp (relations 2).subtype wLI
  have hle := hli.fintype_card_le_finrank
  have hcard : Fintype.card KIdx = 46 := by decide
  omega
lemma p2ne1 (n : ℕ) (hn : 0 < n) : ((2 : ℂ) ^ n) ≠ 1 := by
  intro h; have hnorm := congrArg norm h; simp only [norm_pow, Complex.norm_ofNat, norm_one] at hnorm
  have hlt : (1 : ℝ) < (2 : ℝ) ^ n := one_lt_pow₀ (by norm_num) (Nat.ne_of_gt hn); linarith
end OMA.S_arxiv_2610_40076.Disproof
open OMA.S_arxiv_2610_40076 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2610_40076.main) := by
  intro hmain
  have h36 : Module.finrank ℂ ((Index -> ℂ) ⧸ relations 2) = 36 := (hmain 2 (by norm_num) Disproof.p2ne1).1
  have hadd := Submodule.finrank_quotient_add_finrank (relations 2)
  have h81 : Module.finrank ℂ (Index -> ℂ) = 81 := by simp
  have h46 := Disproof.fr46; omega
