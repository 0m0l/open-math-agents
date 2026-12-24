import OMAStatements.S_mo_294202
import Mathlib

open OMA.S_mo_294202

namespace OMA.P_mo_294202

open Fin.CommRing

abbrev Mat := Fin 3 × Fin 3 × Fin 3 × Fin 3

def rep : Fin 4 → Mat := ![(1,0,0,1),(0,1,1,0),(0,1,1,1),(0,1,1,2)]
def rinv : Fin 4 → Mat := ![(1,0,0,1),(0,1,1,0),(2,1,1,0),(1,1,1,0)]

def tau (j : Fin 4) (x : Mat) : Fin 3 :=
  if f3MatDet x = 0 then 0
  else if x.2.2 = (rep j).2.2 then 1
  else if x.2.2 = (f3Mul 2 (rep j).2.2.1, f3Mul 2 (rep j).2.2.2) then 2 else 0

def etaZ (a : Fin 3) : ℤ := if a.val = 1 then 1 else if a.val = 2 then -1 else 0

def Mg (g : Mat) (j k : Fin 4) : ℤ := etaZ (tau k (f3MatMul (rep j) g))

def mm (M N : Fin 4 → Fin 4 → ℤ) : Fin 4 → Fin 4 → ℤ :=
  fun j k => M j 0 * N 0 k + M j 1 * N 1 k + M j 2 * N 2 k + M j 3 * N 3 k

def Am : Fin 4 → Fin 4 → ℤ := ![![0,1,1,1],![-1,0,-1,1],![-1,1,0,-1],![-1,-1,1,0]]

def gu : Mat := (1,1,0,1)
def gt : Mat := (2,0,0,1)
def gw : Mat := (0,1,2,0)

theorem D1 : ∀ a b d p q r t : Fin 3, a ≠ 0 → ∀ j : Fin 4,
    tau j (f3MatMul (a,b,0,d) (p,q,r,t)) = f3Mul d (tau j (p,q,r,t)) := by decide +kernel

theorem D2 : ∀ p q r t : Fin 3, f3MatDet (p,q,r,t) ≠ 0 → ∃ a b d : Fin 3, ∃ j : Fin 4,
    a ≠ 0 ∧ d ≠ 0 ∧ (p,q,r,t) = f3MatMul (a,b,0,d) (rep j) := by decide +kernel

theorem D3 : ∀ j k : Fin 4, tau k (rep j) = if k = j then 1 else 0 := by decide +kernel

theorem D6 : ∀ p q r t : Fin 3, f3MatDet (p,q,r,t) = 1 → ∀ j k : Fin 4,
    mm Am (Mg (p,q,r,t)) j k = mm (Mg (p,q,r,t)) Am j k := by decide +kernel

theorem D7 : ∀ j k : Fin 4, mm Am Am j k = if j = k then -3 else 0 := by decide +kernel

theorem Mg_u : Mg gu = ![![1,0,0,0],![0,0,1,0],![0,0,0,1],![0,1,0,0]] := by decide +kernel
theorem Mg_t : Mg gt = ![![1,0,0,0],![0,-1,0,0],![0,0,0,-1],![0,0,-1,0]] := by decide +kernel
theorem Mg_w : Mg gw = ![![0,-1,0,0],![1,0,0,0],![0,0,0,-1],![0,0,1,0]] := by decide +kernel
theorem D8 : ∀ j k : Fin 4, Mg (rep j) 0 k = if k = j then 1 else 0 := by decide +kernel
theorem D9 : ∀ j k : Fin 4, Mg (rinv j) k 0 = if k = j then 1 else 0 := by decide +kernel
theorem D10 : ∀ j : Fin 4, f3MatDet (rep j) ≠ 0 ∧ f3MatDet (rinv j) ≠ 0 := by decide +kernel
theorem D11 : ∀ a b : Fin 3, etaZ (f3Mul a b) = etaZ a * etaZ b := by decide +kernel
theorem D13 : ∀ a b : Fin 3, a ≠ 0 → b ≠ 0 → a * b * a ^ 3 * b ^ 3 = 1 := by decide
theorem D14 : ∀ a b : Fin 3, a ≠ 0 → b ≠ 0 → a * b ≠ 0 := by decide
theorem D15 : f3MatDet gu = 1 ∧ f3MatDet gt ≠ 0 ∧ f3MatDet gw = 1 := by decide

def cands : List (Mat × Mat) := [((0, 1, 1, 0), (1, 2, 1, 1)), ((0, 1, 1, 0), (0, 1, 1, 1)), ((0, 1, 1, 0), (0, 1, 2, 2)), ((0, 1, 1, 0), (1, 1, 1, 2)), ((0, 1, 1, 0), (0, 1, 1, 2)), ((0, 1, 1, 0), (0, 1, 2, 1)), ((0, 1, 1, 0), (0, 1, 1, 0)), ((1, 0, 0, 2), (1, 0, 1, 1)), ((1, 0, 0, 2), (1, 0, 2, 1)), ((1, 0, 0, 2), (1, 1, 0, 1)), ((0, 1, 2, 0), (0, 1, 1, 1)), ((0, 1, 1, 0), (1, 2, 0, 1)), ((1, 0, 0, 2), (1, 1, 0, 2)), ((0, 1, 1, 0), (1, 1, 0, 1)), ((0, 1, 2, 0), (0, 1, 1, 2)), ((0, 1, 1, 0), (0, 1, 2, 0)), ((0, 1, 1, 1), (0, 1, 2, 2)), ((0, 1, 1, 2), (0, 1, 2, 1)), ((0, 1, 1, 1), (0, 1, 1, 2)), ((0, 1, 1, 2), (0, 1, 2, 0)), ((0, 1, 1, 0), (1, 2, 0, 2)), ((0, 1, 1, 2), (0, 1, 1, 1)), ((0, 1, 1, 0), (1, 1, 0, 2)), ((0, 1, 1, 1), (0, 1, 2, 0))]

theorem D12 : ∀ p q r t : Fin 3, f3MatDet (p,q,r,t) = 1 → ∃ c ∈ cands,
    f3MatDet c.1 ≠ 0 ∧ f3MatDet c.2 ≠ 0 ∧ f3MatProd [f3Comm c.1 c.2] = (p,q,r,t) := by
  decide +kernel

theorem F1 : ∀ a b : Fin 3, f3Add a b = a + b := by decide
theorem F2 : ∀ a b : Fin 3, f3Mul a b = a * b := by decide
theorem F3 : ∀ a b : Fin 3, f3Sub a b = a - b := by decide

theorem f3assoc (A B C : Mat) : f3MatMul (f3MatMul A B) C = f3MatMul A (f3MatMul B C) := by
  obtain ⟨a1, a2, a3, a4⟩ := A
  obtain ⟨b1, b2, b3, b4⟩ := B
  obtain ⟨c1, c2, c3, c4⟩ := C
  simp only [f3MatMul, F1, F2, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem f3detmul (A B : Mat) : f3MatDet (f3MatMul A B) = f3MatDet A * f3MatDet B := by
  obtain ⟨a1, a2, a3, a4⟩ := A
  obtain ⟨b1, b2, b3, b4⟩ := B
  simp only [f3MatDet, f3MatMul, F1, F2, F3]
  ring

theorem f3detinv (A : Mat) : f3MatDet (f3MatInv A) = f3MatDet A ^ 3 := by
  obtain ⟨a1, a2, a3, a4⟩ := A
  simp only [f3MatInv, f3MatDet, F2, F3]
  ring

theorem etaZ0 : etaZ 0 = 0 := by decide
theorem etaZ1 : etaZ 1 = 1 := by decide
theorem etaZ2 : etaZ 2 = -1 := by decide

section P3
variable {K : Type*} [Field K]

def row (x : Mat) (c : Fin 4 → K) : K :=
  (etaZ (tau 0 x) : K) * c 0 + (etaZ (tau 1 x) : K) * c 1 + (etaZ (tau 2 x) : K) * c 2 +
    (etaZ (tau 3 x) : K) * c 3

def mk (c : Fin 4 → K) : Mat × ℤ → K := fun x => row x.1 c * zpow2 x.2

def co (f : Mat × ℤ → K) : Fin 4 → K := fun j => f (rep j, 0)

def mv (M : Fin 4 → Fin 4 → ℤ) (c : Fin 4 → K) : Fin 4 → K :=
  fun j => (M j 0 : K) * c 0 + (M j 1 : K) * c 1 + (M j 2 : K) * c 2 + (M j 3 : K) * c 3

def ej (j : Fin 4) : Fin 4 → K := fun k => if k = j then 1 else 0

theorem eta_cast (a : Fin 3) : (f3Eta a : K) = (etaZ a : K) := by
  unfold f3Eta etaZ; split_ifs <;> simp

theorem zpow2_eq (k : ℤ) : zpow2 (K := K) k = (2:K) ^ k := by
  cases k with
  | ofNat n => simp [zpow2]
  | negSucc n => simp [zpow2, zpow_negSucc]

theorem zpow2_zero : zpow2 (K := K) 0 = 1 := by simp [zpow2_eq]

theorem row_B (a b d : Fin 3) (ha : a ≠ 0) (x : Mat) (c : Fin 4 → K) :
    row (f3MatMul (a,b,0,d) x) c = (etaZ d : K) * row x c := by
  obtain ⟨p, q, r, t⟩ := x
  simp only [row, D1 a b d p q r t ha, D11]
  push_cast; ring

theorem row_nonGL (x : Mat) (h : f3MatDet x = 0) (c : Fin 4 → K) : row x c = 0 := by
  simp [row, tau, h, etaZ0]

theorem row_rep (j : Fin 4) (c : Fin 4 → K) : row (rep j) c = c j := by
  simp only [row, D3]
  fin_cases j <;> simp [etaZ0, etaZ1]

theorem co_mk (c : Fin 4 → K) : co (mk c) = c := by
  funext j; simp [co, mk, row_rep, zpow2_zero]

theorem mk_add (c d : Fin 4 → K) : mk (fun j => c j + d j) = mk c + mk d := by
  funext x; simp only [mk, row, Pi.add_apply]; ring

theorem mk_smul (a : K) (c : Fin 4 → K) : mk (fun j => a * c j) = fun x => a * mk c x := by
  funext x; simp only [mk, row]; ring

theorem mk_zero : mk (fun _ => (0:K)) = 0 := by
  funext x; simp [mk, row]

theorem mk_inj (c d : Fin 4 → K) (h : mk c = mk d) : c = d := by
  rw [← co_mk c, ← co_mk d, h]

theorem mk_mem [CharZero K] (c : Fin 4 → K) : IsWitnessInd K (mk c) := by
  constructor
  · intro g hg
    simp only [mk]
    rw [row_nonGL g.1 (not_not.mp hg), zero_mul]
  · intro a b d k ha hd g hg
    simp only [mk]
    rw [row_B a b d ha, zpow2_eq, zpow2_eq, zpow2_eq, zpow_add₀ two_ne_zero, eta_cast]
    ring

theorem mem_eq {f : Mat × ℤ → K} (hf : IsWitnessInd K f) : f = mk (co f) := by
  funext x
  obtain ⟨x1, n⟩ := x
  by_cases hx : f3MatDet x1 = 0
  · rw [hf.1 (x1, n) (fun h => h hx)]
    simp [mk, row_nonGL x1 hx]
  · obtain ⟨p, q, r, t⟩ := x1
    obtain ⟨a, b, d, j, ha, hd, he⟩ := D2 p q r t hx
    rw [he]
    have e := hf.2 a b d n ha hd (rep j, 0) (D10 j).1
    simp only [add_zero] at e
    rw [e]
    simp only [mk, row_B a b d ha, row_rep, co, eta_cast]
    ring

theorem U_iff [CharZero K] {f : Mat × ℤ → K} : IsWitnessInd K f ↔ ∃ c, f = mk c :=
  ⟨fun hf => ⟨_, mem_eq hf⟩, fun ⟨c, hc⟩ => hc ▸ mk_mem c⟩

theorem U_act {f : Mat × ℤ → K} (hf : IsWitnessInd K f) {g : Mat × ℤ} (hg : IsGL2F3 g.1) :
    IsWitnessInd K (witnessAct g f) := by
  constructor
  · intro x hx
    show f (f3MatMul x.1 g.1, x.2 + g.2) = 0
    apply hf.1
    intro h
    apply hx
    intro h0
    apply h
    show f3MatDet (f3MatMul x.1 g.1) = 0
    rw [f3detmul, h0, zero_mul]
  · intro a b d k ha hd h hh
    show f (f3MatMul (f3MatMul (a,b,0,d) h.1) g.1, k + h.2 + g.2) =
      f3Eta d * zpow2 k * f (f3MatMul h.1 g.1, h.2 + g.2)
    rw [f3assoc, add_assoc]
    exact hf.2 a b d k ha hd (f3MatMul h.1 g.1, h.2 + g.2)
      (by show f3MatDet _ ≠ 0; rw [f3detmul]; exact D14 _ _ hh hg)

theorem act_mk [CharZero K] {g : Mat} (hg : IsGL2F3 g) (c : Fin 4 → K) :
    witnessAct (g, 0) (mk c) = mk (mv (Mg g) c) := by
  rw [mem_eq (U_act (mk_mem c) (g := (g, 0)) hg)]
  congr 1
  funext j
  show mk c (f3MatMul (rep j) g, 0 + 0) = _
  simp only [mk, add_zero, zpow2_zero, mul_one]
  rfl

theorem mv_add (M : Fin 4 → Fin 4 → ℤ) (c d : Fin 4 → K) :
    mv M (fun j => c j + d j) = fun j => mv M c j + mv M d j := by
  funext j; simp only [mv]; ring

theorem mv_lin (M : Fin 4 → Fin 4 → ℤ) (x y : K) (c d : Fin 4 → K) :
    mv M (fun j => x * c j + y * d j) = fun j => x * mv M c j + y * mv M d j := by
  funext j; simp only [mv]; ring

theorem mv_smul (M : Fin 4 → Fin 4 → ℤ) (a : K) (c : Fin 4 → K) :
    mv M (fun j => a * c j) = fun j => a * mv M c j := by
  funext j; simp only [mv]; ring

theorem mv_mm (M N : Fin 4 → Fin 4 → ℤ) (c : Fin 4 → K) : mv M (mv N c) = mv (mm M N) c := by
  funext j; simp only [mv, mm]; push_cast; ring

theorem mv_comm {g : Mat} (hg : f3MatDet g = 1) (c : Fin 4 → K) :
    mv Am (mv (Mg g) c) = mv (Mg g) (mv Am c) := by
  rw [mv_mm, mv_mm]
  congr 1
  funext j k
  obtain ⟨p, q, r, t⟩ := g
  exact D6 p q r t hg j k

theorem mv_AA (c : Fin 4 → K) : mv Am (mv Am c) = fun j => -3 * c j := by
  rw [mv_mm]; funext j
  fin_cases j <;> simp [mv, D7]

theorem act_u (c : Fin 4 → K) : mv (Mg gu) c = ![c 0, c 2, c 3, c 1] := by
  rw [Mg_u]; funext j; fin_cases j <;> simp [mv]

theorem act_t (c : Fin 4 → K) : mv (Mg gt) c = ![c 0, -c 1, -c 3, -c 2] := by
  rw [Mg_t]; funext j; fin_cases j <;> simp [mv]

theorem act_w (c : Fin 4 → K) : mv (Mg gw) c = ![-c 1, c 0, -c 3, c 2] := by
  rw [Mg_w]; funext j; fin_cases j <;> simp [mv]

theorem act_A (c : Fin 4 → K) :
    mv Am c = ![c 1 + c 2 + c 3, -c 0 - c 2 + c 3, -c 0 + c 1 - c 3, -c 0 - c 1 + c 2] := by
  funext j; fin_cases j <;> simp [mv, Am] <;> ring

theorem mv_rep0 (j : Fin 4) (c : Fin 4 → K) : mv (Mg (rep j)) c 0 = c j := by
  simp only [mv, D8]
  fin_cases j <;> simp

theorem mv_rinv (j : Fin 4) : mv (Mg (rinv j)) (ej 0) = (ej j : Fin 4 → K) := by
  funext k
  simp only [mv, ej, D9]
  fin_cases k <;> fin_cases j <;> simp

/-! subspace helpers -/
theorem W_lin {W : (Mat × ℤ → K) → Prop}
    (hW : IsSubspace (fun (c : K) (f : Mat × ℤ → K) x => c * f x) W)
    {c d : Fin 4 → K} (h1 : W (mk c)) (h2 : W (mk d)) (a b : K) (r : Fin 4 → K)
    (e : ∀ j, a * c j + b * d j = r j) : W (mk r) := by
  have : mk r = (fun x => a * mk c x) + (fun x => b * mk d x) := by
    funext x
    simp only [mk, row, Pi.add_apply]
    rw [← e 0, ← e 1, ← e 2, ← e 3]; ring
  rw [this]
  exact hW.2.1 _ _ (hW.2.2 a _ h1) (hW.2.2 b _ h2)

theorem W_one {W : (Mat × ℤ → K) → Prop}
    (hW : IsSubspace (fun (c : K) (f : Mat × ℤ → K) x => c * f x) W)
    {c : Fin 4 → K} (h1 : W (mk c)) (b : K) (hb : b ≠ 0) (r : Fin 4 → K)
    (e : ∀ j, r j * b = c j) : W (mk r) := by
  have : mk r = fun x => b⁻¹ * mk c x := by
    rw [← mk_smul]; congr 1; funext j
    rw [← e j, mul_comm, mul_assoc, mul_inv_cancel₀ hb, mul_one]
  rw [this]
  exact hW.2.2 _ _ h1

theorem W_act [CharZero K] {W : (Mat × ℤ → K) → Prop} {S : Mat × ℤ → Prop}
    (hinv : ∀ g v, S g → W v → W (witnessAct g v)) {g : Mat} (hS : S (g, 0))
    (hg : IsGL2F3 g) {c : Fin 4 → K} (h : W (mk c)) : W (mk (mv (Mg g) c)) := by
  have := hinv (g, 0) (mk c) hS h
  rwa [act_mk hg] at this

end P3


theorem forall4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ j, P j := by
  intro j; fin_cases j <;> assumption

section P4
variable {K : Type*} [Field K]

theorem v0 (a b c d : K) : ![a, b, c, d] 0 = a := rfl
theorem v1 (a b c d : K) : ![a, b, c, d] 1 = b := rfl
theorem v2 (a b c d : K) : ![a, b, c, d] 2 = c := rfl
theorem v3 (a b c d : K) : ![a, b, c, d] 3 = d := rfl

theorem GLu : IsGL2F3 gu := by show f3MatDet gu ≠ 0; rw [D15.1]; decide
theorem GLw : IsGL2F3 gw := by show f3MatDet gw ≠ 0; rw [D15.2.2]; decide
theorem GLt : IsGL2F3 gt := D15.2.1

theorem irrU [CharZero K] :
    IsIrredOn (fun (c : K) f x => c * f x) witnessAct (fun g => IsGL2F3 g.1) (IsWitnessInd K) := by
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ⟨mk (ej 0), mk_mem _, ?_⟩, ?_⟩
  · rw [← mk_zero]; exact mk_mem _
  · intro x y hx hy
    obtain ⟨c, rfl⟩ := U_iff.mp hx
    obtain ⟨d, rfl⟩ := U_iff.mp hy
    rw [← mk_add]; exact mk_mem _
  · intro a x hx
    obtain ⟨c, rfl⟩ := U_iff.mp hx
    show IsWitnessInd K (fun y => a * mk c y)
    rw [← mk_smul]; exact mk_mem _
  · intro g v hg hv; exact U_act hv hg
  · intro h
    have := congrFun (mk_inj _ _ (h.trans mk_zero.symm)) 0
    simp [ej] at this
  · intro W hW hWU
    by_cases hz : ∀ v, W v → v = 0
    · exact Or.inl hz
    right
    push Not at hz
    obtain ⟨f, hfW, hf0⟩ := hz
    obtain ⟨c, rfl⟩ := U_iff.mp (hWU f hfW)
    have hc : ∃ j, c j ≠ 0 := by
      by_contra hne
      push Not at hne
      apply hf0
      rw [show c = fun _ => (0:K) from funext hne, mk_zero]
    obtain ⟨j, hj⟩ := hc
    have hinv := hW.2
    have h1 : W (mk (mv (Mg (rep j)) c)) := W_act hinv (g := rep j) (D10 j).1 (D10 j).1 hfW
    have hc10 : mv (Mg (rep j)) c 0 ≠ 0 := by rw [mv_rep0]; exact hj
    generalize mv (Mg (rep j)) c = c1 at h1 hc10
    have hu1 := W_act hinv (g := gu) GLu GLu h1
    have hu2 := W_act hinv (g := gu) GLu GLu hu1
    have hy : W (mk ![3 * c1 0, c1 1 + c1 2 + c1 3, c1 1 + c1 2 + c1 3, c1 1 + c1 2 + c1 3]) := by
      refine W_lin hW.1 (W_lin hW.1 h1 hu1 1 1 _ (fun k => rfl)) hu2 1 1 _ ?_
      refine forall4 ?_ ?_ ?_ ?_ <;> simp only [act_u, v0, v1, v2, v3] <;> ring
    have hty := W_act hinv (g := gt) GLt GLt hy
    have he0 : W (mk ![1, 0, 0, 0]) := by
      refine W_one hW.1 (W_lin hW.1 hy hty 1 1 _ (fun k => rfl)) (6 * c1 0)
        (mul_ne_zero (by norm_num) hc10) _ ?_
      refine forall4 ?_ ?_ ?_ ?_ <;> simp only [act_t, v0, v1, v2, v3] <;> ring
    have he0' : W (mk (ej 0)) := by
      rwa [show (ej 0 : Fin 4 → K) = ![1, 0, 0, 0] by funext k; fin_cases k <;> simp [ej]]
    have hej : ∀ i, W (mk (ej i)) := by
      intro i
      have := W_act hinv (g := rinv i) (D10 i).2 (D10 i).2 he0'
      rwa [mv_rinv] at this
    intro h hh
    obtain ⟨d, rfl⟩ := U_iff.mp hh
    have s01 := W_lin hW.1 (hej 0) (hej 1) (d 0) (d 1) _ (fun k => rfl)
    have s23 := W_lin hW.1 (hej 2) (hej 3) (d 2) (d 3) _ (fun k => rfl)
    refine W_lin hW.1 s01 s23 1 1 d ?_
    intro k; fin_cases k <;> simp [ej]

def Vs (s : K) (f : Mat × ℤ → K) : Prop :=
  IsWitnessInd K f ∧ mv Am (co f) = fun j => s * co f j

theorem Vs_mk [CharZero K] {s : K} {f : Mat × ℤ → K} :
    Vs s f ↔ ∃ c, f = mk c ∧ mv Am c = fun j => s * c j := by
  constructor
  · rintro ⟨hf, h⟩
    obtain ⟨c, rfl⟩ := U_iff.mp hf
    rw [co_mk] at h
    exact ⟨c, rfl, h⟩
  · rintro ⟨c, rfl, h⟩
    exact ⟨mk_mem c, by rw [co_mk]; exact h⟩

theorem rows {s : K} {c : Fin 4 → K} (h : mv Am c = fun j => s * c j) :
    c 1 + c 2 + c 3 = s * c 0 ∧ -c 0 - c 2 + c 3 = s * c 1 ∧ -c 0 + c 1 - c 3 = s * c 2 ∧
      -c 0 - c 1 + c 2 = s * c 3 := by
  rw [act_A] at h
  exact ⟨congrFun h 0, congrFun h 1, congrFun h 2, congrFun h 3⟩

theorem irrV [CharZero K] {s : K} (hs : s * s = -3) :
    IsIrredOn (fun (c : K) f x => c * f x) witnessAct (fun g => IsSL2F3 g.1 ∧ g.2 = 0) (Vs s) := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have SLu : (fun g : Mat × ℤ => IsSL2F3 g.1 ∧ g.2 = 0) (gu, 0) := ⟨D15.1, rfl⟩
  have SLw : (fun g : Mat × ℤ => IsSL2F3 g.1 ∧ g.2 = 0) (gw, 0) := ⟨D15.2.2, rfl⟩
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ⟨mk ![-s, 1, 1, 1], Vs_mk.mpr ⟨_, rfl, ?_⟩, ?_⟩, ?_⟩
  · exact Vs_mk.mpr ⟨fun _ => 0, mk_zero.symm, by funext j; simp [mv]⟩
  · intro x y hx hy
    obtain ⟨c, rfl, hc⟩ := Vs_mk.mp hx
    obtain ⟨d, rfl, hd⟩ := Vs_mk.mp hy
    refine Vs_mk.mpr ⟨_, (mk_add c d).symm, ?_⟩
    rw [mv_add, hc, hd]; funext j; ring
  · intro a x hx
    obtain ⟨c, rfl, hc⟩ := Vs_mk.mp hx
    refine Vs_mk.mpr ⟨_, (mk_smul a c).symm, ?_⟩
    rw [mv_smul, hc]; funext j; ring
  · rintro ⟨g, n⟩ v ⟨hg, hn⟩ hv
    simp only at hn hg
    subst hn
    obtain ⟨c, rfl, hc⟩ := Vs_mk.mp hv
    have hgl : IsGL2F3 g := by show f3MatDet g ≠ 0; rw [hg]; decide
    rw [act_mk hgl]
    refine Vs_mk.mpr ⟨_, rfl, ?_⟩
    rw [mv_comm hg, hc, mv_smul]
  · rw [act_A]
    refine funext (forall4 ?_ ?_ ?_ ?_) <;> simp only [v0, v1, v2, v3]
    · linear_combination hs
    · ring
    · ring
    · ring
  · intro h
    have := congrFun (mk_inj _ _ (h.trans mk_zero.symm)) 1
    simp only [v1] at this
    exact one_ne_zero this
  · intro W hW hWU
    by_cases hz : ∀ v, W v → v = 0
    · exact Or.inl hz
    right
    push Not at hz
    obtain ⟨f, hfW, hf0⟩ := hz
    obtain ⟨c, rfl, hc⟩ := Vs_mk.mp (hWU f hfW)
    obtain ⟨R0, R1, R2, R3⟩ := rows hc
    have hinv := hW.2
    have hv12 : W (mk ![-s, 1, 1, 1]) ∨ W (mk ![0, 2, -1 - s, -1 + s]) := by
      by_cases h0 : c 0 = 0
      · right
        have hc1 : c 1 ≠ 0 := by
          intro h1
          apply hf0
          have e2 : c 2 = 0 := by
            have : 2 * c 2 = 0 := by
              linear_combination R0 - R1 + (s - 1) * h0 + (-s - 1) * h1
            simpa using this
          have e3 : c 3 = 0 := by
            have : 2 * c 3 = 0 := by
              linear_combination R0 + R1 + (s + 1) * h0 + (s - 1) * h1
            simpa using this
          rw [show c = fun _ => (0:K) by funext j; fin_cases j <;> simp [h0, h1, e2, e3], mk_zero]
        refine W_one hW.1 hfW (c 1 / 2) (div_ne_zero hc1 two_ne_zero) _ ?_
        refine forall4 ?_ ?_ ?_ ?_ <;> simp only [v0, v1, v2, v3]
        · linear_combination -h0
        · ring
        · linear_combination (-1/2 : K) * R0 + (1/2 : K) * R1 + (1/2 - s/2) * h0
        · linear_combination (-1/2 : K) * R0 - (1/2 : K) * R1 + (-s/2 - 1/2) * h0
      · left
        have hu1 := W_act hinv (g := gu) SLu GLu hfW
        have hu2 := W_act hinv (g := gu) SLu GLu hu1
        have hy : W (mk ![3 * c 0, c 1 + c 2 + c 3, c 1 + c 2 + c 3, c 1 + c 2 + c 3]) := by
          refine W_lin hW.1 (W_lin hW.1 hfW hu1 1 1 _ (fun k => rfl)) hu2 1 1 _ ?_
          refine forall4 ?_ ?_ ?_ ?_ <;> simp only [act_u, v0, v1, v2, v3] <;> ring
        refine W_one hW.1 hy (s * c 0) (mul_ne_zero hs0 h0) _ ?_
        refine forall4 ?_ ?_ ?_ ?_ <;> simp only [v0, v1, v2, v3]
        · linear_combination (-c 0) * hs
        · linear_combination -R0
        · linear_combination -R0
        · linear_combination -R0
    have h12 : W (mk ![-s, 1, 1, 1]) → W (mk ![0, 2, -1 - s, -1 + s]) := by
      intro hv1
      refine W_lin hW.1 (W_act hinv (g := gw) SLw GLw hv1) hv1 s (-1) _ ?_
      refine forall4 ?_ ?_ ?_ ?_ <;> simp only [act_w, v0, v1, v2, v3]
      · ring
      · linear_combination -hs
      · ring
      · ring
    have h21 : W (mk ![0, 2, -1 - s, -1 + s]) → W (mk ![-s, 1, 1, 1]) := by
      intro hv2
      refine W_lin hW.1 (W_act hinv (g := gw) SLw GLw hv2) hv2 (s / 2) (1 / 2) _ ?_
      refine forall4 ?_ ?_ ?_ ?_ <;> simp only [act_w, v0, v1, v2, v3]
      · ring
      · ring
      · linear_combination (-1/2 : K) * hs
      · linear_combination (-1/2 : K) * hs
    have hv1 : W (mk ![-s, 1, 1, 1]) := hv12.elim id h21
    have hv2 : W (mk ![0, 2, -1 - s, -1 + s]) := h12 hv1
    intro h hh
    obtain ⟨e, rfl, he⟩ := Vs_mk.mp hh
    obtain ⟨E0, E1, E2, E3⟩ := rows he
    refine W_lin hW.1 hv1 hv2 (s * e 0 / 3) ((e 1 - s * e 0 / 3) / 2) e ?_
    refine forall4 ?_ ?_ ?_ ?_ <;> simp only [v0, v1, v2, v3]
    · linear_combination (s/3) * E0 + (1/3 : K) * E1 + (1/3 : K) * E2 + (1/3 : K) * E3
    · ring
    · linear_combination (-s/6 - 1/2) * E0 + (1/3 : K) * E1 + (-1/6 : K) * E2 + (-1/6 : K) * E3
    · linear_combination (s/6 - 1/2) * E0 + (-1/3 : K) * E1 + (1/6 : K) * E2 + (1/6 : K) * E3

theorem decompV [CharZero K] {s : K} (hs : s * s = -3) (f : Mat × ℤ → K)
    (hf : IsWitnessInd K f) : ∃ fp fm, Vs s fp ∧ Vs (-s) fm ∧ f = fp + fm ∧
      ∀ gp gm, Vs s gp → Vs (-s) gm → f = gp + gm → gp = fp ∧ gm = fm := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have key : s⁻¹ * (-3) = s := by rw [← hs, ← mul_assoc, inv_mul_cancel₀ hs0, one_mul]
  have hsinv : s * s⁻¹ = 1 := mul_inv_cancel₀ hs0
  have hinv2 : s⁻¹ * s = 1 := inv_mul_cancel₀ hs0
  obtain ⟨c, rfl⟩ := U_iff.mp hf
  refine ⟨mk (fun j => (1/2 : K) * c j + (s⁻¹ / 2) * mv Am c j),
    mk (fun j => (1/2 : K) * c j + (-(s⁻¹ / 2)) * mv Am c j), ?_, ?_, ?_, ?_⟩
  · refine Vs_mk.mpr ⟨_, rfl, ?_⟩
    rw [mv_lin, mv_AA]; funext j
    linear_combination (c j / 2) * key - (mv Am c j / 2) * hsinv
  · refine Vs_mk.mpr ⟨_, rfl, ?_⟩
    rw [mv_lin, mv_AA]; funext j
    linear_combination (-(c j) / 2) * key - (mv Am c j / 2) * hsinv
  · rw [← mk_add]; congr 1; funext j; ring
  · intro gp gm hgp hgm heq
    obtain ⟨a, rfl, ha⟩ := Vs_mk.mp hgp
    obtain ⟨b, rfl, hb⟩ := Vs_mk.mp hgm
    rw [← mk_add] at heq
    have hc := mk_inj _ _ heq
    subst hc
    rw [mv_add, ha, hb]
    constructor
    · congr 1; funext j
      linear_combination (-(a j) / 2 + b j / 2) * hinv2
    · congr 1; funext j
      linear_combination (a j / 2 - b j / 2) * hinv2

theorem nonisoV [CharZero K] {s : K} (hs : s * s = -3) :
    ¬ ∃ Φ : (Mat × ℤ → K) → (Mat × ℤ → K),
      (∀ f₁ f₂, Vs s f₁ → Vs s f₂ → Φ (f₁ + f₂) = Φ f₁ + Φ f₂) ∧
      (∀ c f, Vs s f → Φ (fun x => c * f x) = fun x => c * Φ f x) ∧
      (∀ f, Vs s f → Vs (-s) (Φ f)) ∧
      (∀ f, Vs s f → Φ f = 0 → f = 0) ∧
      (∀ g f, IsSL2F3 g.1 → g.2 = 0 → Vs s f →
        Φ (witnessAct g f) = witnessAct g (Φ f)) := by
  rintro ⟨Φ, -, hsm, hmap, hinj, hcomm⟩
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hv2 : Vs s (mk ![0, 2, -1 - s, -1 + s]) := by
    refine Vs_mk.mpr ⟨_, rfl, ?_⟩
    rw [act_A]
    refine funext (forall4 ?_ ?_ ?_ ?_) <;> simp only [v0, v1, v2, v3]
    · ring
    · ring
    · linear_combination hs
    · linear_combination -hs
  have hu : witnessAct (gu, 0) (mk ![0, 2, -1 - s, -1 + s]) =
      fun x => ((-1 - s) / 2) * mk ![0, 2, -1 - s, -1 + s] x := by
    rw [act_mk GLu, ← mk_smul]; congr 1; rw [act_u]
    refine funext (forall4 ?_ ?_ ?_ ?_) <;> simp only [v0, v1, v2, v3]
    · ring
    · ring
    · linear_combination (-1/2 : K) * hs
    · linear_combination (1/2 : K) * hs
  have h1 := hcomm (gu, 0) _ D15.1 rfl hv2
  rw [hu, hsm _ _ hv2] at h1
  obtain ⟨d, hd, hdA⟩ := Vs_mk.mp (hmap _ hv2)
  rw [hd, act_mk GLu, ← mk_smul, act_u] at h1
  have h2 := mk_inj _ _ h1
  have E0 := congrFun h2 0
  have E1 := congrFun h2 1
  have E2 := congrFun h2 2
  simp only [v0, v1, v2] at E0 E1 E2
  obtain ⟨-, R1, -, -⟩ := rows hdA
  have h3s : (3 + s) ≠ 0 := by
    intro h
    have : s = -3 := by linear_combination h
    rw [this] at hs; norm_num at hs
  have hd0 : d 0 = 0 := by
    have : (3 + s) * d 0 = 0 := by linear_combination (-2 : K) * E0
    exact (mul_eq_zero.mp this).resolve_left h3s
  have hd1 : d 1 = 0 := by
    have : (2 * s) * d 1 = 0 := by
      linear_combination R1 + hd0 - E1 + E2 + ((-1 - s) / 2) * E1 - (d 1 / 4) * hs
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero two_ne_zero hs0)
  have hd2 : d 2 = 0 := by rw [← E1, hd1, mul_zero]
  have hd3 : d 3 = 0 := by rw [← E2, hd2, mul_zero]
  have hz : Φ (mk ![0, 2, -1 - s, -1 + s]) = 0 := by
    rw [hd, show d = fun _ => (0:K) by funext j; fin_cases j <;> simp [hd0, hd1, hd2, hd3], mk_zero]
  have := congrFun (mk_inj _ _ ((hinj _ hv2 hz).trans mk_zero.symm)) 1
  simp only [v1] at this
  exact two_ne_zero this

end P4


def modOf {K V : Type*} [Field K] [AddCommGroup V] (smul : K → V → V)
    (h : IsVectorSpace smul) : Module K V where
  smul := smul
  one_smul := h.2.2.2
  mul_smul := h.2.2.1
  smul_zero a := by
    show smul a 0 = 0
    have h0 := h.1 a 0 0
    rw [add_zero] at h0
    calc smul a 0 = smul a 0 + smul a 0 - smul a 0 := by abel
      _ = smul a 0 - smul a 0 := by rw [← h0]
      _ = 0 := sub_self _
  smul_add := h.1
  add_smul := h.2.1
  zero_smul x := by
    show smul 0 x = 0
    have h0 := h.2.1 0 0 x
    rw [add_zero] at h0
    calc smul 0 x = smul 0 x + smul 0 x - smul 0 x := by abel
      _ = smul 0 x - smul 0 x := by rw [← h0]
      _ = 0 := sub_self _

theorem p3b {K : Type*} [Field K]
      (_hchar0 : ∀ m : ℕ, ((m + 1 : ℕ) : K) ≠ 0)
      {s : K} (_hs : s * s = -3) :
      (zpow2 (K := K) 1 = 2 ∧ ∀ n : ℕ, n ≠ 0 → zpow2 (K := K) n ≠ 1 ∧ zpow2 (K := K) n ≠ -1) ∧
      IsIrredOn (fun (c : K) f x => c * f x) witnessAct (fun g => IsGL2F3 g.1) (IsWitnessInd K) ∧
      ∃ Vp Vm : ((Fin 3 × Fin 3 × Fin 3 × Fin 3) × ℤ → K) → Prop,
        IsIrredOn (fun (c : K) f x => c * f x) witnessAct (fun g => IsSL2F3 g.1 ∧ g.2 = 0) Vp ∧
        IsIrredOn (fun (c : K) f x => c * f x) witnessAct (fun g => IsSL2F3 g.1 ∧ g.2 = 0) Vm ∧
        (∀ f, Vp f → IsWitnessInd K f) ∧
        (∀ f, Vm f → IsWitnessInd K f) ∧
        (∀ f, IsWitnessInd K f → ∃ fp fm, Vp fp ∧ Vm fm ∧ f = fp + fm ∧
          ∀ gp gm, Vp gp → Vm gm → f = gp + gm → gp = fp ∧ gm = fm) ∧
        (¬ ∃ Φ : ((Fin 3 × Fin 3 × Fin 3 × Fin 3) × ℤ → K) →
              ((Fin 3 × Fin 3 × Fin 3 × Fin 3) × ℤ → K),
          (∀ f₁ f₂, Vp f₁ → Vp f₂ → Φ (f₁ + f₂) = Φ f₁ + Φ f₂) ∧
          (∀ c f, Vp f → Φ (fun x => c * f x) = fun x => c * Φ f x) ∧
          (∀ f, Vp f → Vm (Φ f)) ∧
          (∀ f, Vp f → Φ f = 0 → f = 0) ∧
          (∀ g f, IsSL2F3 g.1 → g.2 = 0 → Vp f →
            Φ (witnessAct g f) = witnessAct g (Φ f))) := by
  have : CharZero K := charZero_of_inj_zero (fun n hn => by
    by_contra h
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
    exact _hchar0 m hn)
  have hs' : (-s) * (-s) = -3 := by rw [neg_mul_neg]; exact _hs
  refine ⟨⟨?_, ?_⟩, irrU, Vs s, Vs (-s), irrV _hs, irrV hs', fun f hf => hf.1, fun f hf => hf.1,
    fun f hf => decompV _hs f hf, nonisoV _hs⟩
  · rw [zpow2_eq, zpow_one]
  · intro n hn
    rw [zpow2_eq, zpow_natCast]
    constructor
    · intro h
      have h' : ((2 ^ n : ℕ) : K) = ((1 : ℕ) : K) := by push_cast; exact h
      rw [Nat.cast_inj] at h'
      exact absurd h' (ne_of_gt (Nat.one_lt_two_pow hn))
    · intro h
      have h' : ((2 ^ n + 1 : ℕ) : K) = 0 := by push_cast; rw [h]; ring
      rw [Nat.cast_eq_zero] at h'
      exact absurd h' (Nat.succ_ne_zero _)

end OMA.P_mo_294202

theorem OMA.solution : type_of% @OMA.S_mo_294202.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1a
    intro G K V _ _ _ smul hvs ρ hrep N hN χ hχ h2 hquad htriv g₀ hg₀ T hTlin hTinv hTint hne
    let _ := OMA.P_mo_294202.modOf smul hvs
    have Tadd : ∀ x y, T (x + y) = T x + T y := hTlin.1
    have Tsm : ∀ (a : K) x, T (a • x) = a • T x := hTlin.2
    have T0 : T 0 = 0 := map_zero (AddMonoidHom.mk' T Tadd)
    have Tsub : ∀ x y, T (x - y) = T x - T y := map_sub (AddMonoidHom.mk' T Tadd)
    have ρadd : ∀ g x y, ρ g (x + y) = ρ g x + ρ g y := fun g => (hrep.1 g).1
    have ρ0 : ∀ g, ρ g 0 = 0 := fun g => map_zero (AddMonoidHom.mk' (ρ g) (ρadd g))
    have ρneg : ∀ g x, ρ g (-x) = -ρ g x := fun g => map_neg (AddMonoidHom.mk' (ρ g) (ρadd g))
    have hint : ∀ g v, T (ρ g v) = χ g • ρ g (T v) := hTint
    have hone : ∀ x : V, (1:K) • x = x := fun x => one_smul K x
    have ρinj : ∀ g v, ρ g v = 0 → v = 0 := by
      intro g v h
      have e := hrep.2.2 g⁻¹ g v
      rw [inv_mul_cancel, hrep.2.1, h, ρ0] at e
      exact e
    have sw1 : ∀ v, T v = v → T (ρ g₀ v) = -ρ g₀ v := by
      intro v hv; rw [hint, hv, hg₀, neg_one_smul]
    have sw2 : ∀ v, T v = -v → T (ρ g₀ v) = ρ g₀ v := by
      intro v hv; rw [hint, hv, hg₀, ρneg, neg_one_smul, neg_neg]
    have two : ∀ x : V, (2:K)⁻¹ • (x + x) = x := by
      intro x; rw [← two_smul K x, smul_smul, inv_mul_cancel₀ h2, one_smul]
    have dec : ∀ v, v = (2:K)⁻¹ • (v + T v) + (2:K)⁻¹ • (v - T v) := by
      intro v; rw [← smul_add, show v + T v + (v - T v) = v + v by abel, two]
    have hp : ∀ v, T ((2:K)⁻¹ • (v + T v)) = (2:K)⁻¹ • (v + T v) := by
      intro v; rw [Tsm, Tadd, hTinv, add_comm]
    have hm : ∀ v, T ((2:K)⁻¹ • (v - T v)) = -((2:K)⁻¹ • (v - T v)) := by
      intro v; rw [Tsm, Tsub, hTinv, ← smul_neg, neg_sub]
    have hpm : (∃ v, T v = v ∧ v ≠ 0) ∧ (∃ v, T v = -v ∧ v ≠ 0) := by
      obtain ⟨v, hv⟩ := hne
      by_cases hvp : (2:K)⁻¹ • (v + T v) = 0
      · have hvm : (2:K)⁻¹ • (v - T v) ≠ 0 := by
          intro h; apply hv; rw [dec v, hvp, h, add_zero]
        exact ⟨⟨_, sw2 _ (hm v), fun h => hvm (ρinj _ _ h)⟩, ⟨_, hm v, hvm⟩⟩
      · exact ⟨⟨_, hp v, hvp⟩, ⟨_, sw1 _ (hp v), fun h => hvp (ρinj _ _ h)⟩⟩
    intro Vp Vm
    refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_, ?_⟩, ?_⟩, hpm.1, hpm.2, sw1, sw2, ?_⟩
    · show T 0 = 0; exact T0
    · intro x y hx hy
      show T (x + y) = x + y
      rw [Tadd, show T x = x from hx, show T y = y from hy]
    · intro a x hx
      show T (a • x) = a • x
      rw [Tsm, show T x = x from hx]
    · intro g v hg hv
      show T (ρ g v) = ρ g v
      rw [hint, show T v = v from hv, htriv g hg, hone]
    · show T 0 = -0; rw [T0, neg_zero]
    · intro x y hx hy
      show T (x + y) = -(x + y)
      rw [Tadd, show T x = -x from hx, show T y = -y from hy, neg_add]
    · intro a x hx
      show T (a • x) = -(a • x)
      rw [Tsm, show T x = -x from hx, smul_neg]
    · intro g v hg hv
      show T (ρ g v) = -ρ g v
      rw [hint, show T v = -v from hv, htriv g hg, hone, ρneg]
    · intro v
      refine ⟨_, _, hp v, hm v, dec v, ?_⟩
      intro wp wm hwp hwm hv
      have hwp' : T wp = wp := hwp
      have hwm' : T wm = -wm := hwm
      subst hv
      have e1 : wp + wm + T (wp + wm) = wp + wp := by rw [Tadd, hwp', hwm']; abel
      have e2 : wp + wm - T (wp + wm) = wm + wm := by rw [Tadd, hwp', hwm']; abel
      rw [e1, e2, two, two]
      exact ⟨rfl, rfl⟩
  · -- Part 1b
    intro G K V _ _ _ smul hvs ρ hrep N hN χ hχ hquad htriv V₁ V₂ hV₁ hV₂ hswap hdecomp
    let _ := OMA.P_mo_294202.modOf smul hvs
    choose p1 p2 hp1 hp2 hpsum huniq using hdecomp
    have ρadd : ∀ g x y, ρ g (x + y) = ρ g x + ρ g y := fun g => (hrep.1 g).1
    have ρsub : ∀ g x y, ρ g (x - y) = ρ g x - ρ g y :=
      fun g => map_sub (AddMonoidHom.mk' (ρ g) (ρadd g))
    have ρneg : ∀ g x, ρ g (-x) = -ρ g x := fun g => map_neg (AddMonoidHom.mk' (ρ g) (ρadd g))
    have hone : ∀ x : V, (1:K) • x = x := fun x => one_smul K x
    have deq : ∀ v w1 w2, V₁ w1 → V₂ w2 → v = w1 + w2 → p1 v = w1 ∧ p2 v = w2 := by
      intro v w1 w2 h1 h2 hv
      obtain ⟨a, b⟩ := huniq v w1 w2 h1 h2 hv
      exact ⟨a.symm, b.symm⟩
    have V1add : ∀ x y, V₁ x → V₁ y → V₁ (x + y) := hV₁.1.2.1
    have V2add : ∀ x y, V₂ x → V₂ y → V₂ (x + y) := hV₂.1.2.1
    have V1sm : ∀ (a : K) x, V₁ x → V₁ (a • x) := hV₁.1.2.2
    have V2sm : ∀ (a : K) x, V₂ x → V₂ (a • x) := hV₂.1.2.2
    have V1zero : V₁ 0 := hV₁.1.1
    have V2zero : V₂ 0 := hV₂.1.1
    have V2neg : ∀ x, V₂ x → V₂ (-x) := by
      intro x hx; rw [← neg_one_smul K x]; exact V2sm _ _ hx
    refine ⟨fun v => p1 v - p2 v, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · intro x y
      obtain ⟨a, b⟩ := deq (x + y) (p1 x + p1 y) (p2 x + p2 y) (V1add _ _ (hp1 x) (hp1 y))
        (V2add _ _ (hp2 x) (hp2 y)) (by rw [show x + y = (p1 x + p2 x) + (p1 y + p2 y) by rw [← hpsum x, ← hpsum y]]; abel)
      show p1 (x + y) - p2 (x + y) = (p1 x - p2 x) + (p1 y - p2 y)
      rw [a, b]; abel
    · intro a x
      obtain ⟨e1, e2⟩ := deq (a • x) (a • p1 x) (a • p2 x) (V1sm _ _ (hp1 x)) (V2sm _ _ (hp2 x))
        (by rw [← smul_add, ← hpsum x])
      show p1 (a • x) - p2 (a • x) = a • (p1 x - p2 x)
      rw [e1, e2, smul_sub]
    · intro v
      obtain ⟨e1, e2⟩ := deq (p1 v - p2 v) (p1 v) (-p2 v) (hp1 v) (V2neg _ (hp2 v))
        (sub_eq_add_neg _ _)
      show p1 (p1 v - p2 v) - p2 (p1 v - p2 v) = v
      rw [e1, e2, sub_neg_eq_add, ← hpsum v]
    · intro v hv
      obtain ⟨e1, e2⟩ := deq v v 0 hv V2zero (add_zero v).symm
      show p1 v - p2 v = v
      rw [e1, e2, sub_zero]
    · intro v hv
      obtain ⟨e1, e2⟩ := deq v 0 v V1zero hv (zero_add v).symm
      show p1 v - p2 v = -v
      rw [e1, e2, zero_sub]
    · intro g v
      have hsplit : ρ g v = ρ g (p1 v) + ρ g (p2 v) := by rw [← ρadd, ← hpsum v]
      show p1 (ρ g v) - p2 (ρ g v) = χ g • ρ g (p1 v - p2 v)
      rcases hquad g with h | h
      · obtain ⟨k1, k2⟩ := (hswap g).1 h
        obtain ⟨e1, e2⟩ := deq _ _ _ (k1 _ (hp1 v)) (k2 _ (hp2 v)) hsplit
        rw [e1, e2, h, hone, ρsub]
      · obtain ⟨k1, k2⟩ := (hswap g).2 h
        obtain ⟨e1, e2⟩ := deq (ρ g v) _ _ (k2 _ (hp2 v)) (k1 _ (hp1 v)) (by rw [hsplit, add_comm])
        rw [e1, e2, h, neg_one_smul, ρsub, neg_sub]
  · -- Part 1c
    intro G K V _ _ _ smul hvs ρ hrep N μ hμ htriv
    have key : ∀ W : V → Prop, IsSubrep smul ρ (fun _ => True) W ↔
        IsSubrep smul (twistRep smul μ ρ) (fun _ => True) W := by
      intro W
      constructor
      · rintro ⟨hW, h⟩
        refine ⟨hW, fun g v _ hv => ?_⟩
        exact hW.2.2 _ _ (h g v trivial hv)
      · rintro ⟨hW, h⟩
        refine ⟨hW, fun g v _ hv => ?_⟩
        have := hW.2.2 (μ g)⁻¹ _ (h g v trivial hv)
        simp only [twistRep] at this
        rwa [← hvs.2.2.1, inv_mul_cancel₀ (hμ.1 g), hvs.2.2.2] at this
    refine ⟨⟨fun g => ⟨fun x y => ?_, fun a x => ?_⟩, ?_, ?_⟩, ?_, ?_⟩
    · show smul (μ g) (ρ g (x + y)) = smul (μ g) (ρ g x) + smul (μ g) (ρ g y)
      rw [(hrep.1 g).1]; exact hvs.1 _ _ _
    · show smul (μ g) (ρ g (smul a x)) = smul a (smul (μ g) (ρ g x))
      rw [(hrep.1 g).2, ← hvs.2.2.1, ← hvs.2.2.1, mul_comm]
    · intro v
      show smul (μ 1) (ρ 1 v) = v
      rw [hμ.2.1, hrep.2.1, hvs.2.2.2]
    · intro g h v
      show smul (μ (g * h)) (ρ (g * h) v) = smul (μ g) (ρ g (smul (μ h) (ρ h v)))
      rw [hμ.2.2, hrep.2.2, (hrep.1 g).2, hvs.2.2.1]
    · intro n v hn
      show smul (μ n) (ρ n v) = ρ n v
      rw [htriv n hn, hvs.2.2.2]
    · intro U
      simp only [IsIrredOn, key]
  · -- Part 2a
    intro G K _ _ B θ χ hχ
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro f hf b g hb
      show χ (b * g) * f (b * g) = χ b * θ b * (χ g * f g)
      rw [hf b g hb, hχ.2.2]; ring
    · intro f hf b g hb
      show (χ (b * g))⁻¹ * f (b * g) = θ b * ((χ g)⁻¹ * f g)
      rw [hf b g hb, hχ.2.2, mul_inv]
      rw [show (χ b)⁻¹ * (χ g)⁻¹ * (χ b * θ b * f g) = ((χ b)⁻¹ * χ b) * θ b * ((χ g)⁻¹ * f g) by ring,
        inv_mul_cancel₀ (hχ.1 b), one_mul]
    · intro f; funext x
      show (χ x)⁻¹ * (χ x * f x) = f x
      rw [← mul_assoc, inv_mul_cancel₀ (hχ.1 x), one_mul]
    · intro f; funext x
      show χ x * ((χ x)⁻¹ * f x) = f x
      rw [← mul_assoc, mul_inv_cancel₀ (hχ.1 x), one_mul]
    · intro g f; funext x
      show χ x * (χ g * f (x * g)) = χ (x * g) * f (x * g)
      rw [hχ.2.2]; ring
  · -- Part 2b
    intro F K _ _ χ₁ χ₂ η hηmul hηsq
    have detmul : ∀ A B : F × F × F × F, mat2Det (mat2Mul A B) = mat2Det A * mat2Det B := by
      rintro ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩
      simp only [mat2Det, mat2Mul]; ring
    refine ⟨?_, ?_, ?_⟩
    · intro f hf a b d ha hd g hg
      show η (mat2Det (mat2Mul (a, b, 0, d) g)) * f (mat2Mul (a, b, 0, d) g) =
        η a * χ₁ a * (η d * χ₂ d) * (η (mat2Det g) * f g)
      have hdet : mat2Det ((a, b, 0, d) : F × F × F × F) = a * d := by simp [mat2Det]
      rw [hf a b d ha hd g hg, detmul, hdet, hηmul _ _ (mul_ne_zero ha hd) hg, hηmul a d ha hd]
      ring
    · intro g f x hx hg
      show η (mat2Det x) * (η (mat2Det g) * f (mat2Mul x g)) =
        η (mat2Det (mat2Mul x g)) * f (mat2Mul x g)
      rw [detmul, hηmul _ _ hx hg]; ring
    · constructor
      · intro h a ha; exact (h a ha).1.symm
      · intro h a ha
        refine ⟨(h a ha).symm, ?_⟩
        rw [h a ha, ← mul_assoc, hηsq a ha, one_mul]
  · -- Part 2c
    intro G K _ _ B N θ χ hχ htriv U W hU hW hWU hUind
    have img : ∀ X : (G → K) → Prop,
        IsSubrep (fun (c : K) f x => c * f x) rightReg (fun _ => True) X →
        IsSubrep (fun (c : K) f x => c * f x) rightReg (fun _ => True)
          (fun h => ∃ f, X f ∧ (fun x => χ x * f x) = h) := by
      intro X hX
      refine ⟨⟨⟨0, hX.1.1, by funext x; simp⟩, ?_, ?_⟩, ?_⟩
      · rintro h1 h2 ⟨f1, hf1, rfl⟩ ⟨f2, hf2, rfl⟩
        refine ⟨f1 + f2, hX.1.2.1 _ _ hf1 hf2, ?_⟩
        funext x; simp [mul_add]
      · rintro a h ⟨f, hf, rfl⟩
        refine ⟨fun x => a * f x, hX.1.2.2 a f hf, ?_⟩
        funext x; show χ x * (a * f x) = a * (χ x * f x); ring
      · rintro g h - ⟨f, hf, rfl⟩
        refine ⟨fun x => χ g * rightReg g f x, hX.1.2.2 _ _ (hX.2 g f trivial hf), ?_⟩
        funext x
        show χ x * (χ g * f (x * g)) = χ (x * g) * f (x * g)
        rw [hχ.2.2]; ring
    refine ⟨img U hU, img W hW, ?_, ?_, ?_⟩
    · rintro h ⟨f, hf, rfl⟩; exact ⟨f, hWU f hf, rfl⟩
    · rintro h ⟨f, hf, rfl⟩ b g hb
      show χ (b * g) * f (b * g) = χ b * θ b * (χ g * f g)
      rw [hUind f hf b g hb, hχ.2.2]; ring
    · intro n f hn; funext x
      show χ x * f (x * n) = χ (x * n) * f (x * n)
      rw [hχ.2.2, htriv n hn, mul_one]
  · -- Part 3a
    constructor
    · intro x y hx hy
      show f3MatDet (f3Comm x y) = 1
      simp only [f3Comm, OMA.P_mo_294202.f3detmul, OMA.P_mo_294202.f3detinv]
      exact OMA.P_mo_294202.D13 _ _ hx hy
    · intro g hg
      obtain ⟨p, q, r, t⟩ := g
      obtain ⟨c, hc, h1, h2, h3⟩ := OMA.P_mo_294202.D12 p q r t hg
      refine ⟨[c], ?_, h3⟩
      intro z hz
      rw [List.mem_singleton] at hz
      subst hz
      exact ⟨h1, h2⟩
  · -- Part 3b
    intro K _ hchar0 s hs
    exact OMA.P_mo_294202.p3b hchar0 hs
