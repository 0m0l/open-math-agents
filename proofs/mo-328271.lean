import OMAStatements.S_mo_328271
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NthRewrite

-- Credit: @pankajarm

open OMA.S_mo_328271

namespace OMA.P_mo_328271

variable {K : Type*} [Field K] {m n d : ℕ}

@[simp] theorem unpack_pack (hd : 0 < d) {k : ℕ} (x : Fin k → Fin d → K) :
    unpackBlock (packBlock hd x) = x := by
  funext b r
  simp only [unpackBlock, packBlock]
  have hdiv : (b.val * d + r.val) / d = b.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt r.isLt, zero_add]
  have hmod : (b.val * d + r.val) % d = r.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
  congr 1 <;> exact Fin.ext (by assumption)

@[simp] theorem pack_unpack (hd : 0 < d) {k : ℕ} (x : Fin (k*d) → K) :
    packBlock hd (unpackBlock x) = x := by
  funext i
  exact congrArg x (Fin.ext (Nat.div_add_mod' _ _))

abbrev V (K : Type*) (d : ℕ) := Fin d → K
abbrev B (K : Type*) (d k : ℕ) := Fin k → V K d

def liftBlock (hd : 0 < d) {k : ℕ} (f : V K (k*d) →ₗ[K] V K (k*d)) :
    B K d k →ₗ[K] B K d k where
  toFun x := unpackBlock (f (packBlock hd x))
  map_add' x y := by
    change unpackBlock (f (packBlock hd x + packBlock hd y)) = _
    rw [map_add]
    rfl
  map_smul' c x := by
    change unpackBlock (f (c • packBlock hd x)) = _
    rw [map_smul]
    rfl

theorem fixed_zero {X : Type*} [Zero X] (T f : X → X)
    (comm : ∀ x, f (T x) = T (f x)) (kill : ∀ x, T x = 0 → f x = 0)
    (q : ℕ) (x : X) (hx : T^[q] x = 0) (hf : f x = x) : x = 0 := by
  induction q generalizing x with
  | zero => exact hx
  | succ q ih =>
    rw [Function.iterate_succ_apply] at hx
    exact hf ▸ kill x (ih (T x) hx (by rw [comm, hf]))

@[simp] theorem jordan_zero : jordanShift (0 : V K d) = 0 := by
  funext r
  simp only [jordanShift]
  split <;> rfl

theorem jordan_iter_zero (x : V K d) : jordanShift^[d] x = 0 := by
  have h : ∀ q (r : Fin d), d ≤ (r : ℕ) + q → jordanShift^[q] x r = 0 := by
    intro q
    induction q with
    | zero => intro r hr; omega
    | succ q ih =>
      intro r hr
      rw [Function.iterate_succ_apply', jordanShift]
      split
      · apply ih; change d ≤ (r.val + 1) + q; omega
      · rfl
  exact funext fun r => h d r (by omega)

theorem jordan_idem (hd : 0 < d) (A : V K d →ₗ[K] V K d)
    (hc : ∀ x, A (jordanShift x) = jordanShift (A x))
    (hi : ∀ x, A (A x) = A x) : A = 0 ∨ A = LinearMap.id := by
  classical
  let z : Fin d := ⟨0, hd⟩
  let e : V K d := Pi.single z 1
  have hker : ∀ x : V K d, jordanShift x = 0 → x = x z • e := by
    intro x hx
    funext r
    by_cases hr : r = z
    · subst r; simp [e]
    · have hp : 0 < r.val := by
        by_contra! h
        exact hr (Fin.ext (by simpa [z] using h))
      have he := congrFun hx (⟨r.val - 1, by omega⟩ : Fin d)
      have heq : (⟨r.val - 1 + 1, by omega⟩ : Fin d) = r := Fin.ext (by change r.val - 1 + 1 = r.val; omega)
      simpa [jordanShift, show r.val - 1 + 1 < d by omega, heq, e, Pi.single_eq_of_ne hr] using he
  have he : jordanShift e = 0 := by
    funext r
    simp only [jordanShift]
    split
    · apply Pi.single_eq_of_ne
      intro h
      have := congrArg Fin.val h
      simp [z] at this
    · rfl
  have hA := hker (A e) (by rw [← hc, he, map_zero])
  let a := A e z
  have ha : a * a = a := by
    have hh := hi e
    nth_rewrite 1 [hA] at hh
    rw [map_smul] at hh
    exact congrFun hh z
  have ha' : a = 0 ∨ a = 1 := by
    rcases mul_eq_zero.mp (show a * (a - 1) = 0 by rw [mul_sub, ha, mul_one, sub_self]) with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  rcases ha' with ha' | ha'
  · left
    apply LinearMap.ext
    intro x
    have hk : ∀ y, jordanShift y = 0 → A y = 0 := by
      intro y hy
      rw [hker y hy, map_smul, hA]
      change y z • (a • e) = 0
      simp [ha']
    exact fixed_zero jordanShift A hc hk d (A x) (jordan_iter_zero _) (hi x)
  · right
    apply LinearMap.ext
    intro x
    let f : V K d → V K d := fun y => y - A y
    have hf : ∀ y, f (jordanShift y) = jordanShift (f y) := by
      intro y
      funext i
      simp only [f, hc, jordanShift, Pi.sub_apply]
      split <;> simp
    have hk : ∀ y, jordanShift y = 0 → f y = 0 := by
      intro y hy
      have hAe : A e = e := by
        rw [hA]
        change a • e = e
        simp [ha']
      change y - A y = 0
      nth_rw 1 2 [hker y hy]
      rw [map_smul, hAe, sub_self]
    have hz := fixed_zero jordanShift f hf hk d (f x) (jordan_iter_zero _) (by
      simp [f, hi])
    exact (sub_eq_zero.mp hz).symm

theorem dims {C D : TruncComplex K m n} {f : ComplexHom C D} {g : ComplexHom D C}
    (h : IsComplexIso f g) (i : Fin n) : C.dim i = D.dim i := by
  let e : V K (C.dim i) ≃ₗ[K] V K (D.dim i) :=
    { toFun := f.map i, invFun := g.map i, left_inv := h.1 i, right_inv := h.2 i
      map_add' := f.map_add i, map_smul' := f.map_smul i }
  simpa [V, Module.finrank_pi] using e.finrank_eq

def lin {C D : TruncComplex K m n} (f : ComplexHom C D) (i : Fin n) :
    V K (C.dim i) →ₗ[K] V K (D.dim i) :=
  ⟨⟨f.map i, f.map_add i⟩, f.map_smul i⟩

def col {k : ℕ} (f : B K d k →ₗ[K] B K d k) (i j : Fin k) :
    V K d →ₗ[K] V K d :=
  (LinearMap.proj i).comp (f.comp (LinearMap.single K (fun _ => V K d) j))

variable {k : ℕ}

abbrev S (i : Fin k) (x : V K d) : B K d k := Pi.single i x

theorem socle2 (f : B K d 2 →ₗ[K] B K d 2)
    (h : ∀ x, f (tBlock2 x) = tBlock2 (f x)) (x : V K d) :
    f (S 1 x) = S 1 (f (S 0 x) 0) := by
  convert h (S 0 x) using 1 <;> congr 1 <;> ext i r <;> fin_cases i <;>
    simp [tBlock2, S, Pi.single_apply]

theorem vanish2 (f : B K d 2 →ₗ[K] B K d 2)
    (h : ∀ x, f (tBlock2 x) = tBlock2 (f x)) (hi : ∀ x, f (f x) = f x)
    (hz : ∀ x, f (S 0 x) 0 = 0) : f = 0 := by
  apply LinearMap.ext
  intro x
  apply fixed_zero tBlock2 f h _ 2 (f x) _ (hi x)
  · intro y hy
    have hh : y 0 = 0 := congrFun hy (1 : Fin 2)
    rw [show y = S 1 (y 1) by
      funext i; fin_cases i <;> simp [S, Pi.single_apply, hh]]
    simp [socle2 f h, hz, S]
  · funext i
    fin_cases i <;> rfl

set_option maxHeartbeats 1200000 in
theorem band_data (a c : B K d 2 →ₗ[K] B K d 2) (b : B K d 6 →ₗ[K] B K d 6)
    (ha : ∀ x, a (tBlock2 x) = tBlock2 (a x))
    (hb : ∀ x, b (tBlock6 x) = tBlock6 (b x))
    (hc : ∀ x, c (tBlock2 x) = tBlock2 (c x))
    (hg : ∀ x, a (diffGBlock x) = diffGBlock (b x))
    (hf : ∀ x, b (diffFBlock x) = diffFBlock (c x)) :
    (∀ x, col a 0 0 (jordanShift x) = jordanShift (col a 0 0 x)) ∧
    ((∀ x, col a 0 0 x = 0) → (∀ x, b (b x) = b x) →
      (∀ x, c (c x) = c x) → b = 0 ∧ c = 0) := by
  have ts0 (x : V K d) : tBlock6 (S 0 x) = S 1 x := by
    funext i; fin_cases i <;> simp [tBlock6, S, Pi.single_apply]
  have ts1 (x : V K d) : tBlock6 (S 1 x) = S 3 x := by
    funext i; fin_cases i <;> simp [tBlock6, S, Pi.single_apply]
  have ts2 (x : V K d) : tBlock6 (S 2 x) = S 4 x := by
    funext i; fin_cases i <;> simp [tBlock6, S, Pi.single_apply]
  have ts3 (x : V K d) : tBlock6 (S 3 x) = S 5 x := by
    funext i; fin_cases i <;> simp [tBlock6, S, Pi.single_apply]
  have ts4 (x : V K d) : tBlock6 (S 4 x) = 0 := by
    funext i; fin_cases i <;> simp [tBlock6, S, Pi.single_apply]
  have bs3 (x : V K d) : b (S 3 x) = tBlock6 (tBlock6 (b (S 0 x))) := by
    rw [← ts1, hb, ← ts0, hb]
  have bs4 (x : V K d) : b (S 4 x) = tBlock6 (b (S 2 x)) := by rw [← ts2, hb]
  have bs5 (x : V K d) : b (S 5 x) = tBlock6 (tBlock6 (tBlock6 (b (S 0 x)))) := by
    rw [← ts3, hb, bs3]
  have bz (x : V K d) : b (S 2 x) 0 = 0 ∧ b (S 2 x) 1 = 0 := by
    have h := hb (S 4 x)
    rw [ts4, map_zero, bs4] at h
    exact ⟨(congrFun h (3 : Fin 6)).symm, (congrFun h (5 : Fin 6)).symm⟩
  have eqF (x : V K d) : b (S 3 x) + b (S 4 x) = diffFBlock (c (S 0 x)) := by
    rw [← map_add, ← hf]
    congr 1
    funext i
    fin_cases i <;> simp [diffFBlock, S, Pi.single_apply]
  have eqB (x : V K d) : b (S 0 x) 0 = c (S 0 x) 0 := by
    have h := congrFun (eqF x) (3 : Fin 6)
    rw [Pi.add_apply, bs3, bs4] at h
    change b (S 0 x) 0 + b (S 2 x) 1 = c (S 0 x) 0 at h
    simpa [(bz x).2] using h
  have eqC (x : V K d) : b (S 2 x) 2 = c (S 0 x) 0 := by
    have h := congrFun (eqF x) (4 : Fin 6)
    rw [Pi.add_apply, bs3, bs4] at h
    change (0 : V K d) + b (S 2 x) 2 = c (S 0 x) 0 at h
    simpa using h
  have eqA (x : V K d) : a (S 0 x) 0 = b (S 2 x) 2 := by
    have hG : diffGBlock (S 2 (-x)) = S 1 x := by
      funext i; fin_cases i <;> simp [diffGBlock, S, Pi.single_apply]
    have h := hg (S 2 (-x))
    rw [hG, socle2 a ha] at h
    have hh := congrFun h (1 : Fin 2)
    change S 1 (a (S 0 x) 0) 1 = jordanShift (b (S 2 (-x)) 1) - b (S 2 (-x)) 2 at hh
    rw [(bz (-x)).2, jordan_zero] at hh
    simpa [S, Pi.single_neg] using hh
  constructor
  · intro x
    have hG : diffGBlock (S 0 x) = S 0 (jordanShift x) := by
      funext i; fin_cases i <;> simp [diffGBlock, S, Pi.single_apply]
    have h := hg (S 0 x)
    rw [hG] at h
    change a (S 0 (jordanShift x)) 0 = jordanShift (a (S 0 x) 0)
    rw [eqA x, eqC, ← eqB]
    exact congrFun h 0
  · intro hzero hbi hci
    have hA x : a (S 0 x) 0 = 0 := hzero x
    have hC x : c (S 0 x) 0 = 0 := by rw [← eqC, ← eqA, hA]
    have hB x : b (S 0 x) 0 = 0 := by rw [eqB, hC]
    refine ⟨?_, vanish2 c hc hci hC⟩
    apply LinearMap.ext
    intro x
    apply fixed_zero tBlock6 b hb _ 4 (b x) _ (hbi x)
    · intro y hy
      have y0 : y 0 = 0 := congrFun hy (1 : Fin 6)
      have y1 : y 1 = 0 := congrFun hy (3 : Fin 6)
      have y2 : y 2 = 0 := congrFun hy (4 : Fin 6)
      have y3 : y 3 = 0 := congrFun hy (5 : Fin 6)
      have decomp : ∀ v : B K d 6, v 0 = 0 → v 1 = 0 → v 2 = 0 → v 3 = 0 →
          v = S 4 (v 4) + S 5 (v 5) := by
        intro v e0 e1 e2 e3
        funext i; fin_cases i <;> simp [S, Pi.single_apply, e0, e1, e2, e3]
      have h5 (z : V K d) : b (S 5 z) = 0 := by
        rw [bs5]
        funext i
        fin_cases i <;> first | rfl | exact hB z
      have h4 (z : V K d) : b (S 4 z) = S 5 (b (S 2 z) 3) := by
        rw [bs4]
        funext i
        fin_cases i <;> simp [tBlock6, S, Pi.single_apply, (bz z).1, (bz z).2, eqC, hC]
      calc
        b y = b (b y) := (hbi y).symm
        _ = 0 := by rw [decomp y y0 y1 y2 y3, map_add, h4, h5, add_zero, h5]
    · funext i
      fin_cases i <;> rfl

def complement {C : TruncComplex K m n} (f : ComplexHom C C) : ComplexHom C C where
  map i x := x - f.map i x
  map_add i x y := by rw [f.map_add]; abel
  map_smul i c x := by rw [f.map_smul, smul_sub]
  map_comm_t i x := by
    let T : V K (C.dim i) →ₗ[K] V K (C.dim i) :=
      ⟨⟨C.tOp i, C.tOp_add i⟩, C.tOp_smul i⟩
    change T x - f.map i (T x) = T (x - f.map i x)
    rw [map_sub]
    exact congrArg (T x - ·) (f.map_comm_t i x)
  map_comm_d i x := by
    let D : V K (C.dim ⟨i.val+1, by omega⟩) →ₗ[K] V K (C.dim ⟨i.val, by omega⟩) :=
      ⟨⟨C.diff i, C.diff_add i⟩, C.diff_smul i⟩
    change D x - f.map _ (D x) = D (x - f.map _ x)
    rw [map_sub]
    exact congrArg (D x - ·) (f.map_comm_d i x)

set_option maxHeartbeats 1000000 in
theorem band_end (hm : 4 ≤ m) (hn : 3 ≤ n) (hd : 0 < d)
    (f : ComplexHom (bandComplex K m n hm hn d hd) (bandComplex K m n hm hn d hd))
    (hi : ∀ i x, f.map i (f.map i x) = f.map i x) :
    let a := liftBlock hd (lin f ⟨0, by omega⟩)
    (col a 0 0 = 0 ∨ col a 0 0 = LinearMap.id) ∧
    (col a 0 0 = 0 → ∀ i x, f.map i x = 0) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let i₂ : Fin n := ⟨2, by omega⟩
  let a : B K d 2 →ₗ[K] B K d 2 := liftBlock hd (lin f i₀)
  let b : B K d 6 →ₗ[K] B K d 6 := liftBlock hd (lin f i₁)
  let c : B K d 2 →ₗ[K] B K d 2 := liftBlock hd (lin f i₂)
  change (col a 0 0 = 0 ∨ col a 0 0 = LinearMap.id) ∧ _
  have ha x : a (tBlock2 x) = tBlock2 (a x) := by
    have h := congrArg unpackBlock (f.map_comm_t i₀ (packBlock hd x))
    change unpackBlock (f.map i₀ (packBlock hd (tBlock2 (unpackBlock (packBlock hd x))))) =
      unpackBlock (packBlock hd (tBlock2 (unpackBlock (f.map i₀ (packBlock hd x))))) at h
    simp only [unpack_pack] at h
    exact h
  have hb x : b (tBlock6 x) = tBlock6 (b x) := by
    have h := congrArg unpackBlock (f.map_comm_t i₁ (packBlock hd x))
    change unpackBlock (f.map i₁ (packBlock hd (tBlock6 (unpackBlock (packBlock hd x))))) =
      unpackBlock (packBlock hd (tBlock6 (unpackBlock (f.map i₁ (packBlock hd x))))) at h
    simp only [unpack_pack] at h
    exact h
  have hc x : c (tBlock2 x) = tBlock2 (c x) := by
    have h := congrArg unpackBlock (f.map_comm_t i₂ (packBlock hd x))
    change unpackBlock (f.map i₂ (packBlock hd (tBlock2 (unpackBlock (packBlock hd x))))) =
      unpackBlock (packBlock hd (tBlock2 (unpackBlock (f.map i₂ (packBlock hd x))))) at h
    simp only [unpack_pack] at h
    exact h
  have hg x : a (diffGBlock x) = diffGBlock (b x) := by
    let j : Fin (n - 1) := ⟨0, by omega⟩
    have h := congrArg unpackBlock (f.map_comm_d j (packBlock hd x))
    change unpackBlock (f.map i₀ (packBlock hd (diffGBlock (unpackBlock (packBlock hd x))))) =
      unpackBlock (packBlock hd (diffGBlock (unpackBlock (f.map i₁ (packBlock hd x))))) at h
    simp only [unpack_pack] at h
    exact h
  have hf x : b (diffFBlock x) = diffFBlock (c x) := by
    let j : Fin (n - 1) := ⟨1, by omega⟩
    have h := congrArg unpackBlock (f.map_comm_d j (packBlock hd x))
    change unpackBlock (f.map i₁ (packBlock hd (diffFBlock (unpackBlock (packBlock hd x))))) =
      unpackBlock (packBlock hd (diffFBlock (unpackBlock (f.map i₂ (packBlock hd x))))) at h
    simp only [unpack_pack] at h
    exact h
  have hId {k : ℕ} (i : Fin n) (g : V K (k*d) →ₗ[K] V K (k*d))
      (hg : ∀ x, g (g x) = g x) (x : B K d k) : liftBlock hd g (liftBlock hd g x) = liftBlock hd g x := by
    change unpackBlock (g (packBlock hd (unpackBlock (g (packBlock hd x))))) = _
    rw [pack_unpack, hg]
    rfl
  have hai : ∀ x, a (a x) = a x := hId i₀ (lin f i₀) (hi i₀)
  have hbi : ∀ x, b (b x) = b x := hId i₁ (lin f i₁) (hi i₁)
  have hci : ∀ x, c (c x) = c x := hId i₂ (lin f i₂) (hi i₂)
  have Aidem (x : V K d) : col a 0 0 (col a 0 0 x) = col a 0 0 x := by
    have h := hai (S 1 x)
    nth_rw 1 [socle2 a ha x] at h
    rw [socle2 a ha, socle2 a ha] at h
    simpa [col, S] using congrFun h (1 : Fin 2)
  obtain ⟨hcomm, hkill⟩ := band_data a c b ha hb hc hg hf
  refine ⟨jordan_idem hd _ hcomm Aidem, ?_⟩
  intro hz
  change col a 0 0 = 0 at hz
  have hz' (x : V K d) : col a 0 0 x = 0 := by rw [hz]; rfl
  obtain ⟨hzb, hzc⟩ := hkill hz' hbi hci
  have hza := vanish2 a ha hai hz'
  have kill {k : ℕ} (g : V K (k*d) →ₗ[K] V K (k*d)) (h : liftBlock hd g = 0) (x : V K (k*d)) :
      g x = 0 := by
    have hh := DFunLike.congr_fun h (unpackBlock x)
    change unpackBlock (g (packBlock hd (unpackBlock x))) = 0 at hh
    rw [pack_unpack] at hh
    have := congrArg (packBlock hd) hh
    rw [pack_unpack] at this
    exact this
  intro i
  rcases i with ⟨_ | _ | _ | j, hj⟩
  · exact kill (lin f i₀) hza
  · exact kill (lin f i₁) hzb
  · exact kill (lin f i₂) hzc
  · intro x
    funext r
    exact Fin.elim0 r

theorem band_indec (hm : 4 ≤ m) (hn : 3 ≤ n) (hd : 0 < d) :
    IsIndecomposable (bandComplex K m n hm hn d hd) := by
  refine ⟨⟨⟨0, by omega⟩, by change 0 < 2*d; omega⟩, ?_⟩
  intro f hi
  obtain ⟨hf | hf, hz⟩ := band_end hm hn hd f hi
  · exact Or.inl (hz hf)
  · right
    have h := (band_end hm hn hd (complement f) (by
      intro i x
      change x - f.map i x - f.map i (x - f.map i x) = x - f.map i x
      have hf' := (lin f i).map_sub x (f.map i x)
      change f.map i (x - f.map i x) = f.map i x - f.map i (f.map i x) at hf'
      rw [hf', hi, sub_self, sub_zero])).2
    have hz' : col (liftBlock hd (lin (complement f) ⟨0, by omega⟩)) 0 0 = 0 := by
      apply LinearMap.ext
      intro x
      have hh := DFunLike.congr_fun hf x
      change unpackBlock (f.map ⟨0, by omega⟩ (packBlock hd (S 0 x))) 0 = x at hh
      change unpackBlock (packBlock hd (S 0 x) - f.map ⟨0, by omega⟩ (packBlock hd (S 0 x))) 0 = 0
      have hsub := congrArg (fun v : B K d 2 => v 0) (unpack_pack hd (S 0 x))
      change unpackBlock (packBlock hd (S 0 x)) 0 = S 0 x 0 at hsub
      change unpackBlock (packBlock hd (S 0 x)) 0 -
        unpackBlock (f.map ⟨0, by omega⟩ (packBlock hd (S 0 x))) 0 = 0
      rw [hh, hsub]
      simp [S]
    exact fun i x => (sub_eq_zero.mp (h hz' i x)).symm

theorem one_eval {C : TruncComplex K m n} (f : ComplexHom C C) (i : Fin n)
    (h : C.dim i = 1) (x : V K (C.dim i)) (r : Fin (C.dim i)) :
    f.map i x r = x r * f.map i (fun _ => 1) r := by
  have hx : x = x r • (fun _ => (1 : K)) := by
    funext j
    have hj : j = r := Fin.ext (by have := j.isLt; have := r.isLt; omega)
    subst j
    simp
  conv_lhs => rw [hx]
  rw [f.map_smul]
  rfl

theorem pair_indec (j : Fin (n-1)) : IsIndecomposable (pairComplex K n j) := by
  let l : Fin n := ⟨j.val, by omega⟩
  let u : Fin n := ⟨j.val+1, by omega⟩
  have hl : (pairComplex K n j).dim l = 1 := by simp [l, pairComplex]
  have hu : (pairComplex K n j).dim u = 1 := by simp [u, pairComplex]
  let rl : Fin ((pairComplex K n j).dim l) := ⟨0, by omega⟩
  let ru : Fin ((pairComplex K n j).dim u) := ⟨0, by omega⟩
  refine ⟨⟨l, by omega⟩, ?_⟩
  intro f hf
  let a := f.map l (fun _ => 1) rl
  have ha : a * a = a := by
    have hh := congrFun (hf l (fun _ => 1)) rl
    rw [one_eval f l hl] at hh
    exact hh
  have hau : a = f.map u (fun _ => 1) ru := by
    have h := congrFun (f.map_comm_d j (fun _ => 1)) rl
    simpa [pairComplex, l, u, rl, ru, a] using h
  have hact i (x : V K ((pairComplex K n j).dim i)) (r : Fin ((pairComplex K n j).dim i)) :
      f.map i x r = x r * a := by
    have hr := r.isLt
    have hs : i = l ∨ i = u := by
      simp only [pairComplex] at hr
      split at hr
      next h => rcases h with h | h; exact Or.inl (Fin.ext h); exact Or.inr (Fin.ext h)
      next => omega
    rcases hs with rfl | rfl
    · have he : r = rl := Fin.ext (by change r.val = 0; omega)
      subst r
      exact one_eval f l hl x rl
    · have he : r = ru := Fin.ext (by change r.val = 0; omega)
      subst r
      rw [one_eval f u hu, hau]
  rcases mul_eq_zero.mp (show a * (a - 1) = 0 by rw [mul_sub, ha, mul_one, sub_self]) with h | h
  · exact Or.inl (fun i x => funext fun r => by simp [hact i x r, h])
  · have h' := sub_eq_zero.mp h
    exact Or.inr (fun i x => funext fun r => by simp [hact i x r, h'])

end OMA.P_mo_328271

open OMA.P_mo_328271

theorem OMA.solution : type_of% @OMA.S_mo_328271.main := by
  constructor
  · intro K _ n hn
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro k
      refine ⟨⟨k, by simp [stalkComplex]⟩, ?_⟩
      intro f hf
      let a := f.map k (fun _ => 1)
      have hs : ∀ x, f.map k x = x ⟨0, by simp [stalkComplex]⟩ • a := by
        intro x
        rw [← f.map_smul]
        congr
        funext i
        have hi : i = (⟨0, by simp [stalkComplex]⟩ : Fin ((stalkComplex K n k).dim k)) :=
          Fin.ext (by have := i.isLt; simp [stalkComplex] at this; omega)
        subst i
        simp
      have h1 := hf k (fun _ => 1)
      rw [hs] at h1
      let r : Fin ((stalkComplex K n k).dim k) := ⟨0, by simp [stalkComplex]⟩
      have hr : a r * a r = a r := congrFun h1 r
      have ha : a r = 0 ∨ a r = 1 := by
        rcases mul_eq_zero.mp (show a r * (a r - 1) = 0 by rw [mul_sub, hr, mul_one, sub_self]) with h | h
        · exact Or.inl h
        · exact Or.inr (sub_eq_zero.mp h)
      rcases ha with ha | ha
      · left
        intro i x
        by_cases h : i = k
        · subst i
          funext s
          have hsr : s = r := Fin.ext (by have := s.isLt; simp [stalkComplex, r] at *; omega)
          subst s
          simp [hs, r, ha]
        · funext s
          have := s.isLt
          simp [stalkComplex, h] at this
      · right
        intro i x
        by_cases h : i = k
        · subst i
          funext s
          have hsr : s = r := Fin.ext (by have := s.isLt; simp [stalkComplex, r] at *; omega)
          subst s
          simp [hs, r, ha]
        · funext s
          have := s.isLt
          simp [stalkComplex, h] at this
    · exact pair_indec
    · intro k l h ⟨f, g, e⟩
      simpa [stalkComplex, h] using dims e k
    · intro j l h ⟨f, g, e⟩
      have h₀ := dims e (⟨j.val, by omega⟩ : Fin n)
      have h₁ := dims e (⟨j.val + 1, by omega⟩ : Fin n)
      simp [pairComplex] at h₀ h₁
      exact h (Fin.ext (by omega))
    · intro k j ⟨f, g, e⟩
      have h₀ := dims e (⟨j.val, by omega⟩ : Fin n)
      have h₁ := dims e (⟨j.val + 1, by omega⟩ : Fin n)
      simp [pairComplex, stalkComplex, show j.val + 1 ≠ j.val by omega] at h₀ h₁
      have h₂ := congrArg Fin.val h₀
      have h₃ := congrArg Fin.val h₁
      simp at h₂ h₃
      omega
  · intro K _ m n hm hn
    constructor
    · intro d hd
      exact band_indec hm hn hd
    · intro d₁ d₂ h₁ h₂ h ⟨f, g, e⟩
      have hh := dims e (⟨0, by omega⟩ : Fin n)
      change 2 * d₁ = 2 * d₂ at hh
      omega
