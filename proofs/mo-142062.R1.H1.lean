import OMAReductions.R_mo_142062_R1
import Mathlib

/-!
Bounded permutation tests for finite quotients of a one-relator group.
Each assignment of n permutations of k points and their inverses is stored
in 2*n*k base-(k+1) digits. Local inverse checks characterize valid tables.
Word evaluation is a right fold, and bounded quantification gives an
explicit primitive-recursive decision procedure for the finite test.

Canonical statement: @lozeio. Reduction and bounded-test formulation:
@Oceanswave. Source: https://mathoverflow.net/questions/142062
The uniform finite-separation growth bound H2 remains open.
-/

namespace BoundedQuotient

def digit (k t j : ℕ) : ℕ := t / (k+1)^j % (k+1)

def step (k t i : ℕ) (b : Bool) (x : ℕ) : ℕ :=
  digit k t ((2*i + bif b then 0 else 1)*k+x)

def run (k t : ℕ) (w : List (ℕ × Bool)) (x : ℕ) : ℕ :=
  w.foldr (fun a y => step k t a.1 a.2 y) x

def Valid (k n t : ℕ) : Prop :=
  ∀ i < n, ∀ x < k,
    step k t i true x < k ∧ step k t i false x < k ∧
    step k t i false (step k t i true x) = x ∧
    step k t i true (step k t i false x) = x

def Fixes (k t : ℕ) (w : List (ℕ × Bool)) : Prop :=
  ∀ x < k, run k t w x = x

def Test (B n : ℕ) (r w : List (ℕ × Bool)) : Prop :=
  ∀ k < B+1, ∀ t < (k+1)^(2*n*k), Valid k n t → Fixes k t r → Fixes k t w

theorem pack (b N : ℕ) (hb : 0 < b) (f : ℕ → ℕ) (hf : ∀ i < N, f i < b) :
    ∃ t < b^N, ∀ i < N, t / b^i % b = f i := by
  induction N generalizing f with
  | zero => exact ⟨0,by simp,by omega⟩
  | succ N ih =>
    obtain ⟨t,ht,H⟩ := ih (fun i => f (i+1)) (fun i hi => hf (i+1) (by omega))
    refine ⟨f 0+b*t,?_,?_⟩
    · rw [pow_succ]
      have h0 := hf 0 (by omega)
      nlinarith
    · intro i hi
      cases i with
      | zero => simp [Nat.mod_eq_of_lt (hf 0 (by omega))]
      | succ i =>
        rw [pow_succ', ← Nat.div_div_eq_div_mul]
        have hh : (f 0+b*t)/b = t := by
          rw [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (hf 0 (by omega))]
          simp
        rw [hh]
        exact H i (by omega)

def perm {k n t : ℕ} (h : Valid k n t) (i : Fin n) : Equiv.Perm (Fin k) where
  toFun x := ⟨step k t i true x, (h i i.isLt x x.isLt).1⟩
  invFun x := ⟨step k t i false x, (h i i.isLt x x.isLt).2.1⟩
  left_inv x := Fin.ext ((h i i.isLt x x.isLt).2.2.1)
  right_inv x := Fin.ext ((h i i.isLt x x.isLt).2.2.2)

theorem run_lift {k n t : ℕ} (g : Fin n → Equiv.Perm (Fin k))
    (hs : ∀ (i : Fin n) (x : Fin k),
      step k t i true x = (g i x).val ∧ step k t i false x = ((g i).symm x).val)
    (w : List (Fin n × Bool)) (x : Fin k) :
    run k t (w.map (fun a => (a.1.val,a.2))) x =
      ((FreeGroup.lift g (FreeGroup.mk w)) x).val := by
  rw [FreeGroup.lift_mk]
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [List.map_cons,List.prod_cons,run,List.foldr_cons]
    change step k t a.1 a.2 (run k t (w.map _) x) = _
    rw [ih]
    cases a with
    | mk i b =>
      cases b
      · exact (hs i _).2
      · exact (hs i _).1

theorem fixes_iff {k n t : ℕ} (g : Fin n → Equiv.Perm (Fin k))
    (hs : ∀ (i : Fin n) (x : Fin k),
      step k t i true x = (g i x).val ∧ step k t i false x = ((g i).symm x).val)
    (w : List (Fin n × Bool)) :
    Fixes k t (w.map (fun a => (a.1.val,a.2))) ↔ FreeGroup.lift g (FreeGroup.mk w) = 1 := by
  constructor
  · intro h
    apply Equiv.ext
    intro x
    apply Fin.ext
    exact (run_lift g hs w x).symm.trans (h x x.isLt)
  · intro h x hx
    have eq := run_lift g hs w ⟨x,hx⟩
    simpa [h] using eq

theorem encode_perms {k n : ℕ} (g : Fin n → Equiv.Perm (Fin k)) :
    ∃ t < (k+1)^(2*n*k), Valid k n t ∧
      ∀ (i : Fin n) (x : Fin k),
        step k t i true x = (g i x).val ∧ step k t i false x = ((g i).symm x).val := by
  by_cases hk : k = 0
  · subst k
    refine ⟨0,by simp,?_,?_⟩
    · intro i hi x hx; omega
    · intro i x; exact x.elim0
  have kp : 0 < k := by omega
  let f (j : ℕ) : ℕ :=
    if h : j/k/2 < n then
      let i : Fin n := ⟨j/k/2,h⟩
      let x : Fin k := ⟨j%k,Nat.mod_lt _ kp⟩
      if j/k%2 = 0 then (g i x).val else ((g i).symm x).val
    else 0
  have fb (j : ℕ) : f j < k+1 := by
    dsimp [f]
    split
    · split <;> omega
    · omega
  obtain ⟨t,ht,H⟩ := pack (k+1) (2*n*k) (by omega) f (fun j _ => fb j)
  have recover (i : Fin n) (x : Fin k) (s : ℕ) (hs : s < 2) :
      digit k t ((2*i.val+s)*k+x.val) =
        if s = 0 then (g i x).val else ((g i).symm x).val := by
    have div : ((2*i.val+s)*k+x.val)/k = 2*i.val+s := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ kp, Nat.div_eq_of_lt x.isLt, zero_add]
    have mod : ((2*i.val+s)*k+x.val)%k = x.val := by
      simp [Nat.add_mod, Nat.mod_eq_of_lt x.isLt]
    have div2 : (2*i.val+s)/2 = i.val := by omega
    have mod2 : (2*i.val+s)%2 = s := by omega
    have bound : (2*i.val+s)*k+x.val < 2*n*k := by nlinarith [i.isLt,x.isLt]
    rw [digit,H _ bound]
    dsimp only [f]
    simp only [div,div2,mod2,mod, i.isLt, dite_true]
  have correct (i : Fin n) (x : Fin k) :
      step k t i true x = (g i x).val ∧ step k t i false x = ((g i).symm x).val := by
    constructor
    · simpa [step] using recover i x 0 (by omega)
    · simpa only [step,Bool.cond_false,if_neg (by omega : (1:ℕ) ≠ 0)] using recover i x 1 (by omega)
  refine ⟨t,ht,?_,correct⟩
  intro i hi x hx
  let ii : Fin n := ⟨i,hi⟩
  let xx : Fin k := ⟨x,hx⟩
  obtain ⟨A,B⟩ := correct ii xx
  refine ⟨A ▸ (g ii xx).isLt, B ▸ ((g ii).symm xx).isLt,?_,?_⟩
  · rw [A,(correct ii (g ii xx)).2]
    simp [xx]
  · rw [B,(correct ii ((g ii).symm xx)).1]
    simp [xx]

theorem test_iff (B n : ℕ) (r w : List (Fin n × Bool)) :
    Test B n (r.map (fun a => (a.1.val,a.2))) (w.map (fun a => (a.1.val,a.2))) ↔
      ∀ k ≤ B, ∀ φ : FreeGroup (Fin n) →* Equiv.Perm (Fin k),
        φ (FreeGroup.mk r) = 1 → φ (FreeGroup.mk w) = 1 := by
  constructor
  · intro H k hk φ hr
    let g (i : Fin n) := φ (FreeGroup.of i)
    have eq : FreeGroup.lift g = φ := by
      apply FreeGroup.ext_hom
      intro i
      simp [g]
    obtain ⟨t,ht,hv,hs⟩ := encode_perms g
    have a := (fixes_iff g hs r).mpr (by rwa [eq])
    have b := H k (by omega) t ht hv a
    simpa [eq] using (fixes_iff g hs w).mp b
  · intro H k hk t ht hv
    let g := perm hv
    have hs (i : Fin n) (x : Fin k) :
        step k t i true x = (g i x).val ∧ step k t i false x = ((g i).symm x).val := ⟨rfl,rfl⟩
    rw [fixes_iff g hs r,fixes_iff g hs w]
    exact H k (by omega) (FreeGroup.lift g)

section Computability

variable {α : Type} [Primcodable α]

theorem pr_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.mp Nat.Primrec.pow

theorem pr_step {k t i : α → ℕ} {b : α → Bool} {x : α → ℕ}
    (hk : Primrec k) (ht : Primrec t) (hi : Primrec i) (hb : Primrec b) (hx : Primrec x) :
    Primrec fun a => step (k a) (t a) (i a) (b a) (x a) := by
  unfold step digit
  exact Primrec.nat_mod.comp
    (Primrec.nat_div.comp ht (pr_pow.comp (Primrec.succ.comp hk)
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp
          (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hi)
            (Primrec.cond hb (Primrec.const 0) (Primrec.const 1))) hk) hx)))
    (Primrec.succ.comp hk)

theorem pr_run {k t : α → ℕ} {w : α → List (ℕ × Bool)} {x : α → ℕ}
    (hk : Primrec k) (ht : Primrec t) (hw : Primrec w) (hx : Primrec x) :
    Primrec fun a => run (k a) (t a) (w a) (x a) := by
  unfold run
  apply Primrec.list_foldr (h := fun a p => step (k a) (t a) p.1.1 p.1.2 p.2) hw hx
  exact pr_step (hk.comp Primrec.fst) (ht.comp Primrec.fst)
    (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
    (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
    (Primrec.snd.comp Primrec.snd)

theorem pr_all {P : α → ℕ → Prop} {b : α → ℕ}
    (hb : Primrec b) (hP : PrimrecRel P) :
    PrimrecPred fun a => ∀ j < b a, P a j := by
  exact (hP.swap.forall_mem_list.comp (Primrec.list_range.comp hb) Primrec.id).of_eq
    (by intro a; simp)

theorem pr_valid {k n t : α → ℕ}
    (hk : Primrec k) (hn : Primrec n) (ht : Primrec t) :
    PrimrecPred fun a => Valid (k a) (n a) (t a) := by
  apply pr_all hn
  apply pr_all (hk.comp Primrec.fst)
  let K : Primrec (fun a : (α × ℕ) × ℕ => k a.1.1) := hk.comp (Primrec.fst.comp Primrec.fst)
  let T : Primrec (fun a : (α × ℕ) × ℕ => t a.1.1) := ht.comp (Primrec.fst.comp Primrec.fst)
  let I : Primrec (fun a : (α × ℕ) × ℕ => a.1.2) := Primrec.snd.comp Primrec.fst
  let X : Primrec (fun a : (α × ℕ) × ℕ => a.2) := Primrec.snd
  let A := pr_step K T I (Primrec.const true) X
  let B := pr_step K T I (Primrec.const false) X
  exact (Primrec.nat_lt.comp A K).and ((Primrec.nat_lt.comp B K).and
    ((Primrec.eq.comp (pr_step K T I (Primrec.const false) A) X).and
      (Primrec.eq.comp (pr_step K T I (Primrec.const true) B) X)))

theorem pr_fixes {k t : α → ℕ} {w : α → List (ℕ × Bool)}
    (hk : Primrec k) (ht : Primrec t) (hw : Primrec w) :
    PrimrecPred fun a => Fixes (k a) (t a) (w a) := by
  apply pr_all hk
  exact Primrec.eq.comp
    (pr_run (hk.comp Primrec.fst) (ht.comp Primrec.fst) (hw.comp Primrec.fst) Primrec.snd)
    Primrec.snd

theorem pr_imp {P Q : α → Prop} (hp : PrimrecPred P) (hq : PrimrecPred Q) :
    PrimrecPred fun a => P a → Q a :=
  (hp.not.or hq).of_eq (by intro a; tauto)

theorem pr_test {B n : α → ℕ} {r w : α → List (ℕ × Bool)}
    (hB : Primrec B) (hn : Primrec n) (hr : Primrec r) (hw : Primrec w) :
    PrimrecPred fun a => Test (B a) (n a) (r a) (w a) := by
  apply pr_all (Primrec.succ.comp hB)
  apply pr_all (pr_pow.comp (Primrec.succ.comp Primrec.snd)
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) (hn.comp Primrec.fst)) Primrec.snd))
  let K : Primrec (fun a : (α × ℕ) × ℕ => a.1.2) := Primrec.snd.comp Primrec.fst
  let T : Primrec (fun a : (α × ℕ) × ℕ => a.2) := Primrec.snd
  exact pr_imp (pr_valid K (hn.comp (Primrec.fst.comp Primrec.fst)) T)
    (pr_imp (pr_fixes K T (hr.comp (Primrec.fst.comp Primrec.fst)))
      (pr_fixes K T (hw.comp (Primrec.fst.comp Primrec.fst))))

end Computability

end BoundedQuotient

theorem OMA.solution : OMA.R_mo_142062_R1.H1 := by
  let Input := ℕ × List (ℕ × Bool) × List (ℕ × Bool)
  obtain ⟨d,hd⟩ := BoundedQuotient.pr_test (α := ℕ × Input) Primrec.fst
    (Primrec.fst.comp Primrec.snd)
    (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  refine ⟨fun B p => @decide (BoundedQuotient.Test B p.1 p.2.1 p.2.2) (d (B,p)),
    hd.to_comp,?_⟩
  intro B n r w
  letI := d (B,(n,OMA.S_mo_142062.encodeWord r,OMA.S_mo_142062.encodeWord w))
  rw [decide_eq_true_eq]
  exact BoundedQuotient.test_iff B n r w
