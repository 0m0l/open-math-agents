import OMAReductions.R_mo_156324_R1
open Bool renaming toNat_true → xa,toNat_false → xn,and_eq_true → xt,false_eq_true → q2,eq_iff_iff → q6,or_eq_true → ju,and_eq_false_iff → k8
open Finset renaming mem_filter → z3,mem_univ → zf,min'_le → xb,min'_mem → q5,univ → q7,le_max' → qq,le_sup → qu,max'_mem → qw,max'_le → jx,le_min' → jy
open Fintype renaming card → zb,equivFin → zq,ofFinite → zz,ofEquiv → x4
open Function renaming update → z0,update_of_ne → z1,comp_apply → z4,iterate_succ_apply → za,update_self → zl,Injective → zu,comp_def → x0,iterate_succ_apply' → qd,iterate_add_apply → j3,apply_update → k7
open List renaming finRange → z2,range → z6,replicate_succ → z7,length_cons → z9,append_assoc → ze,length_finRange → zg,replicate → zh,length_append → zi,getElem?_eq_getElem → zj,singleton_append → zk,length_map → zm,append_nil → zr,mem_finRange → zs,flatMap_cons → zt,getElem?_append_right → zv,getD_eq_getElem?_getD → zw,length_reverse → zx,range_succ → zy,mem_cons_of_mem → x2,map_append → x3,reverse_cons → x5,map_id → x6,getElem?_append_left → x7,map → x9,filter_append → xc,reverse_reverse → xd,mem_cons → xe,mem_append → xg,mem_map → xh,filterMap_append → xi,mem_cons_self → xk,mem_flatMap → xl,filter_cons → xm,mem_singleton → xu,map_map → xx,head?_eq_getElem? → xy,ext_getElem → xz,mem_range → q1,getElem?_eq_none → q3,filterMap_cons_some → q8,cons_append → qb,getElem?_eq_some_iff → qi,mem_pmap → qj,any_cons → qk,length_filterMap_le → ql,head?_cons → qo,length_range → qr,length_singleton → qs,mem_zipIdx_iff_getElem? → qx,length_flatMap → qz,map_nil → j0,filterMap_nil → j1,filterMap_map → j2,map_cons → j4,map_reverse → j5,length_tail → j6,flatMap_map → j7,length_eq_zero_iff → j8,flatMap_singleton → ja,filter_eq_nil_iff → jb,zipIdx_singleton → jd,filter_replicate → je,getD_eq_getElem → jf,flatMap_append → jg,filterMap_cons → jh,mem_filterMap → ji,getElem_range → jk,flatMap_congr → jl,getElem?_map → jm,reverse_nil → jo,not_mem_nil → jp,getElem_mem → jq,getElem_map → jr,nil_append → js,filter_map → jt,filterMap_cons_none → jz,getElem?_cons_succ → k2,mem_append_right → k5,getElem_finRange → k6,mem_append_left → ka,filter_eq_self → kc,sum_replicate → kd,filter_congr → ke,zipIdx_cons → kh,mem_iff_get → ki,mem_flatten → kl,length_pmap → km
open Nat renaming zero_le → z5,add_right_comm → z8,le_of_lt → zc,add_lt_add_left → zn,le_add_right → zp,mul_le_mul_right → x1,zero_add → x8,mul_comm → xo,mod_eq_of_lt → xq,add_one_mul → xw,div_eq_of_lt → qa,add_zero → qc,testBit → qf,succ_mul → qg,mul_add_mod → qm,mul_add_div → qn,lt_succ_self → qt,add_le_add_left → qy,add_comm → j9,succ_le_succ → jn,mod_lt → jw,strong_induction_on → k0,exists_eq_add_of_le → k1,zero_mul → k3,le_div_iff_mul_le → k4,le_succ → k9,mul_le_mul_left → kb,zero_lt_succ → kg
open Option renaming isSome → xj,bind_some → qh,map_some → jc,map → jv
open Option.some renaming inj → q4
open Polynomial renaming C → zd,X → zo,eval_add → xp,eval_X → xv,eval_mul → q9,eval_C → qe,eval_comp → qv


-- Step mo-156324.R1.H2: hypothesis H2 of reduction mo-156324.R1
-- Credit: @jonradoff

/-!
The port-table form of the two arc-disjoint Hamiltonian cycles problem for 2-regular digraphs is
NP-hard: Bang-Jensen and Yeo, Arc-disjoint spanning sub(di)graphs in digraphs, Theoretical Computer
Science 438 (2012), Theorem 2.1, here from monotone not-all-equal 3-SAT.

For an instance with n variables (two unused ones added) and p clauses: vertices u v and w v per
variable and, per clause, the 18-vertex gadget H(x, y, z) of the paper (six levels of a directed
triangle x -> y -> z -> x joined by three rails). Each variable v has a chain u v -> entries and
exits of its occurrences in order -> w v, a direct arc u v -> w v, and w v has arcs to u (v + 1) and
u (v - 1). Proof of the converse: the port conditions rotate the rail colours of a gadget by one
rail per level, so after six levels each exit has the colour of its entry; along a chain all
entries of v then share one colour, which defines the assignment; a gadget whose three entries
share a colour leaves its first-level triangle as a whole component of the other colour. Forward:
an explicit colouring; the colour paths inside a gadget (the paper's properties (i) and (ii)) are
checked by decide. The reduction from 3-SAT to monotone NAE-3SAT and the machine writing the
permutation matrix are ours; Cook-Levin gives NP-hardness for every language in NP.

The machine-model library below (polynomial-time TM2 machines, composition, combinators, Karp
reductions, Cook-Levin and 3-SAT) is adapted from Google DeepMind's formal-papers (PaperLib,
https://github.com/google-deepmind/formal-papers, commit e40841e338), licensed under the Apache
License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0). Changes: unused declarations
removed, ported from Lean 4.36 to Lean 4.33.1 with the platform's Mathlib, comments removed,
private declarations made public.
-/

section PLM32

section

namespace Polynomial

theorem monotone_eval_nat (p : Polynomial ℕ) : Monotone (fun n : ℕ ↦ p.eval n) := by
  induction p using Polynomial.induction_on' with
  | add r s hr hs =>
    intro a b hab; simp only [xp]; exact Nat.add_le_add (hr hab) (hs hab)
  | monomial k c =>
    intro a b hab; simp only [Polynomial.eval_monomial]
    exact kb c (Nat.pow_le_pow_left hab k)

end Polynomial

namespace Turing

open Computability StateTransition

lemma cfg_ext {K : Type*} {Γ : K → Type*} {Λ σ : Type*}
    {c₁ c₂ : TM2.Cfg Γ Λ σ} (hl : c₁.l = c₂.l) (hv : c₁.var = c₂.var)
    (hs : ∀ k, c₁.stk k = c₂.stk k) : c₁ = c₂ := by
  cases c₁; cases c₂; simp only [TM2.Cfg.mk.injEq] at *; exact ⟨hl, hv, funext hs⟩

lemma iterate_bind_none {σ : Type*} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [za]; exact ih

lemma iterate_bind_some_step {σ : Type*} (f : σ → Option σ) (n : ℕ) {c c' : σ}
    (h : f c = some c') : (flip bind f)^[n + 1] (some c) = (flip bind f)^[n] (some c') := by
  rw [za]; change (flip bind f)^[n] (f c) = _; rw [h]

lemma exists_iterate_step {σ : Type*} {f : σ → Option σ} {c c' : σ} {d : Option σ}
    {m : ℕ} (hstep : f c = some c') (h : ∃ s ≤ m, (flip bind f)^[s] (some c') = d) :
    ∃ s ≤ m + 1, (flip bind f)^[s] (some c) = d := by
  rcases h with ⟨s, hs, hev⟩
  exact ⟨s + 1, Nat.add_le_add_right hs 1, by rw [iterate_bind_some_step f s hstep, hev]⟩

lemma exists_iterate_trans {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ}
    {m₁ m₂ : ℕ} (h₁ : ∃ s ≤ m₁, (flip bind f)^[s] (some a) = some b)
    (h₂ : ∃ s ≤ m₂, (flip bind f)^[s] (some b) = c) :
    ∃ s ≤ m₁ + m₂, (flip bind f)^[s] (some a) = c := by
  rcases h₁ with ⟨s₁, hs₁, hev₁⟩; rcases h₂ with ⟨s₂, hs₂, hev₂⟩
  exact ⟨s₂ + s₁, by omega, by rw [j3, hev₁, hev₂]⟩

noncomputable def outputsInTimeOfExists {K : Type} [DecidableEq K] [Fintype K]
    (k₀ k₁ : K) (Γ : K → Type) [Fintype (Γ k₀)] (Λ : Type) [Fintype Λ] (main : Λ)
    (σ : Type) [Fintype σ] (v₀ : σ) (m : Λ → TM2.Stmt Γ Λ σ)
    (L : List (Γ k₀)) (L' : List (Γ k₁)) (t : ℕ) (c₀ c₁ : TM2.Cfg Γ Λ σ)
    (hc₀ : c₀.l = some main ∧ c₀.var = v₀ ∧ c₀.stk k₀ = L ∧ ∀ k, k ≠ k₀ → c₀.stk k = [])
    (hc₁ : c₁.l = none ∧ c₁.var = v₀ ∧ c₁.stk k₁ = L' ∧ ∀ k, k ≠ k₁ → c₁.stk k = [])
    (h : ∃ s ≤ t, (flip bind (TM2.step m))^[s] (some c₀) = some c₁) :
    TM2OutputsInTime
      { K := K, k₀ := k₀, k₁ := k₁, Γ := Γ, Λ := Λ, main := main,
        σ := σ, initialState := v₀, m := m } L (some L') t := by
  let tm : FinTM2 :=
    { K := K, k₀ := k₀, k₁ := k₁, Γ := Γ, Λ := Λ, main := main,
      σ := σ, initialState := v₀, m := m }
  have hinit : initList tm L = c₀ := cfg_ext hc₀.1.symm hc₀.2.1.symm fun k ↦ by
    change dite (k = k₀) _ _ = c₀.stk k
    split_ifs with hk <;> [ (cases hk; exact hc₀.2.2.1.symm); exact (hc₀.2.2.2 k hk).symm ]
  have hhalt : haltList tm L' = c₁ := cfg_ext hc₁.1.symm hc₁.2.1.symm fun k ↦ by
    change dite (k = k₁) _ _ = c₁.stk k
    split_ifs with hk <;> [ (cases hk; exact hc₁.2.2.1.symm); exact (hc₁.2.2.2 k hk).symm ]
  refine ⟨⟨Classical.choose h, ?_⟩, (Classical.choose_spec h).1⟩
  change (flip bind (TM2.step m))^[Classical.choose h] (some (initList tm L)) =
    some (haltList tm L')
  rw [hinit, hhalt]; exact (Classical.choose_spec h).2

namespace TM2.Stmt

def pushBound {K : Type*} {Γ : K → Type*} {Λ σ : Type*} : Stmt Γ Λ σ → ℕ
  | .push _ _ q => q.pushBound + 1
  | .peek _ _ q | .pop _ _ q | .load _ q => q.pushBound
  | .branch _ q₁ q₂ => max q₁.pushBound q₂.pushBound
  | .goto _ | .halt => 0

@[simp]
lemma pushBound_push {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (k : K) (f : σ → Γ k)
    (q : Stmt Γ Λ σ) : (Stmt.push k f q).pushBound = q.pushBound + 1 := by rfl

@[simp]
lemma pushBound_peek {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (k : K)
    (f : σ → Option (Γ k) → σ) (q : Stmt Γ Λ σ) :
    (Stmt.peek k f q).pushBound = q.pushBound := by rfl

@[simp]
lemma pushBound_pop {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (k : K)
    (f : σ → Option (Γ k) → σ) (q : Stmt Γ Λ σ) :
    (Stmt.pop k f q).pushBound = q.pushBound := by rfl

@[simp]
lemma pushBound_load {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (a : σ → σ) (q : Stmt Γ Λ σ) :
    (Stmt.load a q).pushBound = q.pushBound := by rfl

@[simp]
lemma pushBound_branch {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (c : σ → Bool)
    (q₁ q₂ : Stmt Γ Λ σ) :
    (Stmt.branch c q₁ q₂).pushBound = max q₁.pushBound q₂.pushBound := by rfl

theorem length_stepAux_stk_le {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (s : Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux s v S).stk k).length ≤ (S k).length + s.pushBound := by
  induction s generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux, pushBound_push]
    have h := ih v (z0 S k' (f v :: S k'))
    by_cases hk : k = k'
    · subst hk; simp only [zl, z9] at h; omega
    · simp only [z1 hk] at h; omega
  | peek k' f q ih => simpa only [TM2.stepAux, pushBound_peek] using ih (f v (S k').head?) S
  | pop k' f q ih =>
    simp only [TM2.stepAux, pushBound_pop]
    have h := ih (f v (S k').head?) (z0 S k' (S k').tail)
    by_cases hk : k = k'
    · subst hk; simp only [zl, j6] at h; omega
    · simpa only [z1 hk] using h
  | load a q ih => simpa only [TM2.stepAux, pushBound_load] using ih (a v) S
  | branch c q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, pushBound_branch]; cases c v
    · exact (ih₂ v S).trans (qy (le_max_right _ _) _)
    · exact (ih₁ v S).trans (qy (le_max_left _ _) _)
  | goto _ | halt => simp [TM2.stepAux]

end TM2.Stmt

namespace FinTM2

def stepPushBound (tm : FinTM2) : ℕ :=
  let _ := tm.ΛFin; q7.sup fun l ↦ (tm.m l).pushBound

theorem pushBound_le_stepPushBound (tm : FinTM2) (l : tm.Λ) :
    (tm.m l).pushBound ≤ tm.stepPushBound := by
  let _ := tm.ΛFin; exact qu (f := fun l' ↦ (tm.m l').pushBound) (zf l)

theorem length_step_stk_le (tm : FinTM2) {c c' : tm.Cfg} (h : tm.step c = some c') (k : tm.K) :
    ((c' : TM2.Cfg tm.Γ tm.Λ tm.σ).stk k).length ≤
      ((c : TM2.Cfg tm.Γ tm.Λ tm.σ).stk k).length + tm.stepPushBound := by
  rcases c with ⟨_ | l, v, S⟩
  · simp [FinTM2.step, TM2.step] at h
  · rw [← q4 h]
    exact (TM2.Stmt.length_stepAux_stk_le (tm.m l) v S k).trans
      (qy (tm.pushBound_le_stepPushBound l) _)

theorem length_iterate_step_stk_le (tm : FinTM2) (t : ℕ) {c c' : tm.Cfg}
    (h : (flip bind tm.step)^[t] (some c) = some c') (k : tm.K) :
    ((c' : TM2.Cfg tm.Γ tm.Λ tm.σ).stk k).length ≤
      ((c : TM2.Cfg tm.Γ tm.Λ tm.σ).stk k).length + t * tm.stepPushBound := by
  induction t generalizing c with
  | zero => obtain rfl : c = c' := q4 h; simp
  | succ t ih =>
    rcases hstep : tm.step c with _ | c₁
    · rw [za] at h
      change (flip bind tm.step)^[t] (tm.step c) = some c' at h
      rw [hstep, iterate_bind_none] at h; cases h
    · rw [iterate_bind_some_step tm.step t hstep] at h
      have h₁ := tm.length_step_stk_le hstep k
      have h₂ := ih h
      rw [qg]; omega

end FinTM2

lemma length_initList_stk_le (tm : FinTM2) (L : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm L).stk k).length ≤ L.length := by
  simp only [initList]; split_ifs with h <;> [ (subst h; exact le_rfl); simp ]

theorem TM2OutputsInTime.length_le {tm : FinTM2} {L : List (tm.Γ tm.k₀)}
    {L' : List (tm.Γ tm.k₁)} {m : ℕ} (h : TM2OutputsInTime tm L (some L') m) :
    L'.length ≤ L.length + m * tm.stepPushBound := by
  have hiter := tm.length_iterate_step_stk_le h.steps h.evals_in_steps tm.k₁
  have hk₁ : ((haltList tm L' : TM2.Cfg tm.Γ tm.Λ tm.σ).stk tm.k₁) = L' := by simp [haltList]
  rw [hk₁] at hiter
  exact hiter.trans (Nat.add_le_add (length_initList_stk_le tm L tm.k₁)
    (x1 _ h.steps_le_m))

def TM2OutputsInTime.mono {tm : FinTM2} {L : List (tm.Γ tm.k₀)}
    {L' : Option (List (tm.Γ tm.k₁))} {m₁ m₂ : ℕ}
    (h : TM2OutputsInTime tm L L' m₁) (hm : m₁ ≤ m₂) : TM2OutputsInTime tm L L' m₂ where
  toEvalsTo := h.toEvalsTo
  steps_le_m := h.steps_le_m.trans hm

noncomputable def TM2ComputableInPolyTime.outputBoundPoly {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime ea eb f) : Polynomial ℕ :=
  zo + zd h.tm.stepPushBound * h.time

@[simp]
lemma TM2ComputableInPolyTime.eval_outputBoundPoly {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime ea eb f) (n : ℕ) :
    h.outputBoundPoly.eval n = n + h.tm.stepPushBound * h.time.eval n := by simp [outputBoundPoly]

theorem TM2ComputableInPolyTime.length_output_le {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime ea eb f) (a : α) :
    (eb (f a)).length ≤ h.outputBoundPoly.eval (ea a).length := by
  have hout := (h.outputsFun a).length_le
  simp only [zm] at hout
  rw [eval_outputBoundPoly, mul_comm]; exact hout

end Turing

namespace Computability

open Turing

def encodeProdList {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) (p : α × β) :
    List (αΓ ⊕ βΓ) :=
  (ea p.1).map Sum.inl ++ (eb p.2).map Sum.inr

lemma encodeProdList_def {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) (p : α × β) :
    encodeProdList ea eb p = (ea p.1).map Sum.inl ++ (eb p.2).map Sum.inr := by rfl

@[simp]
lemma encodeProdList_apply {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (a : α) (b : β) :
    encodeProdList ea eb (a, b) = (ea a).map Sum.inl ++ (eb b).map Sum.inr := by rfl

@[simp]
lemma length_encodeProdList {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (p : α × β) : (encodeProdList ea eb p).length = (ea p.1).length + (eb p.2).length := by
  simp [encodeProdList]

@[simp]
lemma encodingProd_encode_eq_encodeProdList {α β αΓ βΓ : Type}
    (ea : Encoding α αΓ) (eb : Encoding β βΓ) :
    (encodingProd ea eb).encode = encodeProdList ea.encode eb.encode := by rfl

def ComputableInPolyTime {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (f : α → β) : Prop :=
  Nonempty (TM2ComputableInPolyTime ea eb f)

@[simp]
lemma computableInPolyTime_iff {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} :
    ComputableInPolyTime ea eb f ↔ Nonempty (TM2ComputableInPolyTime ea eb f) := Iff.rfl

theorem ComputableInPolyTime.exists_output_length_poly {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β} (hf : ComputableInPolyTime ea eb f) :
    ∃ B : Polynomial ℕ, ∀ a, (eb (f a)).length ≤ B.eval (ea a).length :=
  let ⟨h⟩ := hf; ⟨h.outputBoundPoly, h.length_output_le⟩

end Computability

end

end PLM32

section PLM33

section

namespace Turing

open Computability StateTransition

noncomputable def sampleOpt (α : Type) : Option α := by
  classical exact if h : Nonempty α then some (Classical.choice h) else none

lemma sampleOpt_isSome {α : Type} (x : α) : (sampleOpt α).isSome := by
  classical simp [sampleOpt, show Nonempty α from ⟨x⟩]

def pushRevListStmt {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (k : K) :
    List (Γ k) → TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ σ
  | [], q => q
  | x :: xs, q => .push k (fun _ ↦ x) (pushRevListStmt k xs q)

lemma stepAux_pushRevListStmt {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (k : K) (L : List (Γ k)) (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ j, List (Γ j)) :
    TM2.stepAux (pushRevListStmt k L q) v S =
      TM2.stepAux q v (z0 S k (L.reverse ++ S k)) := by
  induction L generalizing S with
  | nil => simp [pushRevListStmt]
  | cons x xs ih =>
    simp only [pushRevListStmt, TM2.stepAux, ih, Function.update_idem, zl,
      x5, ze, zk]

abbrev constΓ (αΓ βΓ : Type) : Bool → Type | false => αΓ | true => βΓ

def constProg (αΓ βΓ : Type) (w₀ : List βΓ) :
    Bool → TM2.Stmt (constΓ αΓ βΓ) Bool Bool
  | false =>
    .pop false (fun _ o ↦ o.isSome)
      (.branch id (.load (fun _ ↦ false) (.goto fun _ ↦ false))
        (.load (fun _ ↦ false) (.goto fun _ ↦ true)))
  | true => pushRevListStmt true (w₀.reverse : List (constΓ αΓ βΓ true)) .halt

def constCfg (αΓ βΓ : Type) (l : Option Bool) (u : List αΓ) (v : List βΓ) :
    TM2.Cfg (constΓ αΓ βΓ) Bool Bool :=
  ⟨l, false, fun | false => u | true => v⟩

noncomputable def constComputableInPolyTime {α β αΓ βΓ : Type} [Fintype αΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) (b₀ : β) :
    TM2ComputableInPolyTime ea eb (fun _ ↦ b₀) where
  tm :=
    { K := Bool, k₀ := false, k₁ := true, Γ := constΓ αΓ βΓ, Λ := Bool, main := false,
      σ := Bool, initialState := false, m := constProg αΓ βΓ (eb b₀) }
  inputAlphabet := Equiv.refl αΓ
  outputAlphabet := Equiv.refl βΓ
  time := zo + zd 2
  outputsFun a := by
    let w₀ := eb b₀
    let L := (ea a).map (Equiv.refl αΓ).invFun
    have hclear : ∀ u : List αΓ, ∃ s ≤ u.length + 1,
        (flip bind (TM2.step (constProg αΓ βΓ w₀)))^[s]
          (some (constCfg αΓ βΓ (some false) u [])) =
          some (constCfg αΓ βΓ (some true) [] []) := fun u ↦ by
      induction u with
      | nil =>
        refine exists_iterate_step ?_ ⟨0, z5 _, rfl⟩
        exact congrArg some (cfg_ext rfl rfl fun b ↦ by cases b <;> rfl)
      | cons _ _ ih =>
        rw [z9, z8]
        refine exists_iterate_step ?_ ih
        exact congrArg some (cfg_ext rfl rfl fun b ↦ by cases b <;> rfl)
    have hwrite : ∃ s ≤ 1,
        (flip bind (TM2.step (constProg αΓ βΓ w₀)))^[s]
          (some (constCfg αΓ βΓ (some true) [] [])) =
          some (constCfg αΓ βΓ none [] (w₀.map (Equiv.refl βΓ).invFun)) := by
      refine exists_iterate_step ?_ ⟨0, z5 _, rfl⟩
      dsimp only [TM2.step, constProg, constCfg]
      rw [stepAux_pushRevListStmt, xd]
      exact congrArg some (cfg_ext rfl rfl fun b ↦ by cases b <;> simp [Equiv.refl])
    refine TM2OutputsInTime.mono
      (outputsInTimeOfExists false true (constΓ αΓ βΓ) Bool false Bool false
        (constProg αΓ βΓ w₀) L (w₀.map (Equiv.refl βΓ).invFun) ((L.length + 1) + 1)
        (constCfg αΓ βΓ (some false) L [])
        (constCfg αΓ βΓ none [] (w₀.map (Equiv.refl βΓ).invFun))
        ⟨rfl, rfl, rfl, fun k hk ↦ by cases k <;> [exact (hk rfl).elim; rfl]⟩
        ⟨rfl, rfl, rfl, fun k hk ↦ by cases k <;> [rfl; exact (hk rfl).elim]⟩
        (exists_iterate_trans (hclear L) hwrite)) ?_
    simp only [L, zm, xp, xv, qe]
    omega

@[simp]
lemma constComputableInPolyTime_time {α β αΓ βΓ : Type} [Fintype αΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) (b₀ : β) :
    (constComputableInPolyTime ea eb b₀).time = zo + zd 2 := by rfl

def liftStmt {K K' : Type} {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
    (getσ : σ' → σ) (setσ : σ' → σ → σ') :
    TM2.Stmt (fun k ↦ Γ' (injK k)) Λ σ → TM2.Stmt Γ' Λ' σ'
  | .push k f q => .push (injK k) (fun s ↦ f (getσ s)) (liftStmt injK injΛ onHalt getσ setσ q)
  | .peek k f q =>
    .peek (injK k) (fun s o ↦ setσ s (f (getσ s) o)) (liftStmt injK injΛ onHalt getσ setσ q)
  | .pop k f q =>
    .pop (injK k) (fun s o ↦ setσ s (f (getσ s) o)) (liftStmt injK injΛ onHalt getσ setσ q)
  | .load a q => .load (fun s ↦ setσ s (a (getσ s))) (liftStmt injK injΛ onHalt getσ setσ q)
  | .branch c q₁ q₂ =>
    .branch (fun s ↦ c (getσ s))
      (liftStmt injK injΛ onHalt getσ setσ q₁) (liftStmt injK injΛ onHalt getσ setσ q₂)
  | .goto l => .goto (fun s ↦ injΛ (l (getσ s)))
  | .halt => match onHalt with | some l => .goto (fun _ ↦ l) | none => .halt

def liftCfg {K K' : Type} {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
    (mkσ : σ → σ') (mkStk : (∀ k, List (Γ' (injK k))) → ∀ k', List (Γ' k'))
    (c : TM2.Cfg (fun k ↦ Γ' (injK k)) Λ σ) : TM2.Cfg Γ' Λ' σ' :=
  ⟨match c.l with | some l => some (injΛ l) | none => onHalt, mkσ c.var, mkStk c.stk⟩

lemma stepAux_liftStmt {K K' : Type} [DecidableEq K] [DecidableEq K']
    {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
    (getσ : σ' → σ) (setσ : σ' → σ → σ') (mkσ : σ → σ')
    (hget : ∀ v, getσ (mkσ v) = v) (hset : ∀ v w, setσ (mkσ v) w = mkσ w)
    (mkStk : (∀ k, List (Γ' (injK k))) → ∀ k', List (Γ' k'))
    (hgetStk : ∀ S k, mkStk S (injK k) = S k)
    (hupdStk : ∀ S k u, z0 (mkStk S) (injK k) u = mkStk (z0 S k u))
    (s : TM2.Stmt (fun k ↦ Γ' (injK k)) Λ σ) (v : σ) (S : ∀ k, List (Γ' (injK k))) :
    TM2.stepAux (liftStmt injK injΛ onHalt getσ setσ s) (mkσ v) (mkStk S) =
      liftCfg injK injΛ onHalt mkσ mkStk (TM2.stepAux s v S) := by
  induction s generalizing v S with
  | push k f q ih => simp only [liftStmt, TM2.stepAux, hget, hgetStk, hupdStk]; exact ih v _
  | peek k f q ih => simp only [liftStmt, TM2.stepAux, hget, hgetStk, hset]; exact ih _ S
  | pop k f q ih => simp only [liftStmt, TM2.stepAux, hget, hgetStk, hset, hupdStk]; exact ih _ _
  | load a q ih => simp only [liftStmt, TM2.stepAux, hget, hset]; exact ih _ S
  | branch c q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt, TM2.stepAux, hget]; cases c v <;> [exact ih₂ v S; exact ih₁ v S]
  | goto l => simp [liftStmt, TM2.stepAux, liftCfg, hget]
  | halt => cases onHalt <;> rfl

lemma iterate_liftStmt {K K' : Type} [DecidableEq K] [DecidableEq K']
    {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
    (getσ : σ' → σ) (setσ : σ' → σ → σ') (mkσ : σ → σ')
    (hget : ∀ v, getσ (mkσ v) = v) (hset : ∀ v w, setσ (mkσ v) w = mkσ w)
    (mkStk : (∀ k, List (Γ' (injK k))) → ∀ k', List (Γ' k'))
    (hgetStk : ∀ S k, mkStk S (injK k) = S k)
    (hupdStk : ∀ S k u, z0 (mkStk S) (injK k) u = mkStk (z0 S k u))
    (M₀ : Λ → TM2.Stmt (fun k ↦ Γ' (injK k)) Λ σ) (M' : Λ' → TM2.Stmt Γ' Λ' σ')
    (hM : ∀ l, M' (injΛ l) = liftStmt injK injΛ onHalt getσ setσ (M₀ l))
    (t : ℕ) {c c' : TM2.Cfg (fun k ↦ Γ' (injK k)) Λ σ}
    (ht : (flip bind (TM2.step M₀))^[t] (some c) = some c') :
    (flip bind (TM2.step M'))^[t] (some (liftCfg injK injΛ onHalt mkσ mkStk c)) =
      some (liftCfg injK injΛ onHalt mkσ mkStk c') := by
  induction t generalizing c with
  | zero => obtain rfl : c = c' := q4 ht; rfl
  | succ t ih =>
    rcases c with ⟨_ | l, v, S⟩
    · rw [za] at ht
      change (flip bind (TM2.step M₀))^[t] none = some c' at ht
      rw [iterate_bind_none] at ht; cases ht
    · have hstep₀ : TM2.step M₀ ⟨some l, v, S⟩ = some (TM2.stepAux (M₀ l) v S) := rfl
      rw [iterate_bind_some_step _ t hstep₀] at ht
      have hstep : TM2.step M' (liftCfg injK injΛ onHalt mkσ mkStk ⟨some l, v, S⟩) =
          some (liftCfg injK injΛ onHalt mkσ mkStk (TM2.stepAux (M₀ l) v S)) := by
        change some (TM2.stepAux (M' (injΛ l)) (mkσ v) (mkStk S)) = _
        rw [hM l, stepAux_liftStmt injK injΛ onHalt getσ setσ mkσ hget hset mkStk hgetStk hupdStk]
      rw [iterate_bind_some_step _ t hstep]; exact ih ht

def transferStmt {K' : Type} {Γ' : K' → Type} {Λ' σ' : Type}
    (kSrc kDst : K') (tr : Γ' kSrc → Γ' kDst)
    (getOpt : σ' → Option (Γ' kDst)) (setOpt : Option (Γ' kDst) → σ') (v₀ : σ')
    (lLoop : Λ') (onEmpty : Option Λ') (dOpt : Option (Γ' kDst)) : TM2.Stmt Γ' Λ' σ' :=
  match dOpt with
  | none => match onEmpty with | some l => .goto (fun _ ↦ l) | none => .halt
  | some d =>
    .pop kSrc (fun _ o ↦ setOpt (o.map tr))
      (.branch (fun s ↦ (getOpt s).isSome)
        (.push kDst (fun s ↦ (getOpt s).getD d) (.load (fun _ ↦ v₀) (.goto fun _ ↦ lLoop)))
        (.load (fun _ ↦ v₀) (match onEmpty with | some l => .goto (fun _ ↦ l) | none => .halt)))

lemma exists_iterate_transferStmt {K' : Type} [DecidableEq K'] {Γ' : K' → Type}
    {Λ' σ' : Type} (M : Λ' → TM2.Stmt Γ' Λ' σ')
    (kSrc kDst : K') (hne : kSrc ≠ kDst) (tr : Γ' kSrc → Γ' kDst)
    (getOpt : σ' → Option (Γ' kDst)) (setOpt : Option (Γ' kDst) → σ') (v₀ : σ')
    (hget_some : ∀ x, getOpt (setOpt (some x)) = some x) (hget_none : getOpt (setOpt none) = none)
    (lLoop : Λ') (onEmpty : Option Λ') (dOpt : Option (Γ' kDst))
    (hdOpt : ∀ _ : Γ' kDst, dOpt.isSome)
    (hM : M lLoop = transferStmt kSrc kDst tr getOpt setOpt v₀ lLoop onEmpty dOpt)
    (S₀ : ∀ k, List (Γ' k)) (u : List (Γ' kSrc)) (acc : List (Γ' kDst)) :
    ∃ s ≤ u.length + 1,
      (flip bind (TM2.step M))^[s]
        (some ⟨some lLoop, v₀, z0 (z0 S₀ kSrc u) kDst acc⟩) =
        some ⟨onEmpty, v₀,
          z0 (z0 S₀ kSrc []) kDst ((u.reverse.map tr) ++ acc)⟩ := by
  have hstk_eq : ∀ (a : List (Γ' kSrc)) (b : List (Γ' kDst)) (k : K'),
      z0 (z0 (z0 S₀ kSrc a) kDst b) kSrc a.tail k =
        z0 (z0 S₀ kSrc a.tail) kDst b k := fun a b k ↦ by
    by_cases hk1 : k = kSrc
    · subst hk1; simp [hne]
    · by_cases hk2 : k = kDst <;> [ (subst hk2; simp [hk1]); simp [hk1, hk2] ]
  rcases hd : dOpt with _ | d
  · cases u with
    | nil =>
      cases acc with
      | nil =>
        refine exists_iterate_step ?_ ⟨0, z5 _, rfl⟩
        change some (TM2.stepAux (M lLoop) v₀ _) = _; rw [hM, hd]; cases onEmpty <;> rfl
      | cons y _ => have h := hdOpt y; rw [hd] at h; cases h
    | cons x _ => have h := hdOpt (tr x); rw [hd] at h; cases h
  · induction u generalizing acc with
    | nil =>
      refine exists_iterate_step ?_ ⟨0, z5 _, rfl⟩
      change some (TM2.stepAux (M lLoop) v₀ _) = _
      rw [hM, hd]; dsimp only [transferStmt, TM2.stepAux]
      rw [z1 hne, zl]
      simp only [List.head?_nil, Option.map_none, hget_none, Option.isSome_none, Bool.cond_false,
        jo, j0, js]
      cases onEmpty <;> exact congrArg some (cfg_ext rfl rfl (hstk_eq [] acc))
    | cons x xs ih =>
      rw [z9, z8, x5, x3,
        ze, j4, j0, zk]
      refine exists_iterate_step ?_ (ih (tr x :: acc))
      change some (TM2.stepAux (M lLoop) v₀ _) = _
      rw [hM, hd]; dsimp only [transferStmt, TM2.stepAux]
      rw [z1 hne, zl]
      simp only [qo, jc, hget_some, Option.isSome_some, Bool.cond_true,
        Option.getD_some]
      refine congrArg some (cfg_ext rfl rfl fun k ↦ ?_)
      dsimp only
      by_cases hk : k = kDst
      · subst hk
        rw [zl, zl, hstk_eq (x :: xs) acc k,
          zl]
      · rw [z1 hk, z1 hk, hstk_eq (x :: xs) acc k,
          z1 hk]; rfl

abbrev filterMapΓ (αΓ βΓ : Type) : Fin 3 → Type | 0 => αΓ | 1 | 2 => βΓ

def filterMapProg (αΓ βΓ : Type) (bOpt : Option βΓ) (p : αΓ → Option βΓ) :
    Bool → TM2.Stmt (filterMapΓ αΓ βΓ) Bool (Option (Option βΓ))
  | false =>
    match bOpt with
    | none =>
      .pop 0 (fun _ o ↦ o.map fun _ ↦ none)
        (.branch xj (.load (fun _ ↦ none) (.goto fun _ ↦ false))
          (.load (fun _ ↦ none) .halt))
    | some b₀ =>
      .pop 0 (fun _ o ↦ o.map p)
        (.branch xj
          (.branch (fun v ↦ (v.getD none).isSome)
            (.push 1 (fun v ↦ (v.getD none).getD b₀) (.load (fun _ ↦ none) (.goto fun _ ↦ false)))
            (.load (fun _ ↦ none) (.goto fun _ ↦ false)))
          (.load (fun _ ↦ none) (.goto fun _ ↦ true)))
  | true => transferStmt 1 2 id (fun v ↦ v.getD none) (fun o ↦ o.map some) none true none bOpt

def filterMapCfg (αΓ βΓ : Type) (l : Option Bool) (u₀ : List αΓ) (u₁ u₂ : List βΓ) :
    TM2.Cfg (filterMapΓ αΓ βΓ) Bool (Option (Option βΓ)) :=
  ⟨l, none, fun | 0 => u₀ | 1 => u₁ | 2 => u₂⟩

noncomputable def filterMapListComputableInPolyTime (αΓ βΓ : Type)
    [Fintype αΓ] [Fintype βΓ] (p : αΓ → Option βΓ) :
    TM2ComputableInPolyTime (id : List αΓ → List αΓ) (id : List βΓ → List βΓ)
      (List.filterMap p) where
  tm :=
    { K := Fin 3, k₀ := 0, k₁ := 2, Γ := filterMapΓ αΓ βΓ, Λ := Bool, main := false,
      σ := Option (Option βΓ), initialState := none,
      Γk₀Fin := inferInstanceAs (Fintype αΓ), m := filterMapProg αΓ βΓ (sampleOpt βΓ) p }
  inputAlphabet := Equiv.refl αΓ
  outputAlphabet := Equiv.refl βΓ
  time := zd 2 * zo + zd 2
  outputsFun L := by
    let bOpt := sampleOpt βΓ
    let prog := filterMapProg αΓ βΓ bOpt p
    have hev : ∃ s ≤ 2 * L.length + 2,
        (flip bind (TM2.step prog))^[s] (some (filterMapCfg αΓ βΓ (some false) L [] [])) =
          some (filterMapCfg αΓ βΓ none [] [] (L.filterMap p)) := by
      rcases hb : bOpt with _ | b₀
      · have hp_none : ∀ a, p a = none := fun a ↦ by
          rcases hpa : p a with _ | b; · rfl
          have h := sampleOpt_isSome b; change bOpt.isSome = true at h; rw [hb] at h; cases h
        have hflt : L.filterMap p = [] := by
          induction L with | nil => rfl | cons a _ ih => simp [hp_none a, ih]
        rw [hflt]
        have hclr : ∀ u : List αΓ, ∃ s ≤ u.length + 1,
            (flip bind (TM2.step prog))^[s] (some (filterMapCfg αΓ βΓ (some false) u [] [])) =
              some (filterMapCfg αΓ βΓ none [] [] []) := fun u ↦ by
          induction u with
          | nil =>
            refine exists_iterate_step ?_ ⟨0, z5 _, rfl⟩
            change some (TM2.stepAux (prog false) none _) = _
            simp only [prog, filterMapProg, hb, TM2.stepAux, filterMapCfg]
            exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
          | cons _ _ ih =>
            rw [z9, z8]
            refine exists_iterate_step ?_ ih
            change some (TM2.stepAux (prog false) none _) = _
            simp only [prog, filterMapProg, hb, TM2.stepAux, filterMapCfg]
            exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
        rcases hclr L with ⟨s, hs, h⟩; exact ⟨s, hs.trans (by omega), h⟩
      · have h1 : ∀ (u : List αΓ) (acc : List βΓ), ∃ s ≤ u.length + 1,
            (flip bind (TM2.step prog))^[s] (some (filterMapCfg αΓ βΓ (some false) u acc [])) =
              some (filterMapCfg αΓ βΓ (some true) [] ((u.filterMap p).reverse ++ acc) []) := by
          intro u; induction u with
          | nil =>
            intro acc; refine exists_iterate_step ?_ ⟨0, z5 _, rfl⟩
            change some (TM2.stepAux (prog false) none _) = _
            simp only [prog, filterMapProg, hb, TM2.stepAux, filterMapCfg, j1,
              jo, js]
            exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
          | cons a as ih =>
            intro acc; rw [z9, z8]
            rcases hpa : p a with _ | b
            · simp only [jz hpa]
              refine exists_iterate_step ?_ (ih acc)
              change some (TM2.stepAux (prog false) none _) = _
              dsimp only [prog, filterMapProg]
              rw [hb]
              dsimp only [TM2.stepAux, filterMapCfg, qo, jc]
              rw [hpa]
              exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
            · simp only [q8 hpa, x5, ze,
                zk]
              refine exists_iterate_step ?_ (ih (b :: acc))
              change some (TM2.stepAux (prog false) none _) = _
              dsimp only [prog, filterMapProg]
              rw [hb]
              dsimp only [TM2.stepAux, filterMapCfg, qo, jc]
              rw [hpa]
              exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
        have h1L := h1 L []; rw [zr] at h1L
        let emptyStk : ∀ k : Fin 3, List (filterMapΓ αΓ βΓ k) := fun _ ↦ []
        have hcfg_mid : filterMapCfg αΓ βΓ (some true) [] (L.filterMap p).reverse [] =
            ⟨some true, none,
              z0 (z0 emptyStk 1 (L.filterMap p).reverse) 2 []⟩ :=
          cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl
        rw [hcfg_mid] at h1L
        have h2 := exists_iterate_transferStmt prog 1 2 (by decide) id
          (fun v ↦ v.getD none) (fun o ↦ o.map some) none (fun _ ↦ rfl) rfl
          true none bOpt sampleOpt_isSome rfl emptyStk (L.filterMap p).reverse []
        rw [xd, x6, zr, zx] at h2
        have hcfg_end :
            (⟨none, none, z0 (z0 emptyStk 1 []) 2 (L.filterMap p)⟩ :
              TM2.Cfg (filterMapΓ αΓ βΓ) Bool (Option (Option βΓ))) =
            filterMapCfg αΓ βΓ none [] [] (L.filterMap p) :=
          cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl
        rw [hcfg_end] at h2
        rcases exists_iterate_trans h1L h2 with ⟨s, hs, htot⟩
        exact ⟨s, hs.trans (by have := ql p L; omega), htot⟩
    let instΓ0 : Fintype (filterMapΓ αΓ βΓ 0) := inferInstanceAs (Fintype αΓ)
    have hmapL : x9 (Equiv.refl αΓ).invFun L = L := x6 L
    have hmapOut : x9 (Equiv.refl βΓ).invFun (L.filterMap p) = L.filterMap p :=
      x6 (L.filterMap p)
    dsimp only [id_eq]
    rw [hmapL, hmapOut]
    refine TM2OutputsInTime.mono
      (@outputsInTimeOfExists (Fin 3) _ _ 0 2 (filterMapΓ αΓ βΓ) instΓ0 Bool _ false
        (Option (Option βΓ)) _ none prog (L : List (filterMapΓ αΓ βΓ 0))
        (L.filterMap p : List (filterMapΓ αΓ βΓ 2)) (2 * L.length + 2)
        (filterMapCfg αΓ βΓ (some false) L [] [])
        (filterMapCfg αΓ βΓ none [] [] (L.filterMap p))
        ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [exact (hi rfl).elim; rfl; rfl]⟩
        ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [rfl; rfl; exact (hi rfl).elim]⟩ hev) ?_
    simp

@[simp]
lemma filterMapListComputableInPolyTime_time (αΓ βΓ : Type)
    [Fintype αΓ] [Fintype βΓ] (p : αΓ → Option βΓ) :
    (filterMapListComputableInPolyTime αΓ βΓ p).time =
      zd 2 * zo + zd 2 := by rfl

noncomputable def fstComputableInPolyTime {α β αΓ βΓ : Type} [Fintype αΓ] [Fintype βΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) :
    TM2ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  let M := filterMapListComputableInPolyTime (αΓ ⊕ βΓ) αΓ Sum.getLeft?
  { tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet, time := M.time
    outputsFun := fun p ↦ by
      have hflt : (encodeProdList ea eb p).filterMap Sum.getLeft? = ea p.1 := by
        simp [encodeProdList_def, x0]
      simpa only [id_eq, hflt] using M.outputsFun (encodeProdList ea eb p) }

@[simp]
lemma fstComputableInPolyTime_time {α β αΓ βΓ : Type} [Fintype αΓ] [Fintype βΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) :
    (fstComputableInPolyTime ea eb).time =
      zd 2 * zo + zd 2 := by rfl

noncomputable def sndComputableInPolyTime {α β αΓ βΓ : Type} [Fintype αΓ] [Fintype βΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) :
    TM2ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  let M := filterMapListComputableInPolyTime (αΓ ⊕ βΓ) βΓ Sum.getRight?
  { tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet, time := M.time
    outputsFun := fun p ↦ by
      have hflt : (encodeProdList ea eb p).filterMap Sum.getRight? = eb p.2 := by
        simp [encodeProdList_def, x0]
      simpa only [id_eq, hflt] using M.outputsFun (encodeProdList ea eb p) }

@[simp]
lemma sndComputableInPolyTime_time {α β αΓ βΓ : Type} [Fintype αΓ] [Fintype βΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) :
    (sndComputableInPolyTime ea eb).time =
      zd 2 * zo + zd 2 := by rfl

end Turing

namespace Computability

open Turing

theorem computableInPolyTime_id {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) :
    ComputableInPolyTime ea ea id := by
  let _ := zz αΓ
  exact ⟨idComputableInPolyTime ea⟩

theorem computableInPolyTime_const {α β αΓ βΓ : Type} [Finite αΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) (b₀ : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b₀) := by
  let _ := zz αΓ
  exact ⟨constComputableInPolyTime ea eb b₀⟩

theorem computableInPolyTime_fst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := by
  let _ := zz αΓ
  let _ := zz βΓ
  exact ⟨fstComputableInPolyTime ea eb⟩

theorem computableInPolyTime_snd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := by
  let _ := zz αΓ
  let _ := zz βΓ
  exact ⟨sndComputableInPolyTime ea eb⟩

end Computability

end

end PLM33

section PLM34

section

namespace Turing

open Computability StateTransition

abbrev CompK (K₁ K₂ : Type) := (K₁ ⊕ K₂) ⊕ Unit

abbrev CompΛ (Λ₁ Λ₂ : Type) := (Λ₁ ⊕ Λ₂) ⊕ Bool

abbrev compΓ {K₁ K₂ : Type} (Γ₁ : K₁ → Type) (Γ₂ : K₂ → Type) (βΓ : Type) :
    CompK K₁ K₂ → Type
  | .inl (.inl k) => Γ₁ k | .inl (.inr k) => Γ₂ k | .inr () => βΓ

noncomputable def TM2ComputableInPolyTime.comp {α β γ αΓ βΓ γΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ} {f : α → β} {g : β → γ}
    (h₁ : TM2ComputableInPolyTime ea eb f) (h₂ : TM2ComputableInPolyTime eb ec g) :
    TM2ComputableInPolyTime ea ec (g ∘ f) := by
  let _ := h₁.tm.kDecidableEq; let _ := h₂.tm.kDecidableEq
  let _ := h₁.tm.kFin; let _ := h₂.tm.kFin
  let _ := h₁.tm.ΛFin; let _ := h₂.tm.ΛFin
  let _ := h₁.tm.σFin; let _ := h₂.tm.σFin
  let _ := h₁.tm.Γk₀Fin; let _ := h₂.tm.Γk₀Fin
  let _ : Fintype βΓ := x4 _ h₂.inputAlphabet
  let K' := CompK h₁.tm.K h₂.tm.K
  let Γ' := compΓ h₁.tm.Γ h₂.tm.Γ βΓ
  let Λ' := CompΛ h₁.tm.Λ h₂.tm.Λ
  let σ' := h₁.tm.σ × h₂.tm.σ × Option βΓ × Option (h₂.tm.Γ h₂.tm.k₀)
  let v₀ : σ' := (h₁.tm.initialState, h₂.tm.initialState, none, none)
  let injK₁ : h₁.tm.K → K' := Sum.inl ∘ Sum.inl
  let injK₂ : h₂.tm.K → K' := Sum.inl ∘ Sum.inr
  let injΛ₁ : h₁.tm.Λ → Λ' := Sum.inl ∘ Sum.inl
  let injΛ₂ : h₂.tm.Λ → Λ' := Sum.inl ∘ Sum.inr
  let prog : Λ' → TM2.Stmt Γ' Λ' σ' := fun
    | .inl (.inl l) =>
      liftStmt injK₁ injΛ₁ (some (.inr false)) (fun s ↦ s.1) (fun s v ↦ (v, s.2)) (h₁.tm.m l)
    | .inr false =>
      transferStmt (injK₁ h₁.tm.k₁) (.inr ()) h₁.outputAlphabet
        (fun s ↦ s.2.2.1) (fun o ↦ (h₁.tm.initialState, h₂.tm.initialState, o, none)) v₀
        (.inr false) (some (.inr true)) (sampleOpt βΓ)
    | .inr true =>
      transferStmt (.inr ()) (injK₂ h₂.tm.k₀) h₂.inputAlphabet.symm
        (fun s ↦ s.2.2.2) (fun o ↦ (h₁.tm.initialState, h₂.tm.initialState, none, o)) v₀
        (.inr true) (some (injΛ₂ h₂.tm.main)) (sampleOpt (h₂.tm.Γ h₂.tm.k₀))
    | .inl (.inr l) =>
      liftStmt injK₂ injΛ₂ none (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2)) (h₂.tm.m l)
  let B₁ := h₁.outputBoundPoly
  let pTime : Polynomial ℕ := h₁.time + zd 2 * B₁ + zd 2 + h₂.time.comp B₁
  let instΓk₀ : Fintype (Γ' (injK₁ h₁.tm.k₀)) := h₁.tm.Γk₀Fin
  refine
    { tm := { K := K', k₀ := injK₁ h₁.tm.k₀, k₁ := injK₂ h₂.tm.k₁, Γ := Γ',
              Λ := Λ', main := injΛ₁ h₁.tm.main, σ := σ', initialState := v₀,
              Γk₀Fin := instΓk₀, m := prog }
      inputAlphabet := h₁.inputAlphabet, outputAlphabet := h₂.outputAlphabet, time := pTime
      outputsFun := fun a ↦ ?_ }
  let in₁ := (ea a).map h₁.inputAlphabet.invFun
  let mid := eb (f a)
  let out₁ := mid.map h₁.outputAlphabet.invFun
  let in₂ := mid.map h₂.inputAlphabet.invFun
  let out₂ := (ec (g (f a))).map h₂.outputAlphabet.invFun
  let mkStk₁ : (∀ k, List (h₁.tm.Γ k)) → ∀ k', List (Γ' k') :=
    fun S ↦ fun | .inl (.inl k) => S k | .inl (.inr _) | .inr () => []
  let mkStk₂ : (∀ k, List (h₂.tm.Γ k)) → ∀ k', List (Γ' k') :=
    fun S ↦ fun | .inl (.inr k) => S k | .inl (.inl _) | .inr () => []
  let emptyStk : ∀ k', List (Γ' k') := fun _ ↦ []
  let init₁ : TM2.Cfg h₁.tm.Γ h₁.tm.Λ h₁.tm.σ := initList h₁.tm in₁
  let halt₁ : TM2.Cfg h₁.tm.Γ h₁.tm.Λ h₁.tm.σ := haltList h₁.tm out₁
  let init₂ : TM2.Cfg h₂.tm.Γ h₂.tm.Λ h₂.tm.σ := initList h₂.tm in₂
  let halt₂ : TM2.Cfg h₂.tm.Γ h₂.tm.Λ h₂.tm.σ := haltList h₂.tm out₂
  have hout₁ := h₁.outputsFun a
  have hp₁ : ∃ s ≤ h₁.time.eval (ea a).length,
      (flip bind (TM2.step prog))^[s]
        (some (liftCfg injK₁ injΛ₁ (some (.inr false))
          (fun v ↦ (v, h₂.tm.initialState, none, none)) mkStk₁ init₁)) =
        some (liftCfg injK₁ injΛ₁ (some (.inr false))
          (fun v ↦ (v, h₂.tm.initialState, none, none)) mkStk₁ halt₁) :=
    ⟨hout₁.steps, hout₁.steps_le_m, iterate_liftStmt injK₁ injΛ₁ (some (.inr false))
      (fun s ↦ s.1) (fun s v ↦ (v, s.2)) (fun v ↦ (v, h₂.tm.initialState, none, none))
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) mkStk₁ (fun _ _ ↦ rfl)
      (fun S k u ↦ by
        funext j; rcases j with ((k' | _) | ⟨⟩)
        · by_cases hk : k' = k
          · subst hk; simp [mkStk₁, injK₁]
          · rw [z1 (a := Sum.inl (Sum.inl k')) (a' := injK₁ k)
              (fun h ↦ hk (Sum.inl.inj (Sum.inl.inj h)))]
            simp [mkStk₁, hk]
        · rfl
        · rfl)
      (h₁.tm.m : h₁.tm.Λ → TM2.Stmt (fun k ↦ Γ' (injK₁ k)) h₁.tm.Λ h₁.tm.σ) prog (fun _ ↦ rfl)
      hout₁.steps
      (by exact hout₁.evals_in_steps)⟩
  have hcfg₁_end : liftCfg injK₁ injΛ₁ (some (.inr false))
      (fun v ↦ (v, h₂.tm.initialState, none, none)) mkStk₁ halt₁ =
      ⟨some (.inr false), v₀,
        z0 (z0 emptyStk (injK₁ h₁.tm.k₁) out₁) (.inr ()) []⟩ :=
    cfg_ext rfl rfl fun
      | .inl (.inl k) => by
        dsimp only [liftCfg, mkStk₁, halt₁, haltList, emptyStk]
        rw [z1 (fun h : Sum.inl (Sum.inl k) = Sum.inr () ↦ nomatch h)]
        by_cases hk : k = h₁.tm.k₁
        · subst hk; simp [injK₁]
        · rw [z1 (fun h : Sum.inl (Sum.inl k) = injK₁ h₁.tm.k₁ ↦
            hk (Sum.inl.inj (Sum.inl.inj h)))]; simp [hk]
      | .inl (.inr _) | .inr () => rfl
  rw [hcfg₁_end] at hp₁
  have hp_rev₁ := exists_iterate_transferStmt prog (injK₁ h₁.tm.k₁) (.inr ()) (fun h ↦ nomatch h)
    h₁.outputAlphabet (fun s ↦ s.2.2.1) (fun o ↦ (h₁.tm.initialState, h₂.tm.initialState, o, none))
    v₀ (fun _ ↦ rfl) rfl (.inr false) (some (.inr true)) (sampleOpt βΓ) sampleOpt_isSome rfl
    emptyStk (out₁ : List (Γ' (injK₁ h₁.tm.k₁))) ([] : List (Γ' (.inr ())))
  have hout₁_map : out₁.reverse.map h₁.outputAlphabet ++ [] = mid.reverse := by
    simp [out₁, ← j5]
  rw [hout₁_map] at hp_rev₁
  have hstk_mid :
      z0 (z0 emptyStk (injK₁ h₁.tm.k₁) []) (.inr ()) mid.reverse =
      z0 (z0 emptyStk (.inr ()) mid.reverse) (injK₂ h₂.tm.k₀) [] := by
    funext j; rcases j with ((k | k) | u)
    · rw [z1 (fun h : Sum.inl (Sum.inl k) = Sum.inr () ↦ nomatch h),
        z1 (fun h : Sum.inl (Sum.inl k) = injK₂ h₂.tm.k₀ ↦ nomatch h),
        z1 (fun h : Sum.inl (Sum.inl k) = Sum.inr () ↦ nomatch h)]
      by_cases hk : k = h₁.tm.k₁
      · subst hk; simp [emptyStk, injK₁]
      · rw [z1 (fun h : Sum.inl (Sum.inl k) = injK₁ h₁.tm.k₁ ↦
          hk (Sum.inl.inj (Sum.inl.inj h)))]
    · rw [z1 (fun h : Sum.inl (Sum.inr k) = Sum.inr () ↦ nomatch h),
        z1 (fun h : Sum.inl (Sum.inr k) = injK₁ h₁.tm.k₁ ↦ nomatch h)]
      by_cases hk : k = h₂.tm.k₀
      · subst hk; simp [emptyStk, injK₂]
      · rw [z1 (fun h : Sum.inl (Sum.inr k) = injK₂ h₂.tm.k₀ ↦
          hk (Sum.inr.inj (Sum.inl.inj h)))]; rfl
    · cases u
      rw [zl,
        z1 (a := (Sum.inr () : K')) (a' := injK₂ h₂.tm.k₀)
          (fun h ↦ nomatch h),
        zl]
  rw [hstk_mid] at hp_rev₁
  have hp_rev₂ := exists_iterate_transferStmt prog (.inr ()) (injK₂ h₂.tm.k₀) (fun h ↦ nomatch h)
    h₂.inputAlphabet.symm (fun s ↦ s.2.2.2)
    (fun o ↦ (h₁.tm.initialState, h₂.tm.initialState, none, o))
    v₀ (fun _ ↦ rfl) rfl (.inr true) (some (injΛ₂ h₂.tm.main)) (sampleOpt (h₂.tm.Γ h₂.tm.k₀))
    sampleOpt_isSome rfl emptyStk (mid.reverse : List (Γ' (.inr ())))
    ([] : List (Γ' (injK₂ h₂.tm.k₀)))
  have hmid_map : mid.reverse.reverse.map h₂.inputAlphabet.symm ++ [] = in₂ := by simp [in₂]
  rw [hmid_map] at hp_rev₂
  have hcfg₂_start :
      (⟨some (injΛ₂ h₂.tm.main), v₀,
        z0 (z0 emptyStk (.inr ()) []) (injK₂ h₂.tm.k₀) in₂⟩ :
        TM2.Cfg Γ' Λ' σ') =
      liftCfg injK₂ injΛ₂ none (fun v ↦ (h₁.tm.initialState, v, none, none)) mkStk₂ init₂ :=
    cfg_ext rfl rfl fun
      | .inl (.inl _) | .inr () => rfl
      | .inl (.inr k) => by
        dsimp only [liftCfg, mkStk₂, init₂, initList, emptyStk]
        by_cases hk : k = h₂.tm.k₀
        · subst hk; simp [injK₂]
        · rw [z1 (fun h : Sum.inl (Sum.inr k) = injK₂ h₂.tm.k₀ ↦
            hk (Sum.inr.inj (Sum.inl.inj h))),
            z1 (fun h : Sum.inl (Sum.inr k) = Sum.inr () ↦ nomatch h)]
          simp [hk]
  rw [hcfg₂_start] at hp_rev₂
  have hout₂ := h₂.outputsFun (f a)
  have hp₂ : ∃ s ≤ h₂.time.eval mid.length,
      (flip bind (TM2.step prog))^[s]
        (some (liftCfg injK₂ injΛ₂ none
          (fun v ↦ (h₁.tm.initialState, v, none, none)) mkStk₂ init₂)) =
        some (liftCfg injK₂ injΛ₂ none
          (fun v ↦ (h₁.tm.initialState, v, none, none)) mkStk₂ halt₂) :=
    ⟨hout₂.steps, hout₂.steps_le_m, iterate_liftStmt injK₂ injΛ₂ none
      (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2)) (fun v ↦ (h₁.tm.initialState, v, none, none))
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) mkStk₂ (fun _ _ ↦ rfl)
      (fun S k u ↦ by
        funext j; rcases j with ((_ | k') | ⟨⟩)
        · rfl
        · by_cases hk : k' = k
          · subst hk; simp [mkStk₂, injK₂]
          · rw [z1 (a := Sum.inl (Sum.inr k')) (a' := injK₂ k)
              (fun h ↦ hk (Sum.inr.inj (Sum.inl.inj h)))]
            simp [mkStk₂, hk]
        · rfl)
      (h₂.tm.m : h₂.tm.Λ → TM2.Stmt (fun k ↦ Γ' (injK₂ k)) h₂.tm.Λ h₂.tm.σ) prog (fun _ ↦ rfl)
      hout₂.steps
      (by exact hout₂.evals_in_steps)⟩
  have hev_final : ∃ s ≤ pTime.eval (ea a).length,
      (flip bind (TM2.step prog))^[s]
        (some (liftCfg injK₁ injΛ₁ (some (.inr false))
          (fun v ↦ (v, h₂.tm.initialState, none, none)) mkStk₁ init₁)) =
        some (liftCfg injK₂ injΛ₂ none
          (fun v ↦ (h₁.tm.initialState, v, none, none)) mkStk₂ halt₂) := by
    rcases exists_iterate_trans (exists_iterate_trans (exists_iterate_trans hp₁ hp_rev₁) hp_rev₂)
      hp₂ with ⟨s, hs, hev⟩
    have hmid_le : mid.length ≤ B₁.eval (ea a).length := h₁.length_output_le a
    have ht2_le : h₂.time.eval mid.length ≤ (h₂.time.comp B₁).eval (ea a).length := by
      rw [qv]; exact h₂.time.monotone_eval_nat hmid_le
    have hout₁_len : out₁.length = mid.length := by simp [out₁]
    have hmrev_len : mid.reverse.length = mid.length := zx
    refine ⟨s, hs.trans ?_, hev⟩
    simp only [pTime, xp, q9, qe]; omega
  refine @outputsInTimeOfExists K' _ _ (injK₁ h₁.tm.k₀) (injK₂ h₂.tm.k₁) Γ' instΓk₀ Λ' _
    (injΛ₁ h₁.tm.main) σ' _ v₀ prog (in₁ : List (Γ' (injK₁ h₁.tm.k₀)))
    (out₂ : List (Γ' (injK₂ h₂.tm.k₁))) (pTime.eval (ea a).length)
    (liftCfg injK₁ injΛ₁ (some (.inr false))
      (fun v ↦ (v, h₂.tm.initialState, none, none)) mkStk₁ init₁)
    (liftCfg injK₂ injΛ₂ none
      (fun v ↦ (h₁.tm.initialState, v, none, none)) mkStk₂ halt₂)
    ⟨rfl, rfl, by simp [liftCfg, mkStk₁, init₁, initList, injK₁], fun j hj ↦ ?_⟩
    ⟨rfl, rfl, by simp [liftCfg, mkStk₂, halt₂, haltList, injK₂], fun j hj ↦ ?_⟩ hev_final
  · rcases j with ((k | _) | ⟨⟩)
    · simp [liftCfg, mkStk₁, init₁, initList, show k ≠ h₁.tm.k₀ from fun h ↦ hj (h ▸ rfl)]
    · rfl
    · rfl
  · rcases j with ((_ | k) | ⟨⟩)
    · rfl
    · simp [liftCfg, mkStk₂, halt₂, haltList, show k ≠ h₂.tm.k₁ from fun h ↦ hj (h ▸ rfl)]
    · rfl

abbrev ProdK (K₁ K₂ : Type) := (K₁ ⊕ K₂) ⊕ Fin 6

abbrev ProdΛ (Λ₁ Λ₂ : Type) := (Λ₁ ⊕ Λ₂) ⊕ Fin 7

abbrev prodΓ {K₁ K₂ : Type} (Γ₁ : K₁ → Type) (Γ₂ : K₂ → Type)
    (αΓ βΓ γΓ : Type) : ProdK K₁ K₂ → Type
  | .inl (.inl k) => Γ₁ k
  | .inl (.inr k) => Γ₂ k
  | .inr 0 | .inr 1 | .inr 2 => αΓ
  | .inr 3 => βΓ
  | .inr 4 => γΓ
  | .inr 5 => βΓ ⊕ γΓ

abbrev ProdScratch (αΓ Γ₁₀ Γ₂₀ βΓ γΓ : Type) :=
  Option (αΓ ⊕ Γ₁₀ ⊕ Γ₂₀ ⊕ βΓ ⊕ γΓ ⊕ (βΓ ⊕ γΓ))

noncomputable def TM2ComputableInPolyTime.prodMk {α β γ αΓ βΓ γΓ : Type}
    [Fintype βΓ] [Fintype γΓ] {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
    {f₁ : α → β} {f₂ : α → γ}
    (h₁ : TM2ComputableInPolyTime ea eb f₁) (h₂ : TM2ComputableInPolyTime ea ec f₂) :
    TM2ComputableInPolyTime ea (encodeProdList eb ec) (fun a ↦ (f₁ a, f₂ a)) := by
  let _ := h₁.tm.kDecidableEq; let _ := h₂.tm.kDecidableEq
  let _ := h₁.tm.kFin; let _ := h₂.tm.kFin
  let _ := h₁.tm.ΛFin; let _ := h₂.tm.ΛFin
  let _ := h₁.tm.σFin; let _ := h₂.tm.σFin
  let _ := h₁.tm.Γk₀Fin; let _ := h₂.tm.Γk₀Fin
  let _ : Fintype αΓ := x4 _ h₁.inputAlphabet
  let K' := ProdK h₁.tm.K h₂.tm.K
  let Γ' := prodΓ h₁.tm.Γ h₂.tm.Γ αΓ βΓ γΓ
  let Λ' := ProdΛ h₁.tm.Λ h₂.tm.Λ
  let Scratch := ProdScratch αΓ (h₁.tm.Γ h₁.tm.k₀) (h₂.tm.Γ h₂.tm.k₀) βΓ γΓ
  let σ' := h₁.tm.σ × h₂.tm.σ × Scratch
  let v₀ : σ' := (h₁.tm.initialState, h₂.tm.initialState, none)
  let mkScr : Scratch → σ' := fun x ↦ (h₁.tm.initialState, h₂.tm.initialState, x)
  let injK₁ : h₁.tm.K → K' := Sum.inl ∘ Sum.inl
  let injK₂ : h₂.tm.K → K' := Sum.inl ∘ Sum.inr
  let injΛ₁ : h₁.tm.Λ → Λ' := Sum.inl ∘ Sum.inl
  let injΛ₂ : h₂.tm.Λ → Λ' := Sum.inl ∘ Sum.inr
  let prog : Λ' → TM2.Stmt Γ' Λ' σ' := fun
    | .inr 0 =>
      match sampleOpt αΓ with
      | none => .goto (fun _ ↦ .inr 1)
      | some d =>
        .pop (.inr 0) (fun _ o ↦ mkScr (o.map Sum.inl))
          (.branch (fun s ↦ match s.2.2 with | some (.inl _) => true | _ => false)
            (.push (.inr 1) (fun s ↦ match s.2.2 with | some (.inl a) => a | _ => d)
              (.push (.inr 2) (fun s ↦ match s.2.2 with | some (.inl a) => a | _ => d)
                (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 0))))
            (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 1)))
    | .inr 1 =>
      transferStmt (.inr 1) (injK₁ h₁.tm.k₀) h₁.inputAlphabet.symm
        (fun s ↦ match s.2.2 with | some (.inr (.inl x)) => some x | _ => none)
        (fun o ↦ mkScr (o.map (Sum.inr ∘ Sum.inl))) v₀
        (.inr 1) (some (injΛ₁ h₁.tm.main)) (sampleOpt (h₁.tm.Γ h₁.tm.k₀))
    | .inl (.inl l) =>
      liftStmt injK₁ injΛ₁ (some (.inr 2)) (fun s ↦ s.1) (fun s v ↦ (v, s.2)) (h₁.tm.m l)
    | .inr 2 =>
      transferStmt (injK₁ h₁.tm.k₁) (.inr 3) h₁.outputAlphabet
        (fun s ↦ match s.2.2 with | some (.inr (.inr (.inr (.inl b)))) => some b | _ => none)
        (fun o ↦ mkScr (o.map fun b ↦ .inr (.inr (.inr (.inl b))))) v₀
        (.inr 2) (some (.inr 3)) (sampleOpt βΓ)
    | .inr 3 =>
      transferStmt (.inr 2) (injK₂ h₂.tm.k₀) h₂.inputAlphabet.symm
        (fun s ↦ match s.2.2 with | some (.inr (.inr (.inl x))) => some x | _ => none)
        (fun o ↦ mkScr (o.map fun x ↦ .inr (.inr (.inl x)))) v₀
        (.inr 3) (some (injΛ₂ h₂.tm.main)) (sampleOpt (h₂.tm.Γ h₂.tm.k₀))
    | .inl (.inr l) =>
      liftStmt injK₂ injΛ₂ (some (.inr 4))
        (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2)) (h₂.tm.m l)
    | .inr 4 =>
      transferStmt (injK₂ h₂.tm.k₁) (.inr 4) h₂.outputAlphabet
        (fun s ↦ match s.2.2 with
          | some (.inr (.inr (.inr (.inr (.inl c))))) => some c | _ => none)
        (fun o ↦ mkScr (o.map fun c ↦ .inr (.inr (.inr (.inr (.inl c)))))) v₀
        (.inr 4) (some (.inr 5)) (sampleOpt γΓ)
    | .inr 5 =>
      transferStmt (.inr 4) (.inr 5) Sum.inr
        (fun s ↦ match s.2.2 with
          | some (.inr (.inr (.inr (.inr (.inr u))))) => some u | _ => none)
        (fun o ↦ mkScr (o.map fun u ↦ .inr (.inr (.inr (.inr (.inr u)))))) v₀
        (.inr 5) (some (.inr 6)) (sampleOpt (βΓ ⊕ γΓ))
    | .inr 6 =>
      transferStmt (.inr 3) (.inr 5) Sum.inl
        (fun s ↦ match s.2.2 with
          | some (.inr (.inr (.inr (.inr (.inr u))))) => some u | _ => none)
        (fun o ↦ mkScr (o.map fun u ↦ .inr (.inr (.inr (.inr (.inr u)))))) v₀
        (.inr 6) none (sampleOpt (βΓ ⊕ γΓ))
  let B₁ := h₁.outputBoundPoly
  let B₂ := h₂.outputBoundPoly
  let pTime : Polynomial ℕ :=
    zd 3 * zo + zd 7 + h₁.time + h₂.time +
      zd 2 * B₁ + zd 2 * B₂
  refine
    { tm := { K := K', k₀ := .inr 0, k₁ := .inr 5, Γ := Γ', Λ := Λ', main := .inr 0,
              σ := σ', initialState := v₀, Γk₀Fin := inferInstanceAs (Fintype αΓ), m := prog }
      inputAlphabet := Equiv.refl αΓ, outputAlphabet := Equiv.refl (βΓ ⊕ γΓ), time := pTime
      outputsFun := fun a ↦ ?_ }
  let L := ea a
  let y₁ := eb (f₁ a)
  let y₂ := ec (f₂ a)
  let in₁ := L.map h₁.inputAlphabet.invFun
  let out₁ := y₁.map h₁.outputAlphabet.invFun
  let in₂ := L.map h₂.inputAlphabet.invFun
  let out₂ := y₂.map h₂.outputAlphabet.invFun
  let emptyStk : ∀ k', List (Γ' k') := fun _ ↦ []
  let init₁ : TM2.Cfg h₁.tm.Γ h₁.tm.Λ h₁.tm.σ := initList h₁.tm in₁
  let halt₁ : TM2.Cfg h₁.tm.Γ h₁.tm.Λ h₁.tm.σ := haltList h₁.tm out₁
  let init₂ : TM2.Cfg h₂.tm.Γ h₂.tm.Λ h₂.tm.σ := initList h₂.tm in₂
  let halt₂ : TM2.Cfg h₂.tm.Γ h₂.tm.Λ h₂.tm.σ := haltList h₂.tm out₂
  let instΓ0 : Fintype (Γ' (.inr 0)) := inferInstanceAs (Fintype αΓ)
  have hmap_in : x9 (Equiv.refl αΓ).invFun (ea a) = L := x6 L
  have hmap_out : x9 (Equiv.refl (βΓ ⊕ γΓ)).invFun (encodeProdList eb ec (f₁ a, f₂ a)) =
      y₁.map Sum.inl ++ y₂.map Sum.inr := by
    rw [encodeProdList_apply]; exact x6 _
  rw [hmap_in, hmap_out]
  have hp0 : ∃ s ≤ L.length + 1,
      (flip bind (TM2.step prog))^[s]
        (some ⟨some (.inr 0), v₀, z0 emptyStk (.inr 0) (L : List (Γ' (.inr 0)))⟩) =
        some ⟨some (.inr 1), v₀,
          z0 (z0 emptyStk (.inr 2) (L.reverse : List (Γ' (.inr 2))))
            (.inr 1) (L.reverse : List (Γ' (.inr 1)))⟩ := by
    rcases ha : sampleOpt αΓ with _ | d
    · cases hL : L with
      | nil =>
        refine exists_iterate_step ?_ ⟨0, z5 _, rfl⟩
        change some (TM2.stepAux (prog (.inr 0)) v₀ _) = _
        simp only [prog, ha, TM2.stepAux]
        exact congrArg some (cfg_ext rfl rfl fun j ↦ by
          rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> rfl)])
      | cons x _ => have h := sampleOpt_isSome x; rw [ha] at h; cases h
    · have hdup : ∀ (u r₁ r₂ : List αΓ), ∃ s ≤ u.length + 1,
          (flip bind (TM2.step prog))^[s]
            (some ⟨some (.inr 0), v₀,
              z0 (z0 (z0 emptyStk (.inr 0) u) (.inr 2) r₂)
                (.inr 1) r₁⟩) =
            some ⟨some (.inr 1), v₀,
              z0 (z0 emptyStk (.inr 2) (u.reverse ++ r₂))
                (.inr 1) (u.reverse ++ r₁)⟩ := by
        intro u; induction u with
        | nil =>
          intro r₁ r₂; refine exists_iterate_step ?_ ⟨0, z5 _, rfl⟩
          change some (TM2.stepAux (prog (.inr 0)) v₀ _) = _
          simp only [prog, ha, TM2.stepAux, mkScr, v₀]
          exact congrArg some (cfg_ext rfl rfl fun j ↦ by
            rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> rfl)])
        | cons x xs ih =>
          intro r₁ r₂
          rw [z9, z8, x5, ze,
            zk, ze, zk]
          refine exists_iterate_step ?_ (ih (x :: r₁) (x :: r₂))
          change some (TM2.stepAux (prog (.inr 0)) v₀ _) = _
          simp only [prog, ha, TM2.stepAux, mkScr, v₀]
          exact congrArg some (cfg_ext rfl rfl fun j ↦ by
            rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> rfl)])
      have h0eq : z0 emptyStk (.inr 0) (L : List (Γ' (.inr 0))) =
          z0 (z0 (z0 emptyStk (.inr 0) L) (.inr 2) [])
            (.inr 1) [] :=
        funext fun j ↦ by rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> rfl)]
      rw [h0eq]; simpa only [zr] using hdup L [] []
  let base₂ := z0 emptyStk (.inr 2) (L.reverse : List (Γ' (.inr 2)))
  have hp0_eq : z0 base₂ (.inr 1) (L.reverse : List (Γ' (.inr 1))) =
      z0 (z0 base₂ (.inr 1) (L.reverse : List (Γ' (.inr 1))))
        (injK₁ h₁.tm.k₀) [] := by
    funext j; rcases j with ((k | _) | j)
    · by_cases hk : k = h₁.tm.k₀ <;> [subst hk; skip] <;> simp [base₂, emptyStk, injK₁, *]
    · rfl
    · fin_cases j <;> rfl
  rw [hp0_eq] at hp0
  have hp1 := exists_iterate_transferStmt prog (.inr 1) (injK₁ h₁.tm.k₀) (fun h ↦ nomatch h)
    h₁.inputAlphabet.symm
    (fun s ↦ match s.2.2 with | some (.inr (.inl x)) => some x | _ => none)
    (fun o ↦ mkScr (o.map (Sum.inr ∘ Sum.inl))) v₀ (fun _ ↦ rfl) rfl
    (.inr 1) (some (injΛ₁ h₁.tm.main)) (sampleOpt (h₁.tm.Γ h₁.tm.k₀)) sampleOpt_isSome rfl
    base₂ (L.reverse : List (Γ' (.inr 1))) ([] : List (Γ' (injK₁ h₁.tm.k₀)))
  have hin₁_eq : L.reverse.reverse.map h₁.inputAlphabet.symm ++ [] = in₁ := by simp [in₁]
  rw [hin₁_eq, zx] at hp1
  let mkStk₁ : (∀ k, List (h₁.tm.Γ k)) → ∀ k', List (Γ' k') := fun S ↦ fun
    | .inl (.inl k) => S k
    | .inr 2 => L.reverse
    | .inl (.inr _) | .inr 0 | .inr 1 | .inr 3 | .inr 4 | .inr 5 => []
  have hcfg₁_in :
      (⟨some (injΛ₁ h₁.tm.main), v₀,
        z0 (z0 base₂ (.inr 1) []) (injK₁ h₁.tm.k₀) in₁⟩ :
        TM2.Cfg Γ' Λ' σ') =
      liftCfg injK₁ injΛ₁ (some (.inr 2)) (fun v ↦ (v, h₂.tm.initialState, none)) mkStk₁ init₁ := by
    refine cfg_ext rfl rfl fun j ↦ ?_
    rcases j with ((k | _) | j)
    · dsimp only [liftCfg, mkStk₁, init₁, initList, base₂, emptyStk, injK₁, z4]
      by_cases hk : k = h₁.tm.k₀ <;> [subst hk; skip] <;> simp [*]
    · rfl
    · fin_cases j <;> rfl
  rw [hcfg₁_in] at hp1
  have hout₁ := h₁.outputsFun a
  have hp2 : ∃ s ≤ h₁.time.eval L.length,
      (flip bind (TM2.step prog))^[s]
        (some (liftCfg injK₁ injΛ₁ (some (.inr 2))
          (fun v ↦ (v, h₂.tm.initialState, none)) mkStk₁ init₁)) =
        some (liftCfg injK₁ injΛ₁ (some (.inr 2))
          (fun v ↦ (v, h₂.tm.initialState, none)) mkStk₁ halt₁) :=
    ⟨hout₁.steps, hout₁.steps_le_m, iterate_liftStmt injK₁ injΛ₁ (some (.inr 2))
      (fun s ↦ s.1) (fun s v ↦ (v, s.2)) (fun v ↦ (v, h₂.tm.initialState, none))
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) mkStk₁ (fun _ _ ↦ rfl)
      (fun S k u ↦ by
        funext j; rcases j with ((k' | _) | j)
        · by_cases hk : k' = k
          · subst hk; simp [mkStk₁, injK₁]
          · rw [z1 (a := Sum.inl (Sum.inl k')) (a' := injK₁ k)
              (fun h ↦ hk (Sum.inl.inj (Sum.inl.inj h)))]; simp [mkStk₁, hk]
        · rfl
        · fin_cases j <;> rfl)
      (h₁.tm.m : h₁.tm.Λ → TM2.Stmt (fun k ↦ Γ' (injK₁ k)) h₁.tm.Λ h₁.tm.σ) prog (fun _ ↦ rfl)
      hout₁.steps
      (by exact hout₁.evals_in_steps)⟩
  have hcfg₁_out : liftCfg injK₁ injΛ₁ (some (.inr 2))
      (fun v ↦ (v, h₂.tm.initialState, none)) mkStk₁ halt₁ =
      ⟨some (.inr 2), v₀,
        z0 (z0 base₂ (injK₁ h₁.tm.k₁) out₁) (.inr 3) []⟩ := by
    refine cfg_ext rfl rfl fun j ↦ ?_
    rcases j with ((k | _) | j)
    · change (liftCfg injK₁ injΛ₁ (some (.inr 2))
          (fun v ↦ (v, h₂.tm.initialState, none)) mkStk₁ halt₁).stk (Sum.inl (Sum.inl k)) =
        z0 (z0 base₂ (injK₁ h₁.tm.k₁) out₁) (.inr 3) []
          (Sum.inl (Sum.inl k))
      dsimp only [liftCfg, mkStk₁, halt₁, haltList, base₂, emptyStk]
      rw [z1 (a := (Sum.inl (Sum.inl k) : K')) (a' := (Sum.inr 3 : K'))
        (fun h ↦ nomatch h)]
      by_cases hk : k = h₁.tm.k₁
      · subst hk; simp [injK₁]
      · rw [z1 (a := (Sum.inl (Sum.inl k) : K')) (a' := injK₁ h₁.tm.k₁)
          (fun h ↦ hk (Sum.inl.inj (Sum.inl.inj h))),
          z1 (a := (Sum.inl (Sum.inl k) : K')) (a' := (Sum.inr 2 : K'))
          (fun h ↦ nomatch h)]
        simp [hk]
    · rfl
    · fin_cases j <;> rfl
  rw [hcfg₁_out] at hp2
  have hp3 := exists_iterate_transferStmt prog (injK₁ h₁.tm.k₁) (.inr 3) (fun h ↦ nomatch h)
    h₁.outputAlphabet
    (fun s ↦ match s.2.2 with | some (.inr (.inr (.inr (.inl b)))) => some b | _ => none)
    (fun o ↦ mkScr (o.map fun b ↦ .inr (.inr (.inr (.inl b))))) v₀ (fun _ ↦ rfl) rfl
    (.inr 2) (some (.inr 3)) (sampleOpt βΓ) sampleOpt_isSome rfl
    base₂ (out₁ : List (Γ' (injK₁ h₁.tm.k₁))) ([] : List (Γ' (.inr 3)))
  have hy₁_eq : out₁.reverse.map h₁.outputAlphabet ++ [] = y₁.reverse := by
    simp [out₁, ← j5]
  rw [hy₁_eq] at hp3
  let baseOut₁ := z0 emptyStk (.inr 3) (y₁.reverse : List (Γ' (.inr 3)))
  have hstk_34 :
      z0 (z0 base₂ (injK₁ h₁.tm.k₁) []) (.inr 3) y₁.reverse =
      z0 (z0 baseOut₁ (.inr 2) (L.reverse : List (Γ' (.inr 2))))
        (injK₂ h₂.tm.k₀) [] := by
    funext j; rcases j with ((k | k) | j)
    · by_cases hk : k = h₁.tm.k₁ <;> [subst hk; skip] <;>
        simp [base₂, baseOut₁, emptyStk, injK₁, injK₂, *]
    · by_cases hk : k = h₂.tm.k₀ <;> [subst hk; skip] <;>
        simp [base₂, baseOut₁, emptyStk, injK₁, injK₂, *]
    · fin_cases j <;> rfl
  rw [hstk_34] at hp3
  have hp4 := exists_iterate_transferStmt prog (.inr 2) (injK₂ h₂.tm.k₀) (fun h ↦ nomatch h)
    h₂.inputAlphabet.symm
    (fun s ↦ match s.2.2 with | some (.inr (.inr (.inl x))) => some x | _ => none)
    (fun o ↦ mkScr (o.map fun x ↦ .inr (.inr (.inl x)))) v₀ (fun _ ↦ rfl) rfl
    (.inr 3) (some (injΛ₂ h₂.tm.main)) (sampleOpt (h₂.tm.Γ h₂.tm.k₀)) sampleOpt_isSome rfl
    baseOut₁ (L.reverse : List (Γ' (.inr 2))) ([] : List (Γ' (injK₂ h₂.tm.k₀)))
  have hin₂_eq : L.reverse.reverse.map h₂.inputAlphabet.symm ++ [] = in₂ := by simp [in₂]
  rw [hin₂_eq, zx] at hp4
  let mkStk₂ : (∀ k, List (h₂.tm.Γ k)) → ∀ k', List (Γ' k') := fun S ↦ fun
    | .inl (.inr k) => S k
    | .inr 3 => y₁.reverse
    | .inl (.inl _) | .inr 0 | .inr 1 | .inr 2 | .inr 4 | .inr 5 => []
  have hcfg₂_in :
      (⟨some (injΛ₂ h₂.tm.main), v₀,
        z0 (z0 baseOut₁ (.inr 2) []) (injK₂ h₂.tm.k₀) in₂⟩ :
        TM2.Cfg Γ' Λ' σ') =
      liftCfg injK₂ injΛ₂ (some (.inr 4)) (fun v ↦ (h₁.tm.initialState, v, none)) mkStk₂ init₂ := by
    refine cfg_ext rfl rfl fun j ↦ ?_
    rcases j with ((_ | k) | j)
    · rfl
    · dsimp only [liftCfg, mkStk₂, init₂, initList, baseOut₁, emptyStk, injK₂, z4]
      by_cases hk : k = h₂.tm.k₀ <;> [subst hk; skip] <;> simp [*]
    · fin_cases j <;> rfl
  rw [hcfg₂_in] at hp4
  have hout₂ := h₂.outputsFun a
  have hp5 : ∃ s ≤ h₂.time.eval L.length,
      (flip bind (TM2.step prog))^[s]
        (some (liftCfg injK₂ injΛ₂ (some (.inr 4))
          (fun v ↦ (h₁.tm.initialState, v, none)) mkStk₂ init₂)) =
        some (liftCfg injK₂ injΛ₂ (some (.inr 4))
          (fun v ↦ (h₁.tm.initialState, v, none)) mkStk₂ halt₂) :=
    ⟨hout₂.steps, hout₂.steps_le_m, iterate_liftStmt injK₂ injΛ₂ (some (.inr 4))
      (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2)) (fun v ↦ (h₁.tm.initialState, v, none))
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) mkStk₂ (fun _ _ ↦ rfl)
      (fun S k u ↦ by
        funext j; rcases j with ((_ | k') | j)
        · rfl
        · by_cases hk : k' = k
          · subst hk; simp [mkStk₂, injK₂]
          · rw [z1 (a := Sum.inl (Sum.inr k')) (a' := injK₂ k)
              (fun h ↦ hk (Sum.inr.inj (Sum.inl.inj h)))]; simp [mkStk₂, hk]
        · fin_cases j <;> rfl)
      (h₂.tm.m : h₂.tm.Λ → TM2.Stmt (fun k ↦ Γ' (injK₂ k)) h₂.tm.Λ h₂.tm.σ) prog (fun _ ↦ rfl)
      hout₂.steps
      (by exact hout₂.evals_in_steps)⟩
  have hcfg₂_out : liftCfg injK₂ injΛ₂ (some (.inr 4))
      (fun v ↦ (h₁.tm.initialState, v, none)) mkStk₂ halt₂ =
      ⟨some (.inr 4), v₀,
        z0 (z0 baseOut₁ (injK₂ h₂.tm.k₁) out₂) (.inr 4) []⟩ := by
    refine cfg_ext rfl rfl fun j ↦ ?_
    rcases j with ((_ | k) | j)
    · rfl
    · change (liftCfg injK₂ injΛ₂ (some (.inr 4))
          (fun v ↦ (h₁.tm.initialState, v, none)) mkStk₂ halt₂).stk (Sum.inl (Sum.inr k)) =
        z0 (z0 baseOut₁ (injK₂ h₂.tm.k₁) out₂) (.inr 4) []
          (Sum.inl (Sum.inr k))
      dsimp only [liftCfg, mkStk₂, halt₂, haltList, baseOut₁, emptyStk]
      rw [z1 (a := (Sum.inl (Sum.inr k) : K')) (a' := (Sum.inr 4 : K'))
        (fun h ↦ nomatch h)]
      by_cases hk : k = h₂.tm.k₁
      · subst hk; simp [injK₂]
      · rw [z1 (a := (Sum.inl (Sum.inr k) : K')) (a' := injK₂ h₂.tm.k₁)
          (fun h ↦ hk (Sum.inr.inj (Sum.inl.inj h))),
          z1 (a := (Sum.inl (Sum.inr k) : K')) (a' := (Sum.inr 3 : K'))
          (fun h ↦ nomatch h)]
        simp [hk]
    · fin_cases j <;> rfl
  rw [hcfg₂_out] at hp5
  have hp6 := exists_iterate_transferStmt prog (injK₂ h₂.tm.k₁) (.inr 4) (fun h ↦ nomatch h)
    h₂.outputAlphabet
    (fun s ↦ match s.2.2 with | some (.inr (.inr (.inr (.inr (.inl c))))) => some c | _ => none)
    (fun o ↦ mkScr (o.map fun c ↦ .inr (.inr (.inr (.inr (.inl c)))))) v₀ (fun _ ↦ rfl) rfl
    (.inr 4) (some (.inr 5)) (sampleOpt γΓ) sampleOpt_isSome rfl
    baseOut₁ (out₂ : List (Γ' (injK₂ h₂.tm.k₁))) ([] : List (Γ' (.inr 4)))
  have hy₂_eq : out₂.reverse.map h₂.outputAlphabet ++ [] = y₂.reverse := by
    simp [out₂, ← j5]
  rw [hy₂_eq] at hp6
  have hstk_67 :
      z0 (z0 baseOut₁ (injK₂ h₂.tm.k₁) []) (.inr 4) y₂.reverse =
      z0 (z0 baseOut₁ (.inr 4) (y₂.reverse : List (Γ' (.inr 4))))
        (.inr 5) [] := by
    funext j; rcases j with ((_ | k) | j)
    · rfl
    · by_cases hk : k = h₂.tm.k₁ <;> [subst hk; skip] <;> simp [baseOut₁, emptyStk, injK₂, *]
    · fin_cases j <;> rfl
  rw [hstk_67] at hp6
  have hp7 := exists_iterate_transferStmt prog (.inr 4) (.inr 5) (fun h ↦ by cases h) Sum.inr
    (fun s ↦ match s.2.2 with | some (.inr (.inr (.inr (.inr (.inr u))))) => some u | _ => none)
    (fun o ↦ mkScr (o.map fun u ↦ .inr (.inr (.inr (.inr (.inr u)))))) v₀ (fun _ ↦ rfl) rfl
    (.inr 5) (some (.inr 6)) (sampleOpt (βΓ ⊕ γΓ)) sampleOpt_isSome rfl
    baseOut₁ (y₂.reverse : List (Γ' (.inr 4))) ([] : List (Γ' (.inr 5)))
  rw [xd, zr, zx] at hp7
  have hstk_78 : z0 (z0 baseOut₁ (.inr 4) []) (.inr 5) (y₂.map Sum.inr) =
      z0 (z0 emptyStk (.inr 3) (y₁.reverse : List (Γ' (.inr 3))))
        (.inr 5) (y₂.map Sum.inr) :=
    funext fun j ↦ by rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> rfl)]
  rw [hstk_78] at hp7
  have hp8 := exists_iterate_transferStmt prog (.inr 3) (.inr 5) (fun h ↦ by cases h) Sum.inl
    (fun s ↦ match s.2.2 with | some (.inr (.inr (.inr (.inr (.inr u))))) => some u | _ => none)
    (fun o ↦ mkScr (o.map fun u ↦ .inr (.inr (.inr (.inr (.inr u)))))) v₀ (fun _ ↦ rfl) rfl
    (.inr 6) none (sampleOpt (βΓ ⊕ γΓ)) sampleOpt_isSome rfl
    emptyStk (y₁.reverse : List (Γ' (.inr 3))) (y₂.map Sum.inr : List (Γ' (.inr 5)))
  rw [xd, zx] at hp8
  have hstk_end : z0 (z0 emptyStk (.inr 3) []) (.inr 5)
      (y₁.map Sum.inl ++ y₂.map Sum.inr) =
      z0 emptyStk (.inr 5) (y₁.map Sum.inl ++ y₂.map Sum.inr) :=
    funext fun j ↦ by rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> rfl)]
  rw [hstk_end] at hp8
  have hev_final : ∃ s ≤ pTime.eval L.length,
      (flip bind (TM2.step prog))^[s]
        (some ⟨some (.inr 0), v₀, z0 emptyStk (.inr 0) L⟩) =
        some ⟨none, v₀, z0 emptyStk (.inr 5) (y₁.map Sum.inl ++ y₂.map Sum.inr)⟩ := by
    rcases exists_iterate_trans
      (exists_iterate_trans
        (exists_iterate_trans
          (exists_iterate_trans
            (exists_iterate_trans
              (exists_iterate_trans
                (exists_iterate_trans (exists_iterate_trans hp0 hp1) hp2) hp3) hp4) hp5) hp6) hp7)
      hp8 with ⟨s, hs, hev⟩
    have hy₁_le : y₁.length ≤ B₁.eval L.length := h₁.length_output_le a
    have hy₂_le : y₂.length ≤ B₂.eval L.length := h₂.length_output_le a
    have hout₁_len : out₁.length = y₁.length := by simp [out₁]
    have hout₂_len : out₂.length = y₂.length := by simp [out₂]
    refine ⟨s, hs.trans ?_, hev⟩
    simp only [pTime, xp, q9, xv,
      qe]; omega
  refine @outputsInTimeOfExists K' _ _ (.inr 0) (.inr 5) Γ' instΓ0 Λ' _ (.inr 0) σ' _ v₀ prog
    (L : List (Γ' (.inr 0))) (y₁.map Sum.inl ++ y₂.map Sum.inr : List (Γ' (.inr 5)))
    (pTime.eval L.length)
    ⟨some (.inr 0), v₀, z0 emptyStk (.inr 0) L⟩
    ⟨none, v₀, z0 emptyStk (.inr 5) (y₁.map Sum.inl ++ y₂.map Sum.inr)⟩
    ⟨rfl, rfl, rfl, fun j hj ↦ ?_⟩ ⟨rfl, rfl, rfl, fun j hj ↦ ?_⟩ hev_final
  · rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> first | exact (hj rfl).elim | rfl)]
  · rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> first | exact (hj rfl).elim | rfl)]

end Turing

namespace Computability

open Turing

theorem ComputableInPolyTime.comp {α β γ αΓ βΓ γΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ} {f : α → β} {g : β → γ}
    (hf : ComputableInPolyTime ea eb f) (hg : ComputableInPolyTime eb ec g) :
    ComputableInPolyTime ea ec (g ∘ f) :=
  let ⟨Mf⟩ := hf; let ⟨Mg⟩ := hg; ⟨Mf.comp Mg⟩

theorem ComputableInPolyTime.prodMk {α β γ αΓ βΓ γΓ : Type} [Finite βΓ] [Finite γΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ} {f₁ : α → β} {f₂ : α → γ}
    (hf₁ : ComputableInPolyTime ea eb f₁) (hf₂ : ComputableInPolyTime ea ec f₂) :
    ComputableInPolyTime ea (encodeProdList eb ec) (fun a ↦ (f₁ a, f₂ a)) := by
  let _ := zz βΓ
  let _ := zz γΓ
  let ⟨M₁⟩ := hf₁; let ⟨M₂⟩ := hf₂; exact ⟨M₁.prodMk M₂⟩

end Computability

end

end PLM34

section PLM35

section

namespace Computability

open Turing

def InNP {α αΓ : Type} (ea : α → List αΓ) (L : Set α) : Prop :=
  ∃ (q : Polynomial ℕ) (V : α × List Bool → Bool),
    ComputableInPolyTime (encodeProdList ea id) encodeBool V ∧
      ∀ x, x ∈ L ↔ ∃ w : List Bool, w.length ≤ q.eval (ea x).length ∧ V (x, w) = true

@[simp]
lemma inNP_iff {α αΓ : Type} {ea : α → List αΓ} {L : Set α} :
    InNP ea L ↔
      ∃ (q : Polynomial ℕ) (V : α × List Bool → Bool),
        ComputableInPolyTime (encodeProdList ea id) encodeBool V ∧
          ∀ x, x ∈ L ↔ ∃ w : List Bool, w.length ≤ q.eval (ea x).length ∧ V (x, w) = true :=
  Iff.rfl

def PolyTimeManyOneReducible {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (L₁ : Set α) (L₂ : Set β) : Prop :=
  ∃ f : α → β, ComputableInPolyTime ea eb f ∧ ∀ x, x ∈ L₁ ↔ f x ∈ L₂

@[simp]
lemma polyTimeManyOneReducible_iff {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {L₁ : Set α} {L₂ : Set β} :
    PolyTimeManyOneReducible ea eb L₁ L₂ ↔
      ∃ f : α → β, ComputableInPolyTime ea eb f ∧ ∀ x, x ∈ L₁ ↔ f x ∈ L₂ := Iff.rfl

end Computability

namespace Turing

open Computability StateTransition

noncomputable def unaryBoolComputableInPolyTime (op : Bool → Bool) :
    TM2ComputableInPolyTime encodeBool encodeBool op where
  tm :=
    { K := Bool, k₀ := false, k₁ := true, Γ := fun _ ↦ Bool, Λ := Unit, main := (),
      σ := Option Bool, initialState := none,
      m := fun () ↦ .pop false (fun _ o ↦ o)
        (.push true (fun s ↦ op (s.getD false)) (.load (fun _ ↦ none) .halt)) }
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 1
  outputsFun b :=
    { steps := 1
      evals_in_steps := congrArg some (cfg_ext rfl rfl fun k ↦ by cases k <;> cases b <;> rfl)
      steps_le_m := by simp }

noncomputable def notComputableInPolyTime :
    TM2ComputableInPolyTime encodeBool encodeBool Bool.not :=
  unaryBoolComputableInPolyTime Bool.not

abbrev binBoolΓ : Bool → Type | false => Bool ⊕ Bool | true => Bool

noncomputable def binaryBoolComputableInPolyTime (op : Bool → Bool → Bool) :
    TM2ComputableInPolyTime (encodeProdList encodeBool encodeBool) encodeBool
      (fun p ↦ op p.1 p.2) where
  tm :=
    { K := Bool, k₀ := false, k₁ := true, Γ := binBoolΓ, Λ := Unit, main := (),
      σ := Option (Bool ⊕ Bool) × Option (Bool ⊕ Bool), initialState := (none, none),
      m := fun () ↦ .pop false (fun _ o₁ ↦ (o₁, none))
        (.pop false (fun s o₂ ↦ (s.1, o₂))
          (.push true (fun s ↦
              op (match s.1 with | some (.inl b) => b | _ => false)
                 (match s.2 with | some (.inr b) => b | _ => false))
            (.load (fun _ ↦ (none, none)) .halt))) }
  inputAlphabet := Equiv.refl (Bool ⊕ Bool)
  outputAlphabet := Equiv.refl Bool
  time := 1
  outputsFun := fun ⟨b₁, b₂⟩ ↦
    { steps := 1
      evals_in_steps := congrArg some
        (cfg_ext rfl rfl fun k ↦ by
          simp only [encodeProdList_apply, encodeBool]
          cases k <;> cases b₁ <;> cases b₂ <;> rfl)
      steps_le_m := by simp }

noncomputable def andComputableInPolyTime :
    TM2ComputableInPolyTime (encodeProdList encodeBool encodeBool) encodeBool
      (fun p ↦ p.1 && p.2) :=
  binaryBoolComputableInPolyTime Bool.and

noncomputable def orComputableInPolyTime :
    TM2ComputableInPolyTime (encodeProdList encodeBool encodeBool) encodeBool
      (fun p ↦ p.1 || p.2) :=
  binaryBoolComputableInPolyTime Bool.or

def unaryUnit_PL35 (n : ℕ) : List Unit := zh n ()

noncomputable def lengthUnaryComputableInPolyTime {α αΓ : Type} [Fintype αΓ]
    (ea : α → List αΓ) :
    TM2ComputableInPolyTime ea unaryUnit_PL35 (fun a ↦ (ea a).length) := by
  let M := filterMapListComputableInPolyTime αΓ Unit (fun _ ↦ some ())
  refine
    { tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
      time := M.time, outputsFun := fun a ↦ ?_ }
  have hflt : (ea a).filterMap (fun _ ↦ some ()) = unaryUnit_PL35 (ea a).length := by
    dsimp only [unaryUnit_PL35]
    induction ea a with | nil => rfl | cons _ _ ih => simp [z7, ih]
  simpa only [id_eq, hflt] using M.outputsFun (ea a)

noncomputable def addUnaryComputableInPolyTime :
    TM2ComputableInPolyTime (encodeProdList unaryUnit_PL35 unaryUnit_PL35) unaryUnit_PL35
      (fun p ↦ p.1 + p.2) :=
  let M := lengthUnaryComputableInPolyTime (encodeProdList unaryUnit_PL35 unaryUnit_PL35)
  { tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
    time := M.time, outputsFun := fun ⟨m, n⟩ ↦ by simpa [unaryUnit_PL35] using M.outputsFun (m, n) }

abbrev mulΓ : Fin 5 → Type | 0 => Unit ⊕ Unit | 1 | 2 | 3 | 4 => Unit

def mulProg : Fin 5 → TM2.Stmt mulΓ (Fin 5) (Option (Unit ⊕ Unit))
  | 0 =>
    .pop 0 (fun _ o ↦ o) (.branch xj
      (.branch (fun v ↦ match v with | some (.inl _) => true | _ => false)
        (.push 1 (fun _ ↦ ()) (.load (fun _ ↦ none) (.goto fun _ ↦ 0)))
        (.push 2 (fun _ ↦ ()) (.load (fun _ ↦ none) (.goto fun _ ↦ 0))))
      (.load (fun _ ↦ none) (.goto fun _ ↦ 1)))
  | 1 =>
    .pop 1 (fun _ o ↦ o.map Sum.inl) (.branch xj
      (.load (fun _ ↦ none) (.goto fun _ ↦ 2)) (.load (fun _ ↦ none) (.goto fun _ ↦ 4)))
  | 2 =>
    .pop 2 (fun _ o ↦ o.map Sum.inl) (.branch xj
      (.push 3 (fun _ ↦ ()) (.push 4 (fun _ ↦ ()) (.load (fun _ ↦ none) (.goto fun _ ↦ 2))))
      (.load (fun _ ↦ none) (.goto fun _ ↦ 3)))
  | 3 =>
    .pop 3 (fun _ o ↦ o.map Sum.inl) (.branch xj
      (.push 2 (fun _ ↦ ()) (.load (fun _ ↦ none) (.goto fun _ ↦ 3)))
      (.load (fun _ ↦ none) (.goto fun _ ↦ 1)))
  | 4 =>
    .pop 2 (fun _ o ↦ o.map Sum.inl) (.branch xj
      (.load (fun _ ↦ none) (.goto fun _ ↦ 4)) (.load (fun _ ↦ none) .halt))

def mulCfg (l : Option (Fin 5)) (u₀ : List (Unit ⊕ Unit)) (n₁ n₂ n₃ n₄ : ℕ) :
    TM2.Cfg mulΓ (Fin 5) (Option (Unit ⊕ Unit)) :=
  ⟨l, none, fun
    | 0 => u₀ | 1 => zh n₁ () | 2 => zh n₂ ()
    | 3 => zh n₃ () | 4 => zh n₄ ()⟩

noncomputable def mulUnaryComputableInPolyTime :
    TM2ComputableInPolyTime (encodeProdList unaryUnit_PL35 unaryUnit_PL35) unaryUnit_PL35
      (fun p ↦ p.1 * p.2) where
  tm :=
    { K := Fin 5, k₀ := 0, k₁ := 4, Γ := mulΓ, Λ := Fin 5, main := 0,
      σ := Option (Unit ⊕ Unit), initialState := none,
      Γk₀Fin := inferInstanceAs (Fintype (Unit ⊕ Unit)), m := mulProg }
  inputAlphabet := Equiv.refl (Unit ⊕ Unit)
  outputAlphabet := Equiv.refl Unit
  time := (zo + zd 2) * (zd 2 * zo + zd 4)
  outputsFun := fun ⟨m, n⟩ ↦ by
    let L := encodeProdList unaryUnit_PL35 unaryUnit_PL35 (m, n)
    let instΓ0 : Fintype (mulΓ 0) := inferInstanceAs (Fintype (Unit ⊕ Unit))
    have hmap_in : x9 (Equiv.refl (Unit ⊕ Unit)).invFun
        (encodeProdList unaryUnit_PL35 unaryUnit_PL35 (m, n)) = L := x6 L
    have hmap_out : x9 (Equiv.refl Unit).invFun (unaryUnit_PL35 (m * n)) =
        unaryUnit_PL35 (m * n) := x6 _
    dsimp only; rw [hmap_in, hmap_out]
    have hsplit : ∀ (u : List (Unit ⊕ Unit)) (a b : ℕ), ∃ s ≤ u.length + 1,
        (flip bind (TM2.step mulProg))^[s] (some (mulCfg (some 0) u a b 0 0)) =
          some (mulCfg (some 1) []
            (a + (u.filter Sum.isLeft).length) (b + (u.filter Sum.isRight).length) 0 0) := by
      intro u; induction u with
      | nil =>
        intro a b; refine exists_iterate_step ?_ ⟨0, z5 _, rfl⟩
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | cons x xs ih =>
        intro a b; rw [z9, z8]
        rcases x with ⟨⟩ | ⟨⟩
        · simp only [xm, Sum.isLeft_inl, ↓reduceIte, z9,
            Sum.isRight_inl, q2]
          rw [show a + ((xs.filter Sum.isLeft).length + 1) =
            (a + 1) + (xs.filter Sum.isLeft).length by omega]
          refine exists_iterate_step ?_ (ih (a + 1) b)
          exact congrArg some (cfg_ext rfl rfl fun i ↦ by
            fin_cases i <;> simp [mulProg, TM2.stepAux, mulCfg, z7])
        · simp only [xm, Sum.isLeft_inr, q2, ↓reduceIte,
            Sum.isRight_inr, z9]
          rw [show b + ((xs.filter Sum.isRight).length + 1) =
            (b + 1) + (xs.filter Sum.isRight).length by omega]
          refine exists_iterate_step ?_ (ih a (b + 1))
          exact congrArg some (cfg_ext rfl rfl fun i ↦ by
            fin_cases i <;> simp [mulProg, TM2.stepAux, mulCfg, z7])
    have hinner : ∀ (b c out a : ℕ), ∃ s ≤ b + 1,
        (flip bind (TM2.step mulProg))^[s] (some (mulCfg (some 2) [] a b c out)) =
          some (mulCfg (some 3) [] a 0 (c + b) (out + b)) := fun b ↦ by
      induction b with
      | zero =>
        intro c out a; refine exists_iterate_step ?_ ⟨0, z5 _, rfl⟩
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | succ b ih =>
        intro c out a; rw [z8]
        have heq := ih (c + 1) (out + 1) a
        rw [show c + 1 + b = c + (b + 1) by omega, show out + 1 + b = out + (b + 1) by omega] at heq
        refine exists_iterate_step ?_ heq
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by
          fin_cases i <;> simp [mulProg, TM2.stepAux, mulCfg, z7])
    have hrestore : ∀ (c b out a : ℕ), ∃ s ≤ c + 1,
        (flip bind (TM2.step mulProg))^[s] (some (mulCfg (some 3) [] a b c out)) =
          some (mulCfg (some 1) [] a (b + c) 0 out) := fun c ↦ by
      induction c with
      | zero =>
        intro b out a; refine exists_iterate_step ?_ ⟨0, z5 _, rfl⟩
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | succ c ih =>
        intro b out a; rw [z8]
        have heq := ih (b + 1) out a
        rw [show b + 1 + c = b + (c + 1) by omega] at heq
        refine exists_iterate_step ?_ heq
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by
          fin_cases i <;> simp [mulProg, TM2.stepAux, mulCfg, z7])
    have houter : ∀ (a b out : ℕ), ∃ s ≤ a * (2 * b + 3) + 1,
        (flip bind (TM2.step mulProg))^[s] (some (mulCfg (some 1) [] a b 0 out)) =
          some (mulCfg (some 4) [] 0 b 0 (out + a * b)) := fun a ↦ by
      induction a with
      | zero =>
        intro b out; simp only [k3, qc]
        refine exists_iterate_step ?_ ⟨0, z5 _, rfl⟩
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | succ a ih =>
        intro b out
        have hstep0 : TM2.step mulProg (mulCfg (some 1) [] (a + 1) b 0 out) =
            some (mulCfg (some 2) [] a b 0 out) :=
          congrArg some (cfg_ext rfl rfl fun i ↦ by
            fin_cases i <;> simp [mulProg, TM2.stepAux, mulCfg, z7])
        have h1 := hinner b 0 out a; rw [x8] at h1
        have h2 := hrestore b 0 (out + b) a; rw [x8] at h2
        have h3 := ih b (out + b)
        rw [show out + b + a * b = out + (a + 1) * b by rw [qg]; omega] at h3
        rcases exists_iterate_step hstep0 (exists_iterate_trans (exists_iterate_trans h1 h2) h3)
          with ⟨s, hs, hev⟩
        exact ⟨s, hs.trans (by
          have : (a + 1) * (2 * b + 3) = a * (2 * b + 3) + (2 * b + 3) :=
            xw a (2 * b + 3)
          omega), hev⟩
    have hclear : ∀ (b out : ℕ), ∃ s ≤ b + 1,
        (flip bind (TM2.step mulProg))^[s] (some (mulCfg (some 4) [] 0 b 0 out)) =
          some (mulCfg none [] 0 0 0 out) := fun b ↦ by
      induction b with
      | zero =>
        intro out; refine exists_iterate_step ?_ ⟨0, z5 _, rfl⟩
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | succ b ih =>
        intro out; rw [z8]
        refine exists_iterate_step ?_ (ih out)
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by
          fin_cases i <;> simp [mulProg, TM2.stepAux, mulCfg, z7])
    have hs0 := hsplit L 0 0
    have hfl : (L.filter Sum.isLeft).length = m := by
      simp [L, unaryUnit_PL35, xc, je]
    have hfr : (L.filter Sum.isRight).length = n := by
      simp [L, unaryUnit_PL35, xc, je]
    rw [x8, x8, hfl, hfr] at hs0
    have ho0 := houter m n 0; rw [x8] at ho0
    have hev_final : ∃ s ≤ (L.length + 2) * (2 * L.length + 4),
        (flip bind (TM2.step mulProg))^[s] (some (mulCfg (some 0) L 0 0 0 0)) =
          some (mulCfg none [] 0 0 0 (m * n)) := by
      rcases exists_iterate_trans (exists_iterate_trans hs0 ho0) (hclear n (m * n))
        with ⟨s, hs, hev⟩
      have hlen : L.length = m + n := by simp [L, unaryUnit_PL35]
      refine ⟨s, hs.trans ?_, hev⟩
      rw [hlen]
      have hmono : m * (2 * n + 3) ≤ (m + n) * (2 * (m + n) + 3) :=
        Nat.mul_le_mul (zp m n) (by omega)
      have hexp1 : (m + n + 2) * (2 * (m + n) + 4) =
          (m + n + 2) * (2 * (m + n)) + (m + n + 2) * 4 := Nat.mul_add _ _ _
      have hexp2 : (m + n + 2) * (2 * (m + n)) =
          (m + n) * (2 * (m + n)) + 2 * (2 * (m + n)) := Nat.add_mul _ _ _
      have hexp3 : (m + n) * (2 * (m + n) + 3) =
          (m + n) * (2 * (m + n)) + (m + n) * 3 := Nat.mul_add _ _ _
      omega
    refine TM2OutputsInTime.mono
      (@outputsInTimeOfExists (Fin 5) _ _ 0 4 mulΓ instΓ0 (Fin 5) _ 0
        (Option (Unit ⊕ Unit)) _ none mulProg (L : List (mulΓ 0))
        (zh (m * n) () : List (mulΓ 4))
        ((L.length + 2) * (2 * L.length + 4))
        (mulCfg (some 0) L 0 0 0 0) (mulCfg none [] 0 0 0 (m * n))
        ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [exact (hi rfl).elim; rfl; rfl; rfl; rfl]⟩
        ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [rfl; rfl; rfl; rfl; exact (hi rfl).elim]⟩
        hev_final) ?_
    simp [L]

noncomputable def evalMonomialUnary {α αΓ : Type} [Fintype αΓ]
    (ea : α → List αΓ) (c : ℕ) : ∀ n : ℕ,
      TM2ComputableInPolyTime ea unaryUnit_PL35 (fun a ↦ c * (ea a).length ^ n)
  | 0 =>
    let h := constComputableInPolyTime ea unaryUnit_PL35 c
    { tm := h.tm, inputAlphabet := h.inputAlphabet, outputAlphabet := h.outputAlphabet,
      time := h.time, outputsFun := fun a ↦ by simpa using h.outputsFun a }
  | n + 1 =>
    let h := evalMonomialUnary ea c n
    let hmul := (h.prodMk (lengthUnaryComputableInPolyTime ea)).comp mulUnaryComputableInPolyTime
    { tm := hmul.tm, inputAlphabet := hmul.inputAlphabet, outputAlphabet := hmul.outputAlphabet,
      time := hmul.time,
      outputsFun := fun a ↦ by
        simpa [z4, pow_succ, ← mul_assoc] using hmul.outputsFun a }

noncomputable def evalPartialPolyUnary {α αΓ : Type} [Fintype αΓ]
    (ea : α → List αΓ) (q : Polynomial ℕ) : ∀ d : ℕ,
      TM2ComputableInPolyTime ea unaryUnit_PL35
        (fun a ↦ ∑ i ∈ Finset.range d, q.coeff i * (ea a).length ^ i)
  | 0 =>
    let h := constComputableInPolyTime ea unaryUnit_PL35 0
    { tm := h.tm, inputAlphabet := h.inputAlphabet, outputAlphabet := h.outputAlphabet,
      time := h.time, outputsFun := fun a ↦ by simpa using h.outputsFun a }
  | d + 1 =>
    let h₁ := evalPartialPolyUnary ea q d
    let h₂ := evalMonomialUnary ea (q.coeff d) d
    let hsum := (h₁.prodMk h₂).comp addUnaryComputableInPolyTime
    { tm := hsum.tm, inputAlphabet := hsum.inputAlphabet, outputAlphabet := hsum.outputAlphabet,
      time := hsum.time,
      outputsFun := fun a ↦ by
        simpa [z4, Finset.sum_range_succ] using hsum.outputsFun a }

noncomputable def evalPolyUnary {α αΓ : Type} [Fintype αΓ]
    (ea : α → List αΓ) (q : Polynomial ℕ) :
    TM2ComputableInPolyTime ea unaryUnit_PL35 (fun a ↦ q.eval (ea a).length) :=
  let h := evalPartialPolyUnary ea q (q.natDegree + 1)
  { tm := h.tm, inputAlphabet := h.inputAlphabet, outputAlphabet := h.outputAlphabet,
    time := h.time,
    outputsFun := fun a ↦ by
      simpa [Polynomial.eval_eq_sum_range] using h.outputsFun a }

abbrev cmpΓ : Fin 4 → Type | 0 => Bool ⊕ Unit | 1 | 2 => Unit | 3 => Bool

def cmpProg : Fin 4 → TM2.Stmt cmpΓ (Fin 4) (Option (Bool ⊕ Unit))
  | 0 =>
    .pop 0 (fun _ o ↦ o) (.branch xj
      (.branch (fun v ↦ match v with | some (.inl _) => true | _ => false)
        (.push 1 (fun _ ↦ ()) (.load (fun _ ↦ none) (.goto fun _ ↦ 0)))
        (.push 2 (fun _ ↦ ()) (.load (fun _ ↦ none) (.goto fun _ ↦ 0))))
      (.load (fun _ ↦ none) (.goto fun _ ↦ 1)))
  | 1 =>
    .pop 1 (fun _ o ↦ o.map Sum.inr) (.branch xj
      (.pop 2 (fun _ o ↦ o.map Sum.inr) (.branch xj
        (.load (fun _ ↦ none) (.goto fun _ ↦ 1)) (.load (fun _ ↦ none) (.goto fun _ ↦ 3))))
      (.load (fun _ ↦ none) (.goto fun _ ↦ 2)))
  | 2 =>
    .pop 2 (fun _ o ↦ o.map Sum.inr) (.branch xj
      (.load (fun _ ↦ none) (.goto fun _ ↦ 2))
      (.push 3 (fun _ ↦ true) (.load (fun _ ↦ none) .halt)))
  | 3 =>
    .pop 1 (fun _ o ↦ o.map Sum.inr) (.branch xj
      (.load (fun _ ↦ none) (.goto fun _ ↦ 3))
      (.push 3 (fun _ ↦ false) (.load (fun _ ↦ none) .halt)))

def cmpCfg (l : Option (Fin 4)) (u₀ : List (Bool ⊕ Unit)) (n₁ n₂ : ℕ) (out : List Bool) :
    TM2.Cfg cmpΓ (Fin 4) (Option (Bool ⊕ Unit)) :=
  ⟨l, none, fun | 0 => u₀ | 1 => zh n₁ () | 2 => zh n₂ () | 3 => out⟩

noncomputable def unaryLeCompareComputableInPolyTime :
    TM2ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit_PL35) encodeBool
      (fun p ↦ decide (p.1.length ≤ p.2)) where
  tm :=
    { K := Fin 4, k₀ := 0, k₁ := 3, Γ := cmpΓ, Λ := Fin 4, main := 0,
      σ := Option (Bool ⊕ Unit), initialState := none,
      Γk₀Fin := inferInstanceAs (Fintype (Bool ⊕ Unit)), m := cmpProg }
  inputAlphabet := Equiv.refl (Bool ⊕ Unit)
  outputAlphabet := Equiv.refl Bool
  time := zd 2 * zo + zd 3
  outputsFun := fun ⟨w, B⟩ ↦ by
    let L := encodeProdList (id : List Bool → List Bool) unaryUnit_PL35 (w, B)
    let instΓ0 : Fintype (cmpΓ 0) := inferInstanceAs (Fintype (Bool ⊕ Unit))
    have hmap_in : x9 (Equiv.refl (Bool ⊕ Unit)).invFun
        (encodeProdList (id : List Bool → List Bool) unaryUnit_PL35 (w, B)) = L := x6 L
    have hmap_out : x9 (Equiv.refl Bool).invFun (encodeBool (decide (w.length ≤ B))) =
        [decide (w.length ≤ B)] := x6 _
    dsimp only; rw [hmap_in, hmap_out]
    have hsplit : ∀ (u : List (Bool ⊕ Unit)) (a b : ℕ), ∃ s ≤ u.length + 1,
        (flip bind (TM2.step cmpProg))^[s] (some (cmpCfg (some 0) u a b [])) =
          some (cmpCfg (some 1) []
            (a + (u.filter Sum.isLeft).length) (b + (u.filter Sum.isRight).length) []) := by
      intro u; induction u with
      | nil =>
        intro a b; refine exists_iterate_step ?_ ⟨0, z5 _, rfl⟩
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | cons x xs ih =>
        intro a b; rw [z9, z8]
        rcases x with bit | ⟨⟩
        · simp only [xm, Sum.isLeft_inl, ↓reduceIte, z9,
            Sum.isRight_inl, q2]
          rw [show a + ((xs.filter Sum.isLeft).length + 1) =
            (a + 1) + (xs.filter Sum.isLeft).length by omega]
          refine exists_iterate_step ?_ (ih (a + 1) b)
          exact congrArg some (cfg_ext rfl rfl fun i ↦ by
            fin_cases i <;> simp [cmpProg, TM2.stepAux, cmpCfg, z7])
        · simp only [xm, Sum.isLeft_inr, q2, ↓reduceIte,
            Sum.isRight_inr, z9]
          rw [show b + ((xs.filter Sum.isRight).length + 1) =
            (b + 1) + (xs.filter Sum.isRight).length by omega]
          refine exists_iterate_step ?_ (ih a (b + 1))
          exact congrArg some (cfg_ext rfl rfl fun i ↦ by
            fin_cases i <;> simp [cmpProg, TM2.stepAux, cmpCfg, z7])
    have hclearT : ∀ b : ℕ, ∃ s ≤ b + 1,
        (flip bind (TM2.step cmpProg))^[s] (some (cmpCfg (some 2) [] 0 b [])) =
          some (cmpCfg none [] 0 0 [true]) := fun b ↦ by
      induction b with
      | zero =>
        refine exists_iterate_step ?_ ⟨0, z5 _, rfl⟩
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | succ b ih =>
        rw [z8]
        refine exists_iterate_step ?_ ih
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by
          fin_cases i <;> simp [cmpProg, TM2.stepAux, cmpCfg, z7])
    have hclearF : ∀ a : ℕ, ∃ s ≤ a + 1,
        (flip bind (TM2.step cmpProg))^[s] (some (cmpCfg (some 3) [] a 0 [])) =
          some (cmpCfg none [] 0 0 [false]) := fun a ↦ by
      induction a with
      | zero =>
        refine exists_iterate_step ?_ ⟨0, z5 _, rfl⟩
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | succ a ih =>
        rw [z8]
        refine exists_iterate_step ?_ ih
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by
          fin_cases i <;> simp [cmpProg, TM2.stepAux, cmpCfg, z7])
    have hcmp : ∀ (a b : ℕ), ∃ s ≤ a + b + 2,
        (flip bind (TM2.step cmpProg))^[s] (some (cmpCfg (some 1) [] a b [])) =
          some (cmpCfg none [] 0 0 [decide (a ≤ b)]) := fun a ↦ by
      induction a with
      | zero =>
        intro b; simp only [z5, decide_true, x8]
        refine exists_iterate_step ?_ (hclearT b)
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | succ a ih =>
        intro b; cases b with
        | zero =>
          rw [show decide (a + 1 ≤ 0) = false by simp, qc]
          have hst : TM2.step cmpProg (cmpCfg (some 1) [] (a + 1) 0 []) =
              some (cmpCfg (some 3) [] a 0 []) :=
            congrArg some (cfg_ext rfl rfl fun i ↦ by
              fin_cases i <;> simp [cmpProg, TM2.stepAux, cmpCfg, z7])
          rcases exists_iterate_step hst (hclearF a) with ⟨s, hs, hev⟩
          exact ⟨s, hs.trans (by omega), hev⟩
        | succ b =>
          simp only [Nat.succ_le_succ_iff]
          have hst : TM2.step cmpProg (cmpCfg (some 1) [] (a + 1) (b + 1) []) =
              some (cmpCfg (some 1) [] a b []) :=
            congrArg some (cfg_ext rfl rfl fun i ↦ by
              fin_cases i <;> simp [cmpProg, TM2.stepAux, cmpCfg, z7])
          rcases exists_iterate_step hst (ih b) with ⟨s, hs, hev⟩
          exact ⟨s, hs.trans (by omega), hev⟩
    have hs0 := hsplit L 0 0
    have hfl : (L.filter Sum.isLeft).length = w.length := by
      have h1 : (w.map (Sum.inl (β := Unit))).filter Sum.isLeft = w.map Sum.inl := by
        induction w with | nil => rfl | cons _ _ _ => simp_all
      simp [L, unaryUnit_PL35, xc, h1]
    have hfr : (L.filter Sum.isRight).length = B := by
      have h1 : (w.map (Sum.inl (β := Unit))).filter Sum.isRight = [] := by
        induction w with | nil => rfl | cons _ _ _ => simp_all
      simp [L, unaryUnit_PL35, xc, h1, je]
    rw [x8, x8, hfl, hfr] at hs0
    have hev_final : ∃ s ≤ 2 * L.length + 3,
        (flip bind (TM2.step cmpProg))^[s] (some (cmpCfg (some 0) L 0 0 [])) =
          some (cmpCfg none [] 0 0 [decide (w.length ≤ B)]) := by
      rcases exists_iterate_trans hs0 (hcmp w.length B) with ⟨s, hs, hev⟩
      have hlen : L.length = w.length + B := by simp [L, unaryUnit_PL35]
      exact ⟨s, hs.trans (by omega), hev⟩
    refine TM2OutputsInTime.mono
      (@outputsInTimeOfExists (Fin 4) _ _ 0 3 cmpΓ instΓ0 (Fin 4) _ 0
        (Option (Bool ⊕ Unit)) _ none cmpProg (L : List (cmpΓ 0))
        ([decide (w.length ≤ B)] : List (cmpΓ 3))
        (2 * L.length + 3)
        (cmpCfg (some 0) L 0 0 []) (cmpCfg none [] 0 0 [decide (w.length ≤ B)])
        ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [exact (hi rfl).elim; rfl; rfl; rfl]⟩
        ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [rfl; rfl; rfl; exact (hi rfl).elim]⟩
        hev_final) ?_
    simp [L]

end Turing

namespace Computability

open Turing

theorem PolyTimeManyOneReducible.refl {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) (L : Set α) :
    PolyTimeManyOneReducible ea ea L L :=
  ⟨id, computableInPolyTime_id ea, fun _ ↦ Iff.rfl⟩

theorem PolyTimeManyOneReducible.trans {α β γ αΓ βΓ γΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
    {L₁ : Set α} {L₂ : Set β} {L₃ : Set γ}
    (h₁₂ : PolyTimeManyOneReducible ea eb L₁ L₂) (h₂₃ : PolyTimeManyOneReducible eb ec L₂ L₃) :
    PolyTimeManyOneReducible ea ec L₁ L₃ := by
  rcases h₁₂ with ⟨f, hf, hfL⟩; rcases h₂₃ with ⟨g, hg, hgL⟩
  exact ⟨g ∘ f, hf.comp hg, fun x ↦ (hfL x).trans (hgL (f x))⟩

end Computability

end

end PLM35

section PLM36

section

namespace Computability

def unaryUnit (n : ℕ) : List Unit := zh n ()

@[simp] lemma length_unaryUnit (n : ℕ) : (unaryUnit n).length = n := by simp [unaryUnit]

@[simp] lemma unaryUnit_zero : unaryUnit 0 = [] := by rfl

@[simp] lemma unaryUnit_succ (n : ℕ) : unaryUnit (n + 1) = () :: unaryUnit n := by rfl

def iterUnary {α : Type} (step : (α × ℕ) × List Bool → List Bool) (init : α → List Bool)
    (x : α) : ℕ → List Bool
  | 0 => init x
  | k + 1 => step ((x, k), iterUnary step init x k)

@[simp] lemma iterUnary_zero {α : Type} (step : (α × ℕ) × List Bool → List Bool)
    (init : α → List Bool) (x : α) : iterUnary step init x 0 = init x := by rfl

@[simp] lemma iterUnary_succ {α : Type} (step : (α × ℕ) × List Bool → List Bool)
    (init : α → List Bool) (x : α) (k : ℕ) :
    iterUnary step init x (k + 1) = step ((x, k), iterUnary step init x k) := by rfl

end Computability

namespace Turing

open Computability StateTransition

lemma stepOne {K Λ σ : Type} [DecidableEq K] {Γ : K → Type} {p : Λ → TM2.Stmt Γ Λ σ}
    {a b : TM2.Cfg Γ Λ σ} (h : TM2.step p a = some b) :
    ∃ s ≤ 1, (flip bind (TM2.step p))^[s] (some a) = some b :=
  exists_iterate_step h ⟨0, z5 _, rfl⟩

lemma stepTrans {K Λ σ : Type} [DecidableEq K] {Γ : K → Type} {p : Λ → TM2.Stmt Γ Λ σ}
    {a b c : TM2.Cfg Γ Λ σ} {n : ℕ}
    (ht : ∃ s ≤ n, (flip bind (TM2.step p))^[s] (some b) = some c)
    (h : TM2.step p a = some b) :
    ∃ s ≤ n + 1, (flip bind (TM2.step p))^[s] (some a) = some c :=
  exists_iterate_step h ht

abbrev selectΓ (βΓ : Type) : Fin 3 → Type | 0 => Bool ⊕ (βΓ ⊕ βΓ) | 1 | 2 => βΓ

def pickBranch {βΓ : Type} (b : Bool) : Bool ⊕ (βΓ ⊕ βΓ) → Option βΓ
  | .inr (.inl x) => if b then some x else none
  | .inr (.inr x) => if b then none else some x
  | .inl _ => none

def selectProg (βΓ : Type) (bOpt : Option βΓ) :
    Fin 3 → TM2.Stmt (selectΓ βΓ) (Fin 3) (Bool × Option (Bool ⊕ (βΓ ⊕ βΓ)))
  | 0 => .pop 0 (fun _ o ↦ (match o with | some (.inl b) => b | _ => false, none)) (.goto fun _ ↦ 1)
  | 1 => match bOpt with
    | none => .pop 0 (fun _ o ↦ (false, o)) (.branch (fun s ↦ s.2.isSome)
        (.load (fun _ ↦ (false, none)) (.goto fun _ ↦ 1)) (.load (fun _ ↦ (false, none)) .halt))
    | some d => .pop 0 (fun s o ↦ (s.1, o)) (.branch (fun s ↦ s.2.isSome)
        (.branch (fun s ↦ (s.2.bind (pickBranch s.1)).isSome)
          (.push 1 (fun s ↦ (s.2.bind (pickBranch s.1)).getD d)
            (.load (fun s ↦ (s.1, none)) (.goto fun _ ↦ 1)))
          (.load (fun s ↦ (s.1, none)) (.goto fun _ ↦ 1)))
        (.load (fun _ ↦ (false, none)) (.goto fun _ ↦ 2)))
  | 2 => transferStmt 1 2 id
      (fun s ↦ match s.2 with | some (.inr (.inl x)) => some x | _ => none)
      (fun o ↦ (false, o.map (Sum.inr ∘ Sum.inl))) (false, none) 2 none bOpt

def selectCfg (βΓ : Type) (l : Option (Fin 3)) (flag : Bool)
    (u₀ : List (Bool ⊕ (βΓ ⊕ βΓ))) (u₁ u₂ : List βΓ) :
    TM2.Cfg (selectΓ βΓ) (Fin 3) (Bool × Option (Bool ⊕ (βΓ ⊕ βΓ))) :=
  ⟨l, (flag, none), fun | 0 => u₀ | 1 => u₁ | 2 => u₂⟩

noncomputable def selectListComputableInPolyTime (βΓ : Type) [Fintype βΓ] :
    TM2ComputableInPolyTime
      (encodeProdList encodeBool (encodeProdList (id : List βΓ → List βΓ) (id : List βΓ → List βΓ)))
      (id : List βΓ → List βΓ) (fun p ↦ if p.1 then p.2.1 else p.2.2) where
  tm :=
    { K := Fin 3, k₀ := 0, k₁ := 2, Γ := selectΓ βΓ, Λ := Fin 3, main := 0,
      σ := Bool × Option (Bool ⊕ (βΓ ⊕ βΓ)), initialState := (false, none),
      Γk₀Fin := inferInstanceAs (Fintype (Bool ⊕ (βΓ ⊕ βΓ))), m := selectProg βΓ (sampleOpt βΓ) }
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := zd 2 * zo + zd 3
  outputsFun := fun ⟨b, y₁, y₂⟩ ↦ by
    let bOpt := sampleOpt βΓ; let prog := selectProg βΓ bOpt
    let rest : List (Bool ⊕ (βΓ ⊕ βΓ)) := (y₁.map Sum.inl ++ y₂.map Sum.inr).map Sum.inr
    let L : List (Bool ⊕ (βΓ ⊕ βΓ)) := Sum.inl b :: rest
    have hL : encodeProdList encodeBool (encodeProdList id id) (b, (y₁, y₂)) = L := by
      simp [encodeProdList_apply, encodeBool, L, rest]
    have hstep0 : TM2.step prog (selectCfg βΓ (some 0) false L [] []) =
        some (selectCfg βΓ (some 1) b rest [] []) :=
      congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
    have hpick : rest.filterMap (pickBranch b) = if b then y₁ else y₂ := by
      cases b <;> simp [rest, x3, xi, j2,
        pickBranch, x0]
    have hev : ∃ s ≤ 2 * L.length + 3,
        (flip bind (TM2.step prog))^[s] (some (selectCfg βΓ (some 0) false L [] [])) =
          some (selectCfg βΓ none false [] [] (if b then y₁ else y₂)) := by
      rcases hb : bOpt with _ | d
      · have hnil : (if b then y₁ else y₂) = [] := by
          cases h : (if b then y₁ else y₂) with
          | nil => rfl
          | cons x _ =>
            have hs := sampleOpt_isSome x
            rw [show sampleOpt βΓ = none from hb] at hs; cases hs
        rw [hnil]
        have hclr : ∀ (u : List (Bool ⊕ (βΓ ⊕ βΓ))) (fl : Bool), ∃ s ≤ u.length + 1,
            (flip bind (TM2.step prog))^[s] (some (selectCfg βΓ (some 1) fl u [] [])) =
              some (selectCfg βΓ none false [] [] []) := fun u ↦ by
          induction u with
          | nil =>
            intro fl; refine stepOne ?_; change some (TM2.stepAux (prog 1) (fl, none) _) = _
            simp only [prog, selectProg, hb, TM2.stepAux, selectCfg]
            exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
          | cons _ _ ih =>
            intro fl; rw [z9, z8]
            refine stepTrans (ih false) ?_; change some (TM2.stepAux (prog 1) (fl, none) _) = _
            simp only [prog, selectProg, hb, TM2.stepAux, selectCfg]
            exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
        rcases exists_iterate_step hstep0 (hclr rest b) with ⟨s, hs, h⟩
        exact ⟨s, hs.trans (by simp [L]; omega), h⟩
      · have hflt : ∀ (u : List (Bool ⊕ (βΓ ⊕ βΓ))) (acc : List βΓ), ∃ s ≤ u.length + 1,
            (flip bind (TM2.step prog))^[s] (some (selectCfg βΓ (some 1) b u acc [])) =
              some (selectCfg βΓ (some 2) false []
                ((u.filterMap (pickBranch b)).reverse ++ acc) []) := fun u ↦ by
          induction u with
          | nil =>
            intro acc; refine stepOne ?_; change some (TM2.stepAux (prog 1) (b, none) _) = _
            simp only [prog, selectProg, hb, TM2.stepAux, selectCfg, j1,
              jo, js]
            exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
          | cons x _ ih =>
            intro acc; rw [z9, z8]
            rcases hpx : pickBranch b x with _ | y
            · simp only [jz hpx]; refine stepTrans (ih acc) ?_
              change some (TM2.stepAux (prog 1) (b, none) _) = _
              dsimp only [prog, selectProg]; rw [hb]
              dsimp only [TM2.stepAux, selectCfg, qo, qh]; rw [hpx]
              exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
            · simp only [q8 hpx, x5, ze,
                zk]; refine stepTrans (ih (y :: acc)) ?_
              change some (TM2.stepAux (prog 1) (b, none) _) = _
              dsimp only [prog, selectProg]; rw [hb]
              dsimp only [TM2.stepAux, selectCfg, qo, qh]; rw [hpx]
              exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
        have h1 := hflt rest []; rw [zr, hpick] at h1
        let emptyStk : ∀ k : Fin 3, List (selectΓ βΓ k) := fun _ ↦ []
        rw [show selectCfg βΓ (some 2) false [] (if b then y₁ else y₂).reverse [] =
            ⟨some 2, (false, none),
              z0 (z0 emptyStk 1 (if b then y₁ else y₂).reverse) 2 []⟩
            from cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl] at h1
        have h2 := exists_iterate_transferStmt prog 1 2 (by decide) id
          (fun s ↦ match s.2 with | some (.inr (.inl x)) => some x | _ => none)
          (fun o ↦ (false, o.map (Sum.inr ∘ Sum.inl))) (false, none) (fun _ ↦ rfl) rfl
          2 none bOpt sampleOpt_isSome rfl emptyStk (if b then y₁ else y₂).reverse []
        rw [xd, x6, zr, zx] at h2
        rw [show (⟨none, (false, none), z0 (z0 emptyStk 1 []) 2
              (if b then y₁ else y₂)⟩ :
              TM2.Cfg (selectΓ βΓ) (Fin 3) (Bool × Option (Bool ⊕ (βΓ ⊕ βΓ)))) =
            selectCfg βΓ none false [] [] (if b then y₁ else y₂)
            from cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl] at h2
        rcases exists_iterate_step hstep0 (exists_iterate_trans h1 h2) with ⟨s, hs, htot⟩
        have hlen : (if b then y₁ else y₂).length ≤ rest.length := by
          rw [← hpick]; exact ql (pickBranch b) rest
        exact ⟨s, hs.trans (by simp [L]; omega), htot⟩
    let instΓ0 : Fintype (selectΓ βΓ 0) := inferInstanceAs (Fintype (Bool ⊕ (βΓ ⊕ βΓ)))
    have hmi : x9 (Equiv.refl (Bool ⊕ (βΓ ⊕ βΓ))).invFun L = L := x6 L
    have hmo : x9 (Equiv.refl βΓ).invFun (if b then y₁ else y₂) =
        if b then y₁ else y₂ := x6 _
    dsimp only [id_eq]; rw [hL, hmi, hmo]
    exact TM2OutputsInTime.mono (@outputsInTimeOfExists (Fin 3) _ _ 0 2 (selectΓ βΓ) instΓ0
      (Fin 3) _ 0 (Bool × Option (Bool ⊕ (βΓ ⊕ βΓ))) _ (false, none) prog L (if b then y₁ else y₂)
      (2 * L.length + 3) (selectCfg βΓ (some 0) false L [] [])
      (selectCfg βΓ none false [] [] (if b then y₁ else y₂))
      ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [exact (hi rfl).elim; rfl; rfl]⟩
      ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [rfl; rfl; exact (hi rfl).elim]⟩ hev)
      (by simp [L, rest])

noncomputable def mkBoolTM2 {β : Type} {eb : β → List Bool} {f : List Bool → β}
    {Λ : Type} [Fintype Λ] (main : Λ) (prog : Λ → TM2.Stmt (fun _ : Bool ↦ Bool) Λ (Option Bool))
    (c : ℕ)
    (h : ∀ L, ∃ s ≤ L.length + c,
      (flip bind (TM2.step prog))^[s] (some ⟨some main, none, fun | false => L | true => []⟩) =
        some ⟨none, none, fun | false => [] | true => eb (f L)⟩) :
    TM2ComputableInPolyTime (id : List Bool → List Bool) eb f where
  tm := { K := Bool, k₀ := false, k₁ := true, Γ := fun _ ↦ Bool, Λ := Λ, main := main,
          σ := Option Bool, initialState := none, m := prog }
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := zo + zd c
  outputsFun L := by
    have hmi : x9 (Equiv.refl Bool).invFun L = L := x6 L
    have hmo : x9 (Equiv.refl Bool).invFun (eb (f L)) = eb (f L) := x6 _
    dsimp only [id_eq]; rw [hmi, hmo]
    exact TM2OutputsInTime.mono
      (outputsInTimeOfExists false true (fun _ ↦ Bool) Λ main (Option Bool) none prog L (eb (f L))
        (L.length + c) ⟨some main, none, fun | false => L | true => []⟩
        ⟨none, none, fun | false => [] | true => eb (f L)⟩
        ⟨rfl, rfl, rfl, fun k hk ↦ by cases k <;> [exact (hk rfl).elim; rfl]⟩
        ⟨rfl, rfl, rfl, fun k hk ↦ by cases k <;> [rfl; exact (hk rfl).elim]⟩ (h L)) (by simp)

def headDBoolProg : Bool → TM2.Stmt (fun _ : Bool ↦ Bool) Bool (Option Bool)
  | false => .pop false (fun _ o ↦ o)
      (.push true (fun o ↦ o.getD false) (.load (fun _ ↦ none) (.goto fun _ ↦ true)))
  | true => .pop false (fun _ o ↦ o) (.branch xj
      (.load (fun _ ↦ none) (.goto fun _ ↦ true)) (.load (fun _ ↦ none) .halt))

noncomputable def headDBoolComputableInPolyTime :
    TM2ComputableInPolyTime (id : List Bool → List Bool) encodeBool (fun L ↦ L.headD false) :=
  mkBoolTM2 false headDBoolProg 2 fun L ↦ by
    let cfg (l : Option Bool) (u v : List Bool) :
        TM2.Cfg (fun _ : Bool ↦ Bool) Bool (Option Bool) := ⟨l, none, fun | false => u | true => v⟩
    have hdrain : ∀ u : List Bool, ∃ s ≤ u.length + 1,
        (flip bind (TM2.step headDBoolProg))^[s] (some (cfg (some true) u [L.headD false])) =
          some (cfg none [] [L.headD false]) := fun u ↦ by
      induction u with
      | nil => exact stepOne (congrArg some (cfg_ext rfl rfl fun k ↦ by cases k <;> rfl))
      | cons _ _ ih =>
        rw [z9, z8]
        exact stepTrans ih (congrArg some (cfg_ext rfl rfl fun k ↦ by cases k <;> rfl))
    have h0 : TM2.step headDBoolProg (cfg (some false) L []) =
        some (cfg (some true) L.tail [L.headD false]) :=
      congrArg some (cfg_ext rfl rfl fun k ↦ by cases L <;> cases k <;> rfl)
    rcases exists_iterate_step h0 (hdrain L.tail) with ⟨s, hs, hev⟩
    exact ⟨s, hs.trans (by have := j6 (l := L); omega), hev⟩

def revBoolProg : Unit → TM2.Stmt (fun _ : Bool ↦ Bool) Unit (Option Bool)
  | () => transferStmt false true id id id none () none (some false)

noncomputable def reverseBoolComputableInPolyTime :
    TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      List.reverse :=
  mkBoolTM2 () revBoolProg 1 fun L ↦ by
    let e : ∀ _ : Bool, List Bool := fun _ ↦ []
    have htr := exists_iterate_transferStmt revBoolProg false true (by decide) id id id none
      (fun _ ↦ rfl) rfl () none (some false) (fun _ ↦ rfl) rfl e L []
    rw [x6, zr] at htr
    rw [show (z0 (z0 e false L) true []) = (fun | false => L | true => [])
      from funext fun | false => rfl | true => rfl,
      show (z0 (z0 e false []) true L.reverse) =
        (fun | false => [] | true => L.reverse) from funext fun | false => rfl | true => rfl] at htr
    exact htr

def revTailBoolProg : Bool → TM2.Stmt (fun _ : Bool ↦ Bool) Bool (Option Bool)
  | false => .pop false (fun _ _ ↦ none) (.goto fun _ ↦ true)
  | true => transferStmt false true id id id none true none (some false)

noncomputable def revTailBoolComputableInPolyTime :
    TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun L ↦ L.tail.reverse) :=
  mkBoolTM2 false revTailBoolProg 2 fun L ↦ by
    let e : ∀ _ : Bool, List Bool := fun _ ↦ []
    have h0 : TM2.step revTailBoolProg ⟨some false, none, fun | false => L | true => []⟩ =
        some ⟨some true, none, z0 (z0 e false L.tail) true []⟩ :=
      congrArg some (cfg_ext rfl rfl fun k ↦ by cases k <;> rfl)
    have h1 := exists_iterate_transferStmt revTailBoolProg false true (by decide) id id id none
      (fun _ ↦ rfl) rfl true none (some false) (fun _ ↦ rfl) rfl e L.tail []
    rw [x6, zr,
      show (z0 (z0 e false []) true L.tail.reverse) =
        (fun | false => [] | true => L.tail.reverse)
        from funext fun | false => rfl | true => rfl] at h1
    rcases exists_iterate_step h0 h1 with ⟨s, hs, hev⟩
    exact ⟨s, hs.trans (by have := j6 (l := L); omega), hev⟩

abbrev IterK (K : Type) := K ⊕ Fin 8

abbrev IterΛ (Λ : Type) := Λ ⊕ Fin 11

abbrev iterΓ {K : Type} (Γ : K → Type) (αΓ : Type) : IterK K → Type
  | .inl k => Γ k | .inr 0 => (αΓ ⊕ Unit) ⊕ Bool | .inr 1 | .inr 2 => αΓ
  | .inr 3 | .inr 4 | .inr 5 => Unit | .inr 6 | .inr 7 => Bool

abbrev IterScratch (αΓ Γ₀ : Type) := Option (((αΓ ⊕ Unit) ⊕ Bool) ⊕ Γ₀)

def iterStk {K : Type} {Γ : K → Type} {αΓ : Type}
    (ms : ∀ k : K, List (Γ k)) (u₀ : List ((αΓ ⊕ Unit) ⊕ Bool)) (xRev xFwd : List αΓ)
    (nRem nIdx nTmp : ℕ) (stRev out : List Bool) : ∀ k' : IterK K, List (iterΓ Γ αΓ k')
  | .inl k => ms k | .inr 0 => u₀ | .inr 1 => xRev | .inr 2 => xFwd
  | .inr 3 => zh nRem () | .inr 4 => zh nIdx ()
  | .inr 5 => zh nTmp () | .inr 6 => stRev | .inr 7 => out

def iterCfg {K : Type} {Γ : K → Type} {Λ σ αΓ : Type} (k₀ : K) (v₀ : σ)
    (l : Option (IterΛ Λ)) (ms : ∀ k : K, List (Γ k)) (u₀ : List ((αΓ ⊕ Unit) ⊕ Bool))
    (xRev xFwd : List αΓ) (nRem nIdx nTmp : ℕ) (stRev out : List Bool) :
    TM2.Cfg (iterΓ Γ αΓ) (IterΛ Λ) (σ × IterScratch αΓ (Γ k₀)) :=
  ⟨l, (v₀, none), iterStk ms u₀ xRev xFwd nRem nIdx nTmp stRev out⟩

def iterProg {K : Type} {Γ : K → Type} {Λ σ : Type} (k₀ k₁ : K) (main : Λ) (v₀ : σ)
    (m : Λ → TM2.Stmt Γ Λ σ) (αΓ : Type)
    (inA : Γ k₀ ≃ (αΓ ⊕ Unit) ⊕ Bool) (outA : Γ k₁ ≃ Bool) (aOpt : Option αΓ) :
    IterΛ Λ → TM2.Stmt (iterΓ Γ αΓ) (IterΛ Λ) (σ × IterScratch αΓ (Γ k₀))
  | .inl l => liftStmt Sum.inl Sum.inl (some (.inr 7)) Prod.fst (fun s v ↦ (v, s.2)) (m l)
  | .inr l =>
    let go (i : Fin 11) := TM2.Stmt.load (fun _ ↦ (v₀, none)) (.goto fun _ ↦ .inr i)
    match l with
    | 0 => match aOpt with
      | none => .pop (.inr 0) (fun _ o ↦ (v₀, o.map Sum.inl)) (.branch (fun s ↦ s.2.isSome)
          (.branch (fun s ↦ match s.2 with | some (.inl (.inl (.inr _))) => true | _ => false)
            (.push (.inr 3) (fun _ ↦ ()) (go 0))
            (.push (.inr 6) (fun s ↦ match s.2 with | some (.inl (.inr b)) => b | _ => false)
              (go 0))) (go 1))
      | some d => .pop (.inr 0) (fun _ o ↦ (v₀, o.map Sum.inl)) (.branch (fun s ↦ s.2.isSome)
          (.branch (fun s ↦ match s.2 with | some (.inl (.inl (.inl _))) => true | _ => false)
            (.push (.inr 1) (fun s ↦ match s.2 with | some (.inl (.inl (.inl a))) => a | _ => d)
              (go 0))
            (.branch (fun s ↦ match s.2 with | some (.inl (.inl (.inr _))) => true | _ => false)
              (.push (.inr 3) (fun _ ↦ ()) (go 0))
              (.push (.inr 6) (fun s ↦ match s.2 with | some (.inl (.inr b)) => b | _ => false)
                (go 0)))) (go 1))
    | 1 => .pop (.inr 3) (fun _ o ↦ (v₀, o.map fun u ↦ .inl (.inl (.inr u))))
        (.branch (fun s ↦ s.2.isSome) (go 2) (go 8))
    | 2 => .pop (.inr 6) (fun _ o ↦ (v₀, o.map fun b ↦ .inr (inA.symm (.inr b))))
        (.branch (fun s ↦ match s.2 with | some (.inr _) => true | _ => false)
          (.push (.inl k₀)
            (fun s ↦ match s.2 with | some (.inr z) => z | _ => inA.symm (.inr false)) (go 2))
          (go 3))
    | 3 => .pop (.inr 4) (fun _ o ↦ (v₀, o.map fun u ↦ .inl (.inl (.inr u))))
        (.branch (fun s ↦ s.2.isSome)
          (.push (.inr 5) (fun _ ↦ ()) (.push (.inl k₀) (fun _ ↦ inA.symm (.inl (.inr ()))) (go 3)))
          (.push (.inr 5) (fun _ ↦ ()) (go 4)))
    | 4 => .pop (.inr 5) (fun _ o ↦ (v₀, o.map fun u ↦ .inl (.inl (.inr u))))
        (.branch (fun s ↦ s.2.isSome) (.push (.inr 4) (fun _ ↦ ()) (go 4)) (go 5))
    | 5 => match aOpt with
      | none => .goto fun _ ↦ .inr 6
      | some d => .pop (.inr 1) (fun _ o ↦ (v₀, o.map fun a ↦ .inl (.inl (.inl a))))
          (.branch (fun s ↦ s.2.isSome)
            (.push (.inr 2) (fun s ↦ match s.2 with | some (.inl (.inl (.inl a))) => a | _ => d)
              (.push (.inl k₀) (fun s ↦ inA.symm (.inl (.inl
                  (match s.2 with | some (.inl (.inl (.inl a))) => a | _ => d)))) (go 5)))
            (go 6))
    | 6 => match aOpt with
      | none => .goto fun _ ↦ .inl main
      | some d => .pop (.inr 2) (fun _ o ↦ (v₀, o.map fun a ↦ .inl (.inl (.inl a))))
          (.branch (fun s ↦ s.2.isSome)
            (.push (.inr 1) (fun s ↦ match s.2 with | some (.inl (.inl (.inl a))) => a | _ => d)
              (go 6))
            (.load (fun _ ↦ (v₀, none)) (.goto fun _ ↦ .inl main)))
    | 7 => .pop (.inl k₁) (fun _ o ↦ (v₀, o.map fun z ↦ .inl (.inr (outA z))))
        (.branch (fun s ↦ s.2.isSome)
          (.push (.inr 6) (fun s ↦ match s.2 with | some (.inl (.inr b)) => b | _ => false) (go 7))
          (go 1))
    | 8 => .pop (.inr 1) (fun _ o ↦ (v₀, o.map fun a ↦ .inl (.inl (.inl a))))
        (.branch (fun s ↦ s.2.isSome) (go 8) (go 9))
    | 9 => .pop (.inr 4) (fun _ o ↦ (v₀, o.map fun u ↦ .inl (.inl (.inr u))))
        (.branch (fun s ↦ s.2.isSome) (go 9) (go 10))
    | 10 => .pop (.inr 6) (fun _ o ↦ (v₀, o.map fun b ↦ .inl (.inr b)))
        (.branch (fun s ↦ s.2.isSome)
          (.push (.inr 7) (fun s ↦ match s.2 with | some (.inl (.inr b)) => b | _ => false) (go 10))
          (.load (fun _ ↦ (v₀, none)) .halt))

section IterHelpers

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ αΓ : Type}
  (k₀ k₁ : K) (main : Λ) (v₀ : σ) (progM : Λ → TM2.Stmt Γ Λ σ)
  (inA : Γ k₀ ≃ (αΓ ⊕ Unit) ⊕ Bool) (outA : Γ k₁ ≃ Bool) (aOpt : Option αΓ)

lemma iterProg_split (u₀ : List ((αΓ ⊕ Unit) ⊕ Bool)) (xr : List αΓ) (nr : ℕ)
    (sr : List Bool) (haOpt : ∀ _ : αΓ, aOpt.isSome) :
    ∃ s ≤ u₀.length + 1,
      (flip bind (TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (iterCfg k₀ v₀ (some (.inr 0)) (fun _ ↦ []) u₀ xr [] nr 0 0 sr [])) =
        some (iterCfg k₀ v₀ (some (.inr 1)) (fun _ ↦ []) []
          ((u₀.filterMap fun | .inl (.inl a) => some a | _ => none).reverse ++ xr) []
          (nr + (u₀.filter fun | .inl (.inr _) => true | _ => false).length) 0 0
          ((u₀.filterMap fun | .inr b => some b | _ => none).reverse ++ sr) []) := by
  let c (l : Option (IterΛ Λ)) (u : List ((αΓ ⊕ Unit) ⊕ Bool)) (x : List αΓ) (n : ℕ)
      (s : List Bool) : TM2.Cfg (iterΓ Γ αΓ) (IterΛ Λ) (σ × IterScratch αΓ (Γ k₀)) :=
    iterCfg k₀ v₀ l (fun _ ↦ []) u x [] n 0 0 s []
  have hnil : ∀ x n s, TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)
      (c (some (.inr 0)) [] x n s) = some (c (some (.inr 1)) [] x n s) := fun _ _ _ ↦ by
    cases aOpt <;> exact congrArg some (cfg_ext rfl rfl fun
      | .inl _ => rfl | .inr j => by fin_cases j <;> rfl)
  have hun : ∀ cs x n s, TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)
      (c (some (.inr 0)) (.inl (.inr ()) :: cs) x n s) =
      some (c (some (.inr 0)) cs x (n + 1) s) := fun _ _ _ _ ↦ by
    cases aOpt <;> exact congrArg some (cfg_ext rfl rfl fun
      | .inl _ => rfl
      | .inr j => by fin_cases j <;> simp [c, iterProg, iterCfg, iterStk, TM2.stepAux,
          z7])
  have hbo : ∀ b cs x n s, TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)
      (c (some (.inr 0)) (.inr b :: cs) x n s) =
      some (c (some (.inr 0)) cs x n (b :: s)) := fun _ _ _ _ _ ↦ by
    cases aOpt <;> exact congrArg some (cfg_ext rfl rfl fun
      | .inl _ => rfl | .inr j => by fin_cases j <;> rfl)
  have hal : ∀ a cs x n s, TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)
      (c (some (.inr 0)) (.inl (.inl a) :: cs) x n s) =
      some (c (some (.inr 0)) cs (a :: x) n s) := fun a _ _ _ _ ↦ by
    rcases ha : aOpt with _ | d
    · have := haOpt a; rw [ha] at this; cases this
    · exact congrArg some (cfg_ext rfl rfl fun | .inl _ => rfl | .inr j => by fin_cases j <;> rfl)
  induction u₀ generalizing xr nr sr with
  | nil => exact stepOne (hnil xr nr sr)
  | cons ch cs ih =>
    rw [z9, z8]
    rcases ch with (a | ⟨⟩) | b
    · simp only [jh, x5, ze, zk,
        xm, q2, ↓reduceIte]
      exact exists_iterate_step (hal a cs xr nr sr) (ih (a :: xr) nr sr)
    · simp only [jh, xm, ↓reduceIte, z9]
      rw [show nr + ((cs.filter fun | .inl (.inr _) => true | _ => false).length + 1) =
        (nr + 1) + (cs.filter fun | .inl (.inr _) => true | _ => false).length by omega]
      exact exists_iterate_step (hun cs xr nr sr) (ih xr (nr + 1) sr)
    · simp only [jh, x5, ze, zk,
        xm, q2, ↓reduceIte]
      exact exists_iterate_step (hbo b cs xr nr sr) (ih xr nr (b :: sr))

lemma iterProg_push_state (xr : List αΓ) (m k : ℕ) (st : List Bool) (acc : List (Γ k₀)) :
    ∃ s ≤ st.length + 1,
      (flip bind (TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (iterCfg k₀ v₀ (some (.inr 2)) (z0 (fun _ ↦ []) k₀ acc)
          [] xr [] m k 0 st [])) =
        some (iterCfg k₀ v₀ (some (.inr 3))
          (z0 (fun _ ↦ []) k₀ (st.reverse.map (inA.symm ∘ Sum.inr) ++ acc))
          [] xr [] m k 0 [] []) := by
  induction st generalizing acc with
  | nil => exact stepOne (congrArg some (cfg_ext rfl rfl fun
      | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
  | cons b _ ih =>
    rw [z9, z8, x5, x3,
      ze, j4, j0, zk]
    exact stepTrans (ih (inA.symm (.inr b) :: acc)) (congrArg some (cfg_ext rfl rfl fun
      | .inl j => by by_cases hj : j = k₀ <;> [subst hj; skip] <;>
          simp [iterProg, iterCfg, iterStk, TM2.stepAux, z7, *]
      | .inr j => by fin_cases j <;> rfl))

lemma iterProg_dup_idx (xr : List αΓ) (m k t : ℕ) (acc : List (Γ k₀)) :
    ∃ s ≤ k + 1,
      (flip bind (TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (iterCfg k₀ v₀ (some (.inr 3)) (z0 (fun _ ↦ []) k₀ acc)
          [] xr [] m k t [] [])) =
        some (iterCfg k₀ v₀ (some (.inr 4))
          (z0 (fun _ ↦ []) k₀
            (zh k (inA.symm (.inl (.inr ()))) ++ acc))
          [] xr [] m 0 (t + k + 1) [] []) := by
  induction k generalizing t acc with
  | zero => exact stepOne (congrArg some (cfg_ext rfl rfl fun
      | .inl _ => rfl
      | .inr j => by fin_cases j <;> simp [iterProg, iterCfg, iterStk, TM2.stepAux,
          z7]))
  | succ k ih =>
    rw [z8, show t + (k + 1) + 1 = (t + 1) + k + 1 by omega]
    have hrec := ih (t + 1) (inA.symm (.inl (.inr ())) :: acc)
    rw [show zh k (inA.symm (.inl (.inr ()))) ++ inA.symm (.inl (.inr ())) :: acc =
        zh (k + 1) (inA.symm (.inl (.inr ()))) ++ acc by
      rw [← zk, ← ze, ← List.replicate_succ',
        z7]] at hrec
    exact stepTrans hrec (congrArg some (cfg_ext rfl rfl fun
      | .inl j => by by_cases hj : j = k₀ <;> [subst hj; skip] <;>
          simp [iterProg, iterCfg, iterStk, TM2.stepAux, z7, *]
      | .inr j => by fin_cases j <;> simp [iterProg, iterCfg, iterStk, TM2.stepAux,
          z7]))

lemma iterProg_rest_idx (ms : ∀ k : K, List (Γ k)) (xr : List αΓ) (m t i : ℕ) :
    ∃ s ≤ t + 1,
      (flip bind (TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (iterCfg k₀ v₀ (some (.inr 4)) ms [] xr [] m i t [] [])) =
        some (iterCfg k₀ v₀ (some (.inr 5)) ms [] xr [] m (i + t) 0 [] []) := by
  induction t generalizing i with
  | zero => exact stepOne (congrArg some (cfg_ext rfl rfl fun
      | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
  | succ t ih =>
    rw [z8, show i + (t + 1) = (i + 1) + t by omega]
    exact stepTrans (ih (i + 1)) (congrArg some (cfg_ext rfl rfl fun
      | .inl _ => rfl
      | .inr j => by fin_cases j <;> simp [iterProg, iterCfg, iterStk, TM2.stepAux,
          z7]))

lemma iterProg_dup_x (haOpt : ∀ _ : αΓ, aOpt.isSome)
    (xr xf : List αΓ) (m k : ℕ) (acc : List (Γ k₀)) :
    ∃ s ≤ xr.length + 1,
      (flip bind (TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (iterCfg k₀ v₀ (some (.inr 5)) (z0 (fun _ ↦ []) k₀ acc)
          [] xr xf m k 0 [] [])) =
        some (iterCfg k₀ v₀ (some (.inr 6))
          (z0 (fun _ ↦ []) k₀
            (xr.reverse.map (inA.symm ∘ Sum.inl ∘ Sum.inl) ++ acc))
          [] [] (xr.reverse ++ xf) m k 0 [] []) := by
  rcases ha : aOpt with _ | d
  · cases xr with
    | nil => exact stepOne (congrArg some (cfg_ext rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | cons a _ => have := haOpt a; rw [ha] at this; cases this
  · induction xr generalizing xf acc with
    | nil => exact stepOne (congrArg some (cfg_ext rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | cons a _ ih =>
      rw [z9, z8, x5, ze,
        zk, x3, ze, j4, j0,
        zk]
      exact stepTrans (ih (a :: xf) (inA.symm (.inl (.inl a)) :: acc))
        (congrArg some (cfg_ext rfl rfl fun
          | .inl j => by by_cases hj : j = k₀ <;> [subst hj; skip] <;>
              simp [iterProg, iterCfg, iterStk, TM2.stepAux, *]
          | .inr j => by fin_cases j <;> rfl))

lemma iterProg_rest_x (haOpt : ∀ _ : αΓ, aOpt.isSome)
    (ms : ∀ k : K, List (Γ k)) (xr xf : List αΓ) (m k : ℕ) :
    ∃ s ≤ xf.length + 1,
      (flip bind (TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (iterCfg k₀ v₀ (some (.inr 6)) ms [] xr xf m k 0 [] [])) =
        some (iterCfg k₀ v₀ (some (.inl main)) ms [] (xf.reverse ++ xr) [] m k 0 [] []) := by
  rcases ha : aOpt with _ | d
  · cases xf with
    | nil => exact stepOne (congrArg some (cfg_ext rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | cons a _ => have := haOpt a; rw [ha] at this; cases this
  · induction xf generalizing xr with
    | nil => exact stepOne (congrArg some (cfg_ext rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | cons a _ ih =>
      rw [z9, z8, x5, ze,
        zk]
      exact stepTrans (ih (a :: xr)) (congrArg some (cfg_ext rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))

lemma iterProg_collect_out (xr : List αΓ) (m k : ℕ) (u : List (Γ k₁)) (acc : List Bool) :
    ∃ s ≤ u.length + 1,
      (flip bind (TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (iterCfg k₀ v₀ (some (.inr 7)) (z0 (fun _ ↦ []) k₁ u)
          [] xr [] m k 0 acc [])) =
        some (iterCfg k₀ v₀ (some (.inr 1)) (fun _ ↦ [])
          [] xr [] m k 0 (u.reverse.map outA ++ acc) []) := by
  induction u generalizing acc with
  | nil =>
    refine stepOne ?_
    change some (TM2.stepAux (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt (.inr 7)) _ _) = _
    dsimp only [iterProg, iterCfg, iterStk, TM2.stepAux]; rw [zl]
    exact congrArg some (cfg_ext rfl rfl fun
      | .inl j => by by_cases hj : j = k₁ <;> [subst hj; skip] <;> simp [iterStk, *]
      | .inr j => by fin_cases j <;> rfl)
  | cons z _ ih =>
    rw [z9, z8, x5, x3,
      ze, j4, j0, zk]
    refine stepTrans (ih (outA z :: acc)) ?_
    change some (TM2.stepAux (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt (.inr 7)) _ _) = _
    dsimp only [iterProg, iterCfg, iterStk, TM2.stepAux]; rw [zl]
    exact congrArg some (cfg_ext rfl rfl fun
      | .inl j => by by_cases hj : j = k₁ <;> [subst hj; skip] <;> simp [iterStk, *]
      | .inr j => by fin_cases j <;> rfl)

lemma iterProg_cleanup (xr : List αΓ) (k : ℕ) (st : List Bool) :
    ∃ s ≤ xr.length + k + st.length + 3,
      (flip bind (TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (iterCfg k₀ v₀ (some (.inr 8)) (fun _ ↦ []) [] xr [] 0 k 0 st [])) =
        some (iterCfg k₀ v₀ none (fun _ ↦ []) [] [] [] 0 0 0 [] st.reverse) := by
  let p := iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt
  let c (l : Option (IterΛ Λ)) (x : List αΓ) (n : ℕ) (u o : List Bool) :
      TM2.Cfg (iterΓ Γ αΓ) (IterΛ Λ) (σ × IterScratch αΓ (Γ k₀)) :=
    iterCfg k₀ v₀ l (fun _ ↦ []) [] x [] 0 n 0 u o
  have h8 : ∀ u : List αΓ, ∃ s ≤ u.length + 1,
      (flip bind (TM2.step p))^[s] (some (c (some (.inr 8)) u k st [])) =
        some (c (some (.inr 9)) [] k st []) := fun u ↦ by
    induction u with
    | nil => exact stepOne (congrArg some (cfg_ext rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | cons _ _ ih =>
      rw [z9, z8]
      exact stepTrans ih (congrArg some (cfg_ext rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
  have h9 : ∀ n : ℕ, ∃ s ≤ n + 1,
      (flip bind (TM2.step p))^[s] (some (c (some (.inr 9)) [] n st [])) =
        some (c (some (.inr 10)) [] 0 st []) := fun n ↦ by
    induction n with
    | zero => exact stepOne (congrArg some (cfg_ext rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | succ _ ih =>
      rw [z8]
      exact stepTrans ih (congrArg some (cfg_ext rfl rfl fun
        | .inl _ => rfl
        | .inr j => by fin_cases j <;> simp [p, c, iterProg, iterCfg, iterStk, TM2.stepAux,
            z7]))
  have h10 : ∀ u acc : List Bool, ∃ s ≤ u.length + 1,
      (flip bind (TM2.step p))^[s] (some (c (some (.inr 10)) [] 0 u acc)) =
        some (c none [] 0 [] (u.reverse ++ acc)) := fun u ↦ by
    induction u with
    | nil => intro _; exact stepOne (congrArg some (cfg_ext rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | cons b _ ih =>
      intro acc; rw [z9, z8, x5, ze,
        zk]
      exact stepTrans (ih (b :: acc)) (congrArg some (cfg_ext rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
  have h10s := h10 st []; rw [zr] at h10s
  rcases exists_iterate_trans (exists_iterate_trans (h8 xr) (h9 k)) h10s with ⟨s, hs, h⟩
  exact ⟨s, hs.trans (by omega), h⟩

lemma iterProg_prep_step (haOpt : ∀ _ : αΓ, aOpt.isSome)
    (L : List αΓ) (m k : ℕ) (sk : List Bool) :
    let inStep :=
      (L.map (Sum.inl ∘ Sum.inl) ++ (zh k ()).map (Sum.inl ∘ Sum.inr) ++
        sk.map Sum.inr).map inA.symm
    ∃ s ≤ 2 * L.length + 2 * k + sk.length + 7,
      (flip bind (TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (iterCfg k₀ v₀ (some (.inr 1)) (fun _ ↦ []) [] L.reverse [] (m + 1) k 0
          sk.reverse [])) =
        some (iterCfg k₀ v₀ (some (.inl main)) (z0 (fun _ ↦ []) k₀ inStep)
          [] L.reverse [] m (k + 1) 0 [] []) := by
  intro inStep
  have hs1 : TM2.step (iterProg k₀ k₁ main v₀ progM αΓ inA outA aOpt)
      (iterCfg k₀ v₀ (some (.inr 1)) (fun _ ↦ []) [] L.reverse [] (m + 1) k 0 sk.reverse []) =
      some (iterCfg k₀ v₀ (some (.inr 2)) (z0 (fun _ ↦ []) k₀ [])
        [] L.reverse [] m k 0 sk.reverse []) :=
    congrArg some (cfg_ext rfl rfl fun
      | .inl j => by by_cases hj : j = k₀ <;> [subst hj; skip] <;>
          simp [iterProg, iterCfg, iterStk, TM2.stepAux, z7, *]
      | .inr j => by fin_cases j <;> simp [iterProg, iterCfg, iterStk, TM2.stepAux,
          z7])
  have hp2 := iterProg_push_state k₀ k₁ main v₀ progM inA outA aOpt L.reverse m k sk.reverse []
  rw [xd, zr, zx] at hp2
  have hp3 := iterProg_dup_idx k₀ k₁ main v₀ progM inA outA aOpt L.reverse m k 0
    (sk.map (inA.symm ∘ Sum.inr))
  rw [x8] at hp3
  let acc3 := zh k (inA.symm (.inl (.inr ()))) ++ sk.map (inA.symm ∘ Sum.inr)
  have hp4 := iterProg_rest_idx k₀ k₁ main v₀ progM inA outA aOpt
    (z0 (fun _ ↦ []) k₀ acc3) L.reverse m (k + 1) 0
  rw [x8] at hp4
  have hp5 := iterProg_dup_x k₀ k₁ main v₀ progM inA outA aOpt haOpt L.reverse [] m (k + 1) acc3
  have hin : L.reverse.reverse.map (inA.symm ∘ Sum.inl ∘ Sum.inl) ++ acc3 = inStep := by
    simp [inStep, acc3, x3, xx, ze, x0]
  rw [hin, xd, zr, zx] at hp5
  have hp6 := iterProg_rest_x k₀ k₁ main v₀ progM inA outA aOpt haOpt
    (z0 (fun _ ↦ []) k₀ inStep) [] L m (k + 1)
  rw [zr] at hp6
  rcases exists_iterate_step hs1 (exists_iterate_trans (exists_iterate_trans (exists_iterate_trans
    (exists_iterate_trans hp2 hp3) hp4) hp5) hp6) with ⟨s, hs, h⟩
  exact ⟨s, hs.trans (by omega), h⟩

end IterHelpers

noncomputable def iterCoreComputableInPolyTime {α αΓ : Type} [Fintype αΓ]
    {ea : α → List αΓ} (bound : α → ℕ) (init : α → List Bool)
    {step : (α × ℕ) × List Bool → List Bool}
    (Mstep : TM2ComputableInPolyTime
      (encodeProdList (encodeProdList ea Computability.unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step)
    (S : Polynomial ℕ)
    (hS : ∀ x j, j ≤ bound x → (iterUnary step init x j).length ≤ S.eval (ea x).length) :
    TM2ComputableInPolyTime
      (fun x ↦ encodeProdList (encodeProdList ea Computability.unaryUnit)
        (id : List Bool → List Bool) ((x, bound x), init x))
      (id : List Bool → List Bool) (fun x ↦ iterUnary step init x (bound x)) := by
  let _ := Mstep.tm.kDecidableEq; let _ := Mstep.tm.kFin
  let _ := Mstep.tm.ΛFin; let _ := Mstep.tm.σFin; let _ := Mstep.tm.Γk₀Fin
  let k₀ := Mstep.tm.k₀; let k₁ := Mstep.tm.k₁; let main := Mstep.tm.main
  let v₀ := Mstep.tm.initialState; let pm := Mstep.tm.m
  let inA := Mstep.inputAlphabet; let outA := Mstep.outputAlphabet
  let prog := iterProg k₀ k₁ main v₀ pm αΓ inA outA (sampleOpt αΓ)
  let pIter : Polynomial ℕ := zd 4 * zo + zd 2 * S + zd 9 +
    Mstep.time.comp (zd 2 * zo + S)
  let pTime : Polynomial ℕ := (zo + zd 1) + zo * pIter +
    (zd 2 * zo + S + zd 4)
  refine
    { tm := { K := IterK Mstep.tm.K, k₀ := .inr 0, k₁ := .inr 7, Γ := iterΓ Mstep.tm.Γ αΓ,
              Λ := IterΛ Mstep.tm.Λ, main := .inr 0,
              σ := Mstep.tm.σ × IterScratch αΓ (Mstep.tm.Γ k₀), initialState := (v₀, none),
              Γk₀Fin := inferInstanceAs (Fintype ((αΓ ⊕ Unit) ⊕ Bool)), m := prog }
      inputAlphabet := Equiv.refl ((αΓ ⊕ Unit) ⊕ Bool), outputAlphabet := Equiv.refl Bool
      time := pTime, outputsFun := fun x ↦ ?_ }
  let L := ea x; let B := bound x; let s₀ := init x
  let W := encodeProdList (encodeProdList ea Computability.unaryUnit)
    (id : List Bool → List Bool) ((x, B), s₀)
  have hN : W.length = L.length + B + s₀.length := by
    simp [W, L, B, s₀, Computability.length_unaryUnit]; omega
  have hS_mono : ∀ j ≤ B, (iterUnary step init x j).length ≤ S.eval W.length := fun j hj ↦
    (hS x j hj).trans (S.monotone_eval_nat (by change L.length ≤ W.length; omega))
  have hp0 := iterProg_split k₀ k₁ main v₀ pm inA outA (sampleOpt αΓ) W [] 0 [] sampleOpt_isSome
  have hW_x : (W.filterMap fun | .inl (.inl a) => some a | _ => none) = L := by
    simp [W, L, encodeProdList_apply, Computability.unaryUnit, x3, xx,
      xi, j2, x0]
  have hW_b : (W.filter fun | .inl (.inr _) => true | _ => false).length = B := by
    simp [W, encodeProdList_apply, Computability.unaryUnit, x3, xx,
      xc, jt, x0]
  have hW_s : (W.filterMap fun | .inr b => some b | _ => none) = s₀ := by
    simp [W, encodeProdList_apply, Computability.unaryUnit, x3, xx,
      xi, j2, x0]
  rw [zr, zr, x8, hW_x, hW_b, hW_s] at hp0
  have hOneIter : ∀ (k m : ℕ), k + (m + 1) = B →
      ∃ s ≤ pIter.eval W.length,
        (flip bind (TM2.step prog))^[s]
          (some (iterCfg k₀ v₀ (some (.inr 1)) (fun _ ↦ [])
            [] L.reverse [] (m + 1) k 0 (iterUnary step init x k).reverse [])) =
          some (iterCfg k₀ v₀ (some (.inr 1)) (fun _ ↦ [])
            [] L.reverse [] m (k + 1) 0 (iterUnary step init x (k + 1)).reverse []) := by
    intro k m hkm
    let sk := iterUnary step init x k; let sk1 := iterUnary step init x (k + 1)
    let inStep : List (Mstep.tm.Γ k₀) :=
      (encodeProdList (encodeProdList ea Computability.unaryUnit) (id : List Bool → List Bool)
        ((x, k), sk)).map inA.invFun
    let outStep : List (Mstep.tm.Γ k₁) := sk1.map outA.invFun
    have hprep := iterProg_prep_step k₀ k₁ main v₀ pm inA outA (sampleOpt αΓ)
      sampleOpt_isSome L m k sk
    have hin_eq :
        (L.map (Sum.inl ∘ Sum.inl) ++ (zh k ()).map (Sum.inl ∘ Sum.inr) ++
          sk.map Sum.inr).map inA.symm = inStep := by
      simp [inStep, L, encodeProdList_apply, Computability.unaryUnit, x3,
        xx, x0]
    dsimp only at hprep; rw [hin_eq] at hprep
    let mkStk : (∀ j, List (Mstep.tm.Γ j)) → ∀ k', List (iterΓ Mstep.tm.Γ αΓ k') :=
      fun S ↦ iterStk S [] L.reverse [] m (k + 1) 0 [] []
    let initM : TM2.Cfg Mstep.tm.Γ Mstep.tm.Λ Mstep.tm.σ := initList Mstep.tm inStep
    let haltM : TM2.Cfg Mstep.tm.Γ Mstep.tm.Λ Mstep.tm.σ := haltList Mstep.tm outStep
    rw [show iterCfg k₀ v₀ (some (.inl main))
          (z0 (fun _ ↦ []) k₀ inStep) [] L.reverse [] m (k + 1) 0 [] [] =
        liftCfg Sum.inl Sum.inl (some (.inr 7)) (fun v ↦ (v, none)) mkStk initM from
      cfg_ext rfl rfl fun
        | .inl j => by by_cases hj : j = k₀ <;> [subst hj; skip] <;>
            simp [liftCfg, mkStk, initM, initList, iterCfg, iterStk, k₀, *]
        | .inr j => by fin_cases j <;> rfl] at hprep
    have hout := Mstep.outputsFun ((x, k), sk)
    have hrun : ∃ s ≤ Mstep.time.eval
        (encodeProdList (encodeProdList ea Computability.unaryUnit) (id : List Bool → List Bool)
          ((x, k), sk)).length,
        (flip bind (TM2.step prog))^[s]
          (some (liftCfg Sum.inl Sum.inl (some (.inr 7)) (fun v ↦ (v, none)) mkStk initM)) =
          some (liftCfg Sum.inl Sum.inl (some (.inr 7)) (fun v ↦ (v, none)) mkStk haltM) :=
      ⟨hout.steps, hout.steps_le_m, iterate_liftStmt Sum.inl Sum.inl (some (.inr 7))
        Prod.fst (fun s v ↦ (v, s.2)) (fun v ↦ (v, none)) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
        mkStk (fun _ _ ↦ rfl)
        (fun S j u ↦ funext fun
          | .inl j' => by
            by_cases hj : j' = j
            · subst hj; simp [mkStk, iterStk]
            · rw [z1 (a := (Sum.inl j' : IterK Mstep.tm.K))
                (a' := Sum.inl j) (fun h ↦ hj (Sum.inl.inj h))]; simp [mkStk, iterStk, hj]
          | .inr j' => by fin_cases j' <;> rfl)
        (pm : Mstep.tm.Λ → TM2.Stmt (fun j ↦ iterΓ Mstep.tm.Γ αΓ (.inl j)) Mstep.tm.Λ Mstep.tm.σ)
        prog (fun _ ↦ rfl) hout.steps (by exact hout.evals_in_steps)⟩
    rw [show liftCfg Sum.inl Sum.inl (some (.inr 7)) (fun v ↦ (v, none)) mkStk haltM =
        iterCfg k₀ v₀ (some (.inr 7))
          (z0 (fun _ ↦ []) k₁ outStep) [] L.reverse [] m (k + 1) 0 [] [] from
      cfg_ext rfl rfl fun
        | .inl j => by by_cases hj : j = k₁ <;> [subst hj; skip] <;>
            simp [liftCfg, mkStk, haltM, haltList, iterCfg, iterStk, k₁, *]
        | .inr j => by fin_cases j <;> rfl] at hrun
    have hp7 := iterProg_collect_out k₀ k₁ main v₀ pm inA outA (sampleOpt αΓ)
      L.reverse m (k + 1) outStep []
    rw [show outStep.reverse.map outA ++ [] = sk1.reverse by
      simp [outStep, ← j5]] at hp7
    rcases exists_iterate_trans (exists_iterate_trans hprep hrun) hp7 with ⟨s, hs, h⟩
    have hsk_le : sk.length ≤ S.eval W.length := hS_mono k (by omega)
    have hsk1_le : sk1.length ≤ S.eval W.length := hS_mono (k + 1) (by omega)
    have hout_len : outStep.length = sk1.length := by simp [outStep]
    have hMstep_time : Mstep.time.eval (encodeProdList (encodeProdList ea Computability.unaryUnit)
          (id : List Bool → List Bool) ((x, k), sk)).length ≤
        (Mstep.time.comp (zd 2 * zo + S)).eval W.length := by
      rw [qv]; refine Mstep.time.monotone_eval_nat ?_
      simp only [length_encodeProdList, Computability.length_unaryUnit, id_eq, xp,
        q9, qe, xv]
      change L.length + k + sk.length ≤ 2 * W.length + S.eval W.length; omega
    refine ⟨s, hs.trans ?_, h⟩
    simp only [pIter, xp, q9, qe,
      xv]; omega
  have hLoop : ∀ (m k : ℕ), k + m = B →
      ∃ s ≤ m * pIter.eval W.length + 1,
        (flip bind (TM2.step prog))^[s]
          (some (iterCfg k₀ v₀ (some (.inr 1)) (fun _ ↦ [])
            [] L.reverse [] m k 0 (iterUnary step init x k).reverse [])) =
          some (iterCfg k₀ v₀ (some (.inr 8)) (fun _ ↦ [])
            [] L.reverse [] 0 B 0 (iterUnary step init x B).reverse []) := by
    intro m; induction m with
    | zero =>
      intro k hkm; obtain rfl : k = B := by omega
      rw [k3, x8]
      refine stepOne (congrArg some (cfg_ext rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | succ m ih =>
      intro k hkm
      rcases exists_iterate_trans (hOneIter k m hkm) (ih (k + 1) (by omega)) with ⟨s, hs, h⟩
      exact ⟨s, hs.trans (by rw [xw]; omega), h⟩
  have hpClean := iterProg_cleanup k₀ k₁ main v₀ pm inA outA (sampleOpt αΓ)
    L.reverse B (iterUnary step init x B).reverse
  rw [xd, zx, zx] at hpClean
  have hev : ∃ s ≤ pTime.eval W.length,
      (flip bind (TM2.step prog))^[s]
        (some (iterCfg k₀ v₀ (some (.inr 0)) (fun _ ↦ []) W [] [] 0 0 0 [] [])) =
        some (iterCfg k₀ v₀ none (fun _ ↦ []) [] [] [] 0 0 0 [] (iterUnary step init x B)) := by
    rcases exists_iterate_trans (exists_iterate_trans hp0 (hLoop B 0 (by omega))) hpClean
      with ⟨s, hs, h⟩
    have hmul : B * pIter.eval W.length ≤ W.length * pIter.eval W.length :=
      x1 _ (by omega)
    have hfin : (iterUnary step init x B).length ≤ S.eval W.length := hS_mono B le_rfl
    refine ⟨s, hs.trans ?_, h⟩
    simp only [pTime, xp, q9, qe,
      xv]; omega
  let instΓ0 : Fintype (iterΓ Mstep.tm.Γ αΓ (.inr 0)) :=
    inferInstanceAs (Fintype ((αΓ ⊕ Unit) ⊕ Bool))
  have hmi : x9 (Equiv.refl ((αΓ ⊕ Unit) ⊕ Bool)).invFun W = W := x6 W
  have hmo : x9 (Equiv.refl Bool).invFun (iterUnary step init x B) =
      iterUnary step init x B := x6 _
  dsimp only [id_eq]; change TM2OutputsInTime _ (x9 _ W) _ _; rw [hmi, hmo]
  exact @outputsInTimeOfExists (IterK Mstep.tm.K) _ _ (.inr 0) (.inr 7)
    (iterΓ Mstep.tm.Γ αΓ) instΓ0 (IterΛ Mstep.tm.Λ) _ (.inr 0)
    (Mstep.tm.σ × IterScratch αΓ (Mstep.tm.Γ k₀)) _ (v₀, none) prog
    W (iterUnary step init x B) (pTime.eval W.length)
    (iterCfg k₀ v₀ (some (.inr 0)) (fun _ ↦ []) W [] [] 0 0 0 [] [])
    (iterCfg k₀ v₀ none (fun _ ↦ []) [] [] [] 0 0 0 [] (iterUnary step init x B))
    ⟨rfl, rfl, rfl, fun
      | .inl _, _ => rfl | .inr j, hj => by fin_cases j <;> first | exact (hj rfl).elim | rfl⟩
    ⟨rfl, rfl, rfl, fun
      | .inl _, _ => rfl | .inr j, hj => by fin_cases j <;> first | exact (hj rfl).elim | rfl⟩ hev

end Turing

namespace Computability

lemma pfst_PL36 {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

lemma psnd_PL36 {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

lemma pconst_PL36 {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ} (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

theorem ComputableInPolyTime.of_eq {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f g : α → β} (hf : ComputableInPolyTime ea eb f) (h : ∀ x, f x = g x) :
    ComputableInPolyTime ea eb g := by have hfg : f = g := funext h; rwa [← hfg]

theorem ComputableInPolyTime.reencode {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} {g : List αΓ → List βΓ}
    (hg : ComputableInPolyTime (id : List αΓ → List αΓ) (id : List βΓ → List βΓ) g)
    (heq : ∀ x, eb (f x) = g (ea x)) : ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hg with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun (ea a) }⟩

theorem computableInPolyTime_filterMap {αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    (p : αΓ → Option βΓ) :
    ComputableInPolyTime (id : List αΓ → List αΓ) (id : List βΓ → List βΓ) (List.filterMap p) := by
  let _ := zz αΓ; let _ := zz βΓ
  exact ⟨Turing.filterMapListComputableInPolyTime αΓ βΓ p⟩

theorem computableInPolyTime_map {αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] (g : αΓ → βΓ) :
    ComputableInPolyTime (id : List αΓ → List αΓ) (id : List βΓ → List βΓ) (x9 g) :=
  (computableInPolyTime_filterMap (some ∘ g)).of_eq fun L ↦ by
    induction L with | nil => rfl | cons _ _ _ => simp

theorem ComputableInPolyTime.not {α αΓ : Type} {ea : α → List αΓ} {f : α → Bool}
    (hf : ComputableInPolyTime ea encodeBool f) :
    ComputableInPolyTime ea encodeBool (fun x ↦ !(f x)) := hf.comp ⟨Turing.notComputableInPolyTime⟩

theorem ComputableInPolyTime.and {α αΓ : Type} {ea : α → List αΓ} {f g : α → Bool}
    (hf : ComputableInPolyTime ea encodeBool f) (hg : ComputableInPolyTime ea encodeBool g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ f x && g x) :=
  (hf.prodMk hg).comp ⟨Turing.andComputableInPolyTime⟩

theorem ComputableInPolyTime.or {α αΓ : Type} {ea : α → List αΓ} {f g : α → Bool}
    (hf : ComputableInPolyTime ea encodeBool f) (hg : ComputableInPolyTime ea encodeBool g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ f x || g x) :=
  (hf.prodMk hg).comp ⟨Turing.orComputableInPolyTime⟩

theorem ComputableInPolyTime.ite {α β αΓ βΓ : Type} [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {c : α → Bool} {f g : α → β}
    (hc : ComputableInPolyTime ea encodeBool c) (hf : ComputableInPolyTime ea eb f)
    (hg : ComputableInPolyTime ea eb g) :
    ComputableInPolyTime ea eb (fun x ↦ if c x then f x else g x) := by
  let _ := zz βΓ
  rcases computableInPolyTime_iff.mp (hc.prodMk (hf.prodMk hg)) with ⟨Mp⟩
  let Ms := Turing.selectListComputableInPolyTime βΓ
  let Msel : Turing.TM2ComputableInPolyTime (encodeProdList encodeBool (encodeProdList eb eb)) eb
      (fun p : Bool × (β × β) ↦ if p.1 then p.2.1 else p.2.2) :=
    { tm := Ms.tm, inputAlphabet := Ms.inputAlphabet, outputAlphabet := Ms.outputAlphabet,
      time := Ms.time,
      outputsFun := fun ⟨b, y₁, y₂⟩ ↦ by
        have hout := Ms.outputsFun (b, (eb y₁, eb y₂))
        have heq : (if b then eb y₁ else eb y₂) = eb (if b then y₁ else y₂) := by cases b <;> rfl
        rw [heq] at hout; exact hout }
  exact computableInPolyTime_iff.mpr ⟨Mp.comp Msel⟩

theorem computableInPolyTime_length {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ (ea x).length) := by
  let _ := zz αΓ; exact ⟨Turing.lengthUnaryComputableInPolyTime ea⟩

theorem computableInPolyTime_add_unary :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) unaryUnit (fun p ↦ p.1 + p.2) :=
  ⟨Turing.addUnaryComputableInPolyTime⟩

theorem computableInPolyTime_mul_unary :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) unaryUnit (fun p ↦ p.1 * p.2) :=
  ⟨Turing.mulUnaryComputableInPolyTime⟩

theorem computableInPolyTime_succ_unary : ComputableInPolyTime unaryUnit unaryUnit Nat.succ :=
  (((computableInPolyTime_id unaryUnit).prodMk (pconst_PL36 1)).comp
    computableInPolyTime_add_unary).of_eq fun _ ↦ rfl

theorem computableInPolyTime_evalPoly_unary {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ)
    (q : Polynomial ℕ) : ComputableInPolyTime ea unaryUnit (fun x ↦ q.eval (ea x).length) := by
  let _ := zz αΓ; exact ⟨Turing.evalPolyUnary ea q⟩

lemma replicate_const (b : Bool) :
    ComputableInPolyTime unaryUnit (id : List Bool → List Bool) (fun n ↦ zh n b) :=
  (computableInPolyTime_map (fun _ : Unit ↦ b)).reencode fun n ↦ by simp [unaryUnit]

theorem computableInPolyTime_le_unary :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) encodeBool
      (fun p ↦ decide (p.1 ≤ p.2)) :=
  (((pfst_PL36.comp (replicate_const true)).prodMk psnd_PL36).comp
    ⟨Turing.unaryLeCompareComputableInPolyTime⟩).of_eq fun ⟨_, _⟩ ↦ by simp

theorem computableInPolyTime_lt_unary :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) encodeBool
      (fun p ↦ decide (p.1 < p.2)) :=
  (((pfst_PL36.comp computableInPolyTime_succ_unary).prodMk psnd_PL36).comp
    computableInPolyTime_le_unary).of_eq fun ⟨_, _⟩ ↦ rfl

theorem computableInPolyTime_eq_unary :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) encodeBool
      (fun p ↦ decide (p.1 = p.2)) := by
  refine (computableInPolyTime_le_unary.and
    ((psnd_PL36.prodMk pfst_PL36).comp computableInPolyTime_le_unary)).of_eq fun ⟨a, b⟩ ↦ ?_
  by_cases h : a = b
  · simp [h]
  · simp only [z4, decide_eq_false h, k8,
      decide_eq_false_iff_not]; omega

theorem computableInPolyTime_list_encodeBool_to_list :
    ComputableInPolyTime encodeBool (id : List Bool → List Bool) (fun b ↦ [b]) :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

theorem computableInPolyTime_list_append :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ p.1 ++ p.2) :=
  (computableInPolyTime_map (Sum.elim id id : Bool ⊕ Bool → Bool)).reencode fun ⟨_, _⟩ ↦ by
    simp [encodeProdList_apply, x0]

theorem computableInPolyTime_list_cons :
    ComputableInPolyTime (encodeProdList encodeBool (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ p.1 :: p.2) :=
  (computableInPolyTime_map (Sum.elim id id : Bool ⊕ Bool → Bool)).reencode fun ⟨_, _⟩ ↦ by
    simp [encodeProdList_apply, encodeBool, x0]

theorem computableInPolyTime_list_headD :
    ComputableInPolyTime (id : List Bool → List Bool) encodeBool (fun L ↦ L.headD false) :=
  ⟨Turing.headDBoolComputableInPolyTime⟩

theorem computableInPolyTime_list_reverse :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) List.reverse :=
  ⟨Turing.reverseBoolComputableInPolyTime⟩

theorem computableInPolyTime_list_tail :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) List.tail := by
  have hrt : ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun L ↦ L.tail.reverse) := ⟨Turing.revTailBoolComputableInPolyTime⟩
  exact (hrt.comp computableInPolyTime_list_reverse).of_eq fun L ↦ by simp

theorem computableInPolyTime_list_replicate :
    ComputableInPolyTime (encodeProdList unaryUnit encodeBool) (id : List Bool → List Bool)
      (fun p ↦ zh p.1 p.2) :=
  (ComputableInPolyTime.ite psnd_PL36 (pfst_PL36.comp (replicate_const true))
    (pfst_PL36.comp (replicate_const false))).of_eq fun ⟨_, b⟩ ↦ by cases b <;> rfl

theorem ComputableInPolyTime.iterate_unary {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {init : α → List Bool} {step : (α × ℕ) × List Bool → List Bool}
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hinit : ComputableInPolyTime ea (id : List Bool → List Bool) init)
    (hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step)
    (S : Polynomial ℕ)
    (hS : ∀ x j, j ≤ bound x → (iterUnary step init x j).length ≤ S.eval (ea x).length) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ iterUnary step init x (bound x)) := by
  rcases computableInPolyTime_iff.mp hbound with ⟨Mb⟩
  rcases computableInPolyTime_iff.mp hstep with ⟨Mstep⟩
  let _ := Mb.tm.Γk₀Fin; let _ : Fintype αΓ := x4 _ Mb.inputAlphabet
  let ea' : α → List ((αΓ ⊕ Unit) ⊕ Bool) := fun x ↦
    encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool) ((x, bound x), init x)
  have hprep : ComputableInPolyTime ea ea' id := by
    rcases computableInPolyTime_iff.mp
      (((computableInPolyTime_id ea).prodMk hbound).prodMk hinit) with ⟨Mp⟩
    exact computableInPolyTime_iff.mpr ⟨{ Mp with outputsFun := fun a ↦ Mp.outputsFun a }⟩
  exact hprep.comp ⟨Turing.iterCoreComputableInPolyTime bound init Mstep S hS⟩

theorem ComputableInPolyTime.exists_lt {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {P : α × ℕ → Bool}
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hP : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool P) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (z6 (bound x)).any (fun i ↦ P (x, i))) := by
  rcases computableInPolyTime_iff.mp hbound with ⟨Mb⟩
  let _ := Mb.tm.Γk₀Fin; let _ : Fintype αΓ := x4 _ Mb.inputAlphabet
  let step : (α × ℕ) × List Bool → List Bool := fun p ↦ [p.2.headD false || P p.1]
  have hinv : ∀ x k, iterUnary step (fun _ ↦ [false]) x k =
      [(z6 k).any (fun i ↦ P (x, i))] := fun x k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterUnary_succ, ih]; simp [step, zy]
  have hiter := hbound.iterate_unary (pconst_PL36 [false]) (step := step)
    (((psnd_PL36.comp computableInPolyTime_list_headD).or (pfst_PL36.comp hP)).comp
      computableInPolyTime_list_encodeBool_to_list)
    (zd 1) fun x j _ ↦ by rw [hinv x j]; simp
  exact (hiter.comp computableInPolyTime_list_headD).of_eq fun x ↦ by
    dsimp only [z4]; rw [hinv x (bound x)]; rfl

theorem ComputableInPolyTime.forall_lt {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {P : α × ℕ → Bool}
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hP : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool P) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (z6 (bound x)).all (fun i ↦ P (x, i))) :=
  (hbound.exists_lt hP.not).not.of_eq fun x ↦ by
    induction bound x with | zero => rfl | succ k ih => simp [zy, ih]

theorem ComputableInPolyTime.count_lt {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {P : α × ℕ → Bool}
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hP : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool P) :
    ComputableInPolyTime ea unaryUnit
      (fun x ↦ ((z6 (bound x)).filter (fun i ↦ P (x, i))).length) := by
  rcases computableInPolyTime_iff.mp hbound with ⟨Mb⟩
  let _ := Mb.tm.Γk₀Fin; let _ : Fintype αΓ := x4 _ Mb.inputAlphabet
  let step : (α × ℕ) × List Bool → List Bool := fun p ↦ if P p.1 then true :: p.2 else p.2
  have hinv : ∀ x k, (iterUnary step (fun _ ↦ []) x k).length =
      ((z6 k).filter (fun i ↦ P (x, i))).length := fun x k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iterUnary_succ]; cases h : P (x, k) <;> simp [step, h, ih, zy]
  rcases hbound.exists_output_length_poly with ⟨B, hB⟩
  have hiter := hbound.iterate_unary (pconst_PL36 []) (step := step)
    (ComputableInPolyTime.ite (pfst_PL36.comp hP)
      (((pconst_PL36 true).prodMk psnd_PL36).comp computableInPolyTime_list_cons) psnd_PL36) B fun x j hj ↦ by
    rw [hinv x j]; exact (List.length_filter_le _ _).trans (by
      simp only [qr]; exact hj.trans (by simpa [length_unaryUnit] using hB x))
  exact (hiter.comp (computableInPolyTime_length (id : List Bool → List Bool))).of_eq
    fun x ↦ hinv x (bound x)

theorem ComputableInPolyTime.build_bool_list {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {f : α × ℕ → Bool}
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hf : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool f) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ (z6 (bound x)).map (fun i ↦ f (x, i))) := by
  rcases computableInPolyTime_iff.mp hbound with ⟨Mb⟩
  let _ := Mb.tm.Γk₀Fin; let _ : Fintype αΓ := x4 _ Mb.inputAlphabet
  let step : (α × ℕ) × List Bool → List Bool := fun p ↦ f p.1 :: p.2
  have hinv : ∀ x k, iterUnary step (fun _ ↦ []) x k =
      ((z6 k).map (fun i ↦ f (x, i))).reverse := fun x k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterUnary_succ, ih]; simp [step, zy]
  rcases hbound.exists_output_length_poly with ⟨B, hB⟩
  have hiter := hbound.iterate_unary (pconst_PL36 []) (step := step)
    (((pfst_PL36.comp hf).prodMk psnd_PL36).comp computableInPolyTime_list_cons) B fun x j hj ↦ by
    rw [hinv x j]; simp only [zx, zm, qr]
    exact hj.trans (by simpa [length_unaryUnit] using hB x)
  exact (hiter.comp computableInPolyTime_list_reverse).of_eq fun x ↦ by
    dsimp only [z4]; rw [hinv x (bound x), xd]

theorem ComputableInPolyTime.build_flatMap_bool {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {f : α × ℕ → List Bool}
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hf : ComputableInPolyTime (encodeProdList ea unaryUnit) (id : List Bool → List Bool) f) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ (z6 (bound x)).flatMap (fun i ↦ f (x, i))) := by
  rcases computableInPolyTime_iff.mp hbound with ⟨Mb⟩
  let _ := Mb.tm.Γk₀Fin; let _ : Fintype αΓ := x4 _ Mb.inputAlphabet
  let step : (α × ℕ) × List Bool → List Bool := fun p ↦ p.2 ++ f p.1
  have hinv : ∀ x k, iterUnary step (fun _ ↦ []) x k =
      (z6 k).flatMap (fun i ↦ f (x, i)) := fun x k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterUnary_succ, ih]; simp [step, zy]
  rcases hbound.exists_output_length_poly with ⟨Bb, hBb⟩
  rcases hf.exists_output_length_poly with ⟨Bf, hBf⟩
  let C : Polynomial ℕ := Bf.comp (zo + Bb)
  have hlen : ∀ x j, j ≤ bound x →
      ((z6 j).flatMap (fun i ↦ f (x, i))).length ≤ j * C.eval (ea x).length := fun x j ↦ by
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj; simp only [zy, jg, zt,
        List.flatMap_nil, zr, zi]
      have h1 := ih (by omega)
      have hbf := hBf (x, j); simp only [id_eq, length_encodeProdList, length_unaryUnit] at hbf
      have hbi : j ≤ Bb.eval (ea x).length :=
        (by omega : j ≤ bound x).trans (by simpa [length_unaryUnit] using hBb x)
      have h2 : (f (x, j)).length ≤ C.eval (ea x).length := hbf.trans (by
        simp only [C, qv, xp, xv]
        exact Bf.monotone_eval_nat (by omega))
      rw [xw]; omega
  exact (hbound.iterate_unary (pconst_PL36 []) (step := step)
    ((psnd_PL36.prodMk (pfst_PL36.comp hf)).comp computableInPolyTime_list_append) (Bb * C) fun x j hj ↦ by
      rw [hinv x j, q9]
      exact (hlen x j hj).trans (x1 _
        (hj.trans (by simpa [length_unaryUnit] using hBb x)))).of_eq fun x ↦ hinv x (bound x)

theorem computableInPolyTime_sub_unary :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) unaryUnit (fun p ↦ p.1 - p.2) := by
  let enc := encodeProdList unaryUnit unaryUnit
  let init : ℕ × ℕ → List Bool := fun p ↦ zh p.1 true
  let step : ((ℕ × ℕ) × ℕ) × List Bool → List Bool := fun p ↦ p.2.tail
  have hinv : ∀ p k, iterUnary step init p k = zh (p.1 - k) true := fun ⟨a, _⟩ k ↦ by
    induction k with
    | zero => simp [init]
    | succ k ih =>
      rw [iterUnary_succ, ih]; dsimp only [step]
      cases h : a - k with
      | zero => simp [show a - (k + 1) = 0 by omega]
      | succ m => simp [show a - (k + 1) = m by omega, z7]
  have hiter := psnd_PL36.iterate_unary (ea := enc) (init := init) (step := step)
    (pfst_PL36.comp (replicate_const true)) (psnd_PL36.comp computableInPolyTime_list_tail) zo
    fun ⟨a, b⟩ j _ ↦ by
      rw [hinv (a, b) j]; simp only [enc, List.length_replicate, xv,
        length_encodeProdList, length_unaryUnit]; omega
  exact (hiter.comp (computableInPolyTime_length (id : List Bool → List Bool))).of_eq
    fun ⟨a, b⟩ ↦ by dsimp only [z4]; rw [hinv (a, b) b]; simp

theorem computableInPolyTime_list_getD :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit) encodeBool
      (fun p ↦ p.1.getD p.2 false) := by
  let enc := encodeProdList (id : List Bool → List Bool) unaryUnit
  let step : ((List Bool × ℕ) × ℕ) × List Bool → List Bool := fun p ↦ p.2.tail
  have htail_drop : ∀ (k : ℕ) (L : List Bool), (L.drop k).tail = L.drop (k + 1) := fun k ↦ by
    induction k with
    | zero => intro L; cases L <;> rfl
    | succ _ ih => intro L; cases L with | nil => rfl | cons _ xs => exact ih xs
  have hinv : ∀ p k, iterUnary step Prod.fst p k = p.1.drop k := fun ⟨L, _⟩ k ↦ by
    induction k with | zero => rfl | succ k ih => rw [iterUnary_succ, ih]; exact htail_drop k L
  have hdrop_head : ∀ (k : ℕ) (L : List Bool), (L.drop k).headD false = L.getD k false := fun k ↦ by
    induction k with
    | zero => intro L; cases L <;> rfl
    | succ _ ih => intro L; cases L with | nil => rfl | cons _ xs => exact ih xs
  have hiter := psnd_PL36.iterate_unary (ea := enc) (step := step) pfst_PL36
    (psnd_PL36.comp computableInPolyTime_list_tail) zo fun ⟨L, i⟩ j _ ↦ by
      rw [hinv (L, i) j]; simp only [enc, List.length_drop, xv,
        length_encodeProdList, id_eq, length_unaryUnit]; omega
  exact (hiter.comp computableInPolyTime_list_headD).of_eq fun ⟨L, i⟩ ↦ by
    dsimp only [z4]; rw [hinv (L, i) i]; exact hdrop_head i L

lemma count_range_lt_eq (n k : ℕ) (hkn : k ≤ n) :
    ((z6 n).filter (fun i ↦ decide (i < k))).length = k := by
  induction n with
  | zero => simp [show k = 0 by omega]
  | succ n ih =>
    by_cases h : k ≤ n
    · simp only [zy, xc, zi, xm,
        List.filter_nil, show decide (n < k) = false by simp; omega]; simpa using ih h
    · obtain rfl : k = n + 1 := by omega
      rw [kc.mpr fun i hi ↦ by simp only [q1] at hi; simp [hi],
        qr]

theorem computableInPolyTime_div_unary :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) unaryUnit (fun p ↦ p.1 / p.2) := by
  let enc := encodeProdList (encodeProdList unaryUnit unaryUnit) unaryUnit
  have ha : ComputableInPolyTime enc unaryUnit (fun q : (ℕ × ℕ) × ℕ ↦ q.1.1) := pfst_PL36.comp pfst_PL36
  have hb : ComputableInPolyTime enc unaryUnit (fun q : (ℕ × ℕ) × ℕ ↦ q.1.2) := pfst_PL36.comp psnd_PL36
  have hpos : ComputableInPolyTime enc encodeBool (fun q : (ℕ × ℕ) × ℕ ↦ decide (0 < q.1.2)) :=
    ((pconst_PL36 0).prodMk hb).comp computableInPolyTime_lt_unary
  have hle : ComputableInPolyTime enc encodeBool
      (fun q : (ℕ × ℕ) × ℕ ↦ decide ((q.2 + 1) * q.1.2 ≤ q.1.1)) :=
    ((((psnd_PL36.comp computableInPolyTime_succ_unary).prodMk hb).comp
      computableInPolyTime_mul_unary).prodMk ha).comp computableInPolyTime_le_unary
  refine (pfst_PL36.count_lt (hpos.and hle)).of_eq fun ⟨a, b⟩ ↦ ?_
  by_cases hb0 : b = 0
  · subst hb0; simp
  · have hbp : 0 < b := Nat.pos_of_ne_zero hb0
    have hpred : (fun i ↦ decide (0 < b) && decide ((i + 1) * b ≤ a)) =
        (fun i ↦ decide (i < a / b)) := funext fun i ↦ by
      simp only [hbp, decide_true, Bool.true_and, decide_eq_decide]
      exact ⟨fun h ↦ by have := (k4 hbp).mpr h; omega,
        fun h ↦ (k4 hbp).mp (by omega)⟩
    rw [hpred]; exact count_range_lt_eq a (a / b) (Nat.div_le_self a b)

theorem computableInPolyTime_mod_unary :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) unaryUnit (fun p ↦ p.1 % p.2) :=
  ((pfst_PL36.prodMk ((psnd_PL36.prodMk computableInPolyTime_div_unary).comp
    computableInPolyTime_mul_unary)).comp computableInPolyTime_sub_unary).of_eq fun ⟨a, b⟩ ↦ by
      dsimp only [z4]; have h := Nat.div_add_mod a b; omega

end Computability

end

end PLM36

section PLM56

section

open Computability

namespace PaperLib.Computability

theorem polyTime_list_append {α αΓ : Type} {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime ea (id : List Bool → List Bool) g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

theorem polyTime_list_replicate {α αΓ : Type} {ea : α → List αΓ} {fn : α → ℕ} {fb : α → Bool}
    (hfn : ComputableInPolyTime ea unaryUnit fn)
    (hfb : ComputableInPolyTime ea encodeBool fb) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ zh (fn x) (fb x)) :=
  (hfn.prodMk hfb).comp computableInPolyTime_list_replicate

end PaperLib.Computability

end

end PLM56

open Finset Function Relation

variable {V : Type*}

variable {V : Type*}

variable {V : Type*}

variable {V : Type*}

variable {V : Type*}

variable {V : Type*} [Fintype V]

variable {V W : Type*}

open Function

variable {V W : Type*}

open Finset

variable {V : Type*}

variable {V : Type*}

variable {V : Type*}

open Finset Function Relation

variable {V : Type*}

variable {V : Type*}

variable {V : Type*}

variable {V W : Type*}

variable {V : Type*}

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

section PLM44

section

namespace Computability

def encodeUnaryNat (k : ℕ) : List Bool := zh k true ++ [false]

lemma encodeUnaryNat_def (k : ℕ) : encodeUnaryNat k = zh k true ++ [false] := rfl

@[simp] lemma length_encodeUnaryNat (k : ℕ) : (encodeUnaryNat k).length = k + 1 := by
  simp [encodeUnaryNat]

end Computability

end

end PLM44

section PLM45

section

namespace Computability

theorem ComputableInPolyTime.of_encode_eq {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} {g : α → List βΓ}
    (hg : ComputableInPolyTime ea (id : List βΓ → List βΓ) g)
    (heq : ∀ x, eb (f x) = g x) : ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hg with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
       time := M.time, outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun a }⟩

section LocalCombinators

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

lemma pfst_PL45 [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

lemma psnd_PL45 [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

lemma pconst_PL45 [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

lemma peq_PL45 {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

lemma papp_PL45 {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

lemma pgetD_PL45 {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

end LocalCombinators

def falseBefore (L : List Bool) (p : ℕ) : ℕ :=
  ((z6 p).filter (fun q ↦ !(L.getD q false))).length

lemma falseBefore_def (L : List Bool) (p : ℕ) :
    falseBefore L p = ((z6 p).filter (fun q ↦ !(L.getD q false))).length := rfl

def nthUnaryToken (L : List Bool) (r : ℕ) : ℕ :=
  ((z6 L.length).filter (fun p ↦ L.getD p false && decide (falseBefore L p = r))).length

lemma nthUnaryToken_def (L : List Bool) (r : ℕ) :
    nthUnaryToken L r =
      ((z6 L.length).filter
        (fun p ↦ L.getD p false && decide (falseBefore L p = r))).length := rfl

lemma list_range_add_PL45 (a b : ℕ) :
    z6 (a + b) = z6 a ++ (z6 b).map (a + ·) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, zy, ih, zy,
      x3, j4, j0, ze]

lemma getD_encodeUnaryNat_append_lt (k : ℕ) (rest : List Bool) {q : ℕ} (hq : q < k) :
    (encodeUnaryNat k ++ rest).getD q false = true := by
  rw [encodeUnaryNat_def, ze, zw,
    x7 (by simp [hq]), List.getElem?_replicate]
  simp [hq]

lemma getD_encodeUnaryNat_append_eq (k : ℕ) (rest : List Bool) :
    (encodeUnaryNat k ++ rest).getD k false = false := by
  rw [encodeUnaryNat_def, ze, zk, zw,
    zv (by simp)]
  simp

lemma getD_encodeUnaryNat_append_add (k : ℕ) (rest : List Bool) (q : ℕ) :
    (encodeUnaryNat k ++ rest).getD (k + 1 + q) false = rest.getD q false := by
  rw [zw, zw,
    zv (by simp)]
  simp [show k + 1 + q - (k + 1) = q by omega]

lemma falseBefore_encodeUnaryNat_append_le (k : ℕ) (rest : List Bool) {p : ℕ}
    (hp : p ≤ k) : falseBefore (encodeUnaryNat k ++ rest) p = 0 := by
  rw [falseBefore_def, j8, jb]
  intro q hq
  have hqk : q < k := (q1.mp hq).trans_le hp
  rw [getD_encodeUnaryNat_append_lt k rest hqk]
  simp

lemma falseBefore_encodeUnaryNat_append_add (k : ℕ) (rest : List Bool) (q : ℕ) :
    falseBefore (encodeUnaryNat k ++ rest) (k + 1 + q) = falseBefore rest q + 1 := by
  rw [falseBefore_def, list_range_add_PL45 (k + 1) q, zy, xc,
    xc, zi, zi]
  have h1 : ((z6 k).filter fun i ↦ !((encodeUnaryNat k ++ rest).getD i false)).length =
      0 := falseBefore_encodeUnaryNat_append_le k rest le_rfl
  have h2 : ([k].filter fun i ↦ !((encodeUnaryNat k ++ rest).getD i false)).length = 1 := by
    rw [xm, getD_encodeUnaryNat_append_eq]
    simp
  have h3 : (((z6 q).map (k + 1 + ·)).filter
      fun i ↦ !((encodeUnaryNat k ++ rest).getD i false)).length = falseBefore rest q := by
    rw [jt, zm, falseBefore_def]
    congr 1; refine ke fun i _ ↦ ?_
    dsimp only [x0]
    rw [getD_encodeUnaryNat_append_add]
  omega

theorem nthUnaryToken_encodeUnaryNat_append (k : ℕ) (rest : List Bool) (r : ℕ) :
    nthUnaryToken (encodeUnaryNat k ++ rest) r =
      match r with | 0 => k | r' + 1 => nthUnaryToken rest r' := by
  rw [nthUnaryToken_def, zi, length_encodeUnaryNat, list_range_add_PL45 (k + 1),
    zy, xc, xc, zi,
    zi]
  have hmid : ([k].filter fun p ↦ (encodeUnaryNat k ++ rest).getD p false &&
      decide (falseBefore (encodeUnaryNat k ++ rest) p = r)).length = 0 := by
    rw [xm, getD_encodeUnaryNat_append_eq]
    simp
  cases r with
  | zero =>
    have hpre : ((z6 k).filter fun p ↦ (encodeUnaryNat k ++ rest).getD p false &&
        decide (falseBefore (encodeUnaryNat k ++ rest) p = 0)).length = k := by
      rw [kc.mpr fun p hp ↦ ?_, qr]
      have hpk : p < k := q1.mp hp
      rw [getD_encodeUnaryNat_append_lt k rest hpk,
        falseBefore_encodeUnaryNat_append_le k rest hpk.le]
      rfl
    have hpost : (((z6 rest.length).map (k + 1 + ·)).filter fun p ↦
        (encodeUnaryNat k ++ rest).getD p false &&
          decide (falseBefore (encodeUnaryNat k ++ rest) p = 0)).length = 0 := by
      rw [j8, jb]
      intro p hp
      rcases xh.mp hp with ⟨q, _, rfl⟩
      simp [falseBefore_encodeUnaryNat_append_add]
    dsimp only; omega
  | succ r' =>
    have hpre : ((z6 k).filter fun p ↦ (encodeUnaryNat k ++ rest).getD p false &&
        decide (falseBefore (encodeUnaryNat k ++ rest) p = r' + 1)).length = 0 := by
      rw [j8, jb]
      intro p hp
      have hpk : p < k := q1.mp hp
      simp [falseBefore_encodeUnaryNat_append_le k rest hpk.le]
    have hpost : (((z6 rest.length).map (k + 1 + ·)).filter fun p ↦
        (encodeUnaryNat k ++ rest).getD p false &&
          decide (falseBefore (encodeUnaryNat k ++ rest) p = r' + 1)).length =
        nthUnaryToken rest r' := by
      rw [jt, zm, nthUnaryToken_def]
      congr 1; refine ke fun q _ ↦ ?_
      dsimp only [x0]
      rw [getD_encodeUnaryNat_append_add, falseBefore_encodeUnaryNat_append_add]
      simp
    dsimp only; omega

@[simp] theorem nthUnaryToken_flatMap_encodeUnaryNat (ts : List ℕ) (r : ℕ) :
    nthUnaryToken (ts.flatMap encodeUnaryNat) r = ts.getD r 0 := by
  induction ts generalizing r with
  | nil => simp [nthUnaryToken]
  | cons k ts ih =>
    rw [zt, nthUnaryToken_encodeUnaryNat_append]
    cases r with
    | zero => rfl
    | succ r' => exact ih r'

theorem computableInPolyTime_falseBefore :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit
      (fun p ↦ falseBefore p.1 p.2) :=
  psnd_PL45.count_lt (pgetD_PL45 (pfst_PL45.comp pfst_PL45) psnd_PL45).not

theorem computableInPolyTime_nthUnaryToken :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit
      (fun p ↦ nthUnaryToken p.1 p.2) := by
  let enc := encodeProdList (id : List Bool → List Bool) unaryUnit
  have hbound : ComputableInPolyTime enc unaryUnit (fun p : List Bool × ℕ ↦ p.1.length) :=
    pfst_PL45.comp (computableInPolyTime_length (id : List Bool → List Bool))
  have hL : ComputableInPolyTime (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
      (fun q : (List Bool × ℕ) × ℕ ↦ q.1.1) := pfst_PL45.comp pfst_PL45
  have hr : ComputableInPolyTime (encodeProdList enc unaryUnit) unaryUnit
      (fun q : (List Bool × ℕ) × ℕ ↦ q.1.2) := pfst_PL45.comp psnd_PL45
  have hfb : ComputableInPolyTime (encodeProdList enc unaryUnit) unaryUnit
      (fun q : (List Bool × ℕ) × ℕ ↦ falseBefore q.1.1 q.2) :=
    (hL.prodMk psnd_PL45).comp computableInPolyTime_falseBefore
  exact hbound.count_lt ((pgetD_PL45 hL psnd_PL45).and (peq_PL45 hfb hr))

theorem computableInPolyTime_encodeUnaryNat :
    ComputableInPolyTime unaryUnit (id : List Bool → List Bool) encodeUnaryNat :=
  papp_PL45 (((computableInPolyTime_id unaryUnit).prodMk (pconst_PL45 true)).comp
    computableInPolyTime_list_replicate) (pconst_PL45 [false])

end Computability

end

end PLM45

section PLM46

section

namespace Computability

abbrev ThreeSATLiteral (n : ℕ) : Type := Fin n × Bool

abbrev ThreeSATClause (n : ℕ) : Type := ThreeSATLiteral n × ThreeSATLiteral n × ThreeSATLiteral n

namespace ThreeSATClause

def Satisfies {n : ℕ} (c : ThreeSATClause n) (τ : Fin n → Bool) : Prop :=
  τ c.1.1 = c.1.2 ∨ τ c.2.1.1 = c.2.1.2 ∨ τ c.2.2.1 = c.2.2.2

@[simp] lemma satisfies_iff {n : ℕ} {c : ThreeSATClause n} {τ : Fin n → Bool} :
    c.Satisfies τ ↔ τ c.1.1 = c.1.2 ∨ τ c.2.1.1 = c.2.1.2 ∨ τ c.2.2.1 = c.2.2.2 := Iff.rfl

instance instDecidableSatisfies {n : ℕ} (c : ThreeSATClause n) (τ : Fin n → Bool) :
    Decidable (c.Satisfies τ) :=
  inferInstanceAs (Decidable (τ c.1.1 = c.1.2 ∨ τ c.2.1.1 = c.2.1.2 ∨ τ c.2.2.1 = c.2.2.2))

end ThreeSATClause

structure ThreeSATInstance where

  numVars : ℕ

  clauses : List (ThreeSATClause numVars)
  deriving DecidableEq

theorem ThreeSATInstance.ext {Φ₁ Φ₂ : ThreeSATInstance}
    (hn : Φ₁.numVars = Φ₂.numVars) (hc : HEq Φ₁.clauses Φ₂.clauses) : Φ₁ = Φ₂ := by
  cases Φ₁; cases Φ₂; simp only at hn hc; subst hn; cases hc; rfl

namespace ThreeSATInstance

def IsSatisfiable (Φ : ThreeSATInstance) : Prop :=
  ∃ τ : Fin Φ.numVars → Bool, ∀ c ∈ Φ.clauses, c.Satisfies τ

@[simp] lemma isSatisfiable_iff {Φ : ThreeSATInstance} :
    Φ.IsSatisfiable ↔ ∃ τ : Fin Φ.numVars → Bool, ∀ c ∈ Φ.clauses, c.Satisfies τ := Iff.rfl

instance instDecidableIsSatisfiable (Φ : ThreeSATInstance) : Decidable Φ.IsSatisfiable :=
  inferInstanceAs (Decidable (∃ τ : Fin Φ.numVars → Bool, ∀ c ∈ Φ.clauses, c.Satisfies τ))

end ThreeSATInstance

def threeSATLanguage : Set ThreeSATInstance := {Φ | Φ.IsSatisfiable}

@[simp] lemma mem_threeSATLanguage_iff {Φ : ThreeSATInstance} :
    Φ ∈ threeSATLanguage ↔ Φ.IsSatisfiable := Iff.rfl

def encodeThreeSAT (Φ : ThreeSATInstance) : List Bool :=
  encodeUnaryNat Φ.numVars ++ Φ.clauses.flatMap fun c ↦
    encodeUnaryNat c.1.1.1 ++ encodeUnaryNat (cond c.1.2 1 0) ++
    encodeUnaryNat c.2.1.1.1 ++ encodeUnaryNat (cond c.2.1.2 1 0) ++
    encodeUnaryNat c.2.2.1.1 ++ encodeUnaryNat (cond c.2.2.2 1 0)

lemma encodeThreeSAT_def (Φ : ThreeSATInstance) :
    encodeThreeSAT Φ = encodeUnaryNat Φ.numVars ++ Φ.clauses.flatMap fun c ↦
      encodeUnaryNat c.1.1.1 ++ encodeUnaryNat (cond c.1.2 1 0) ++
      encodeUnaryNat c.2.1.1.1 ++ encodeUnaryNat (cond c.2.1.2 1 0) ++
      encodeUnaryNat c.2.2.1.1 ++ encodeUnaryNat (cond c.2.2.2 1 0) := rfl

def clauseRow {n : ℕ} (c : ThreeSATClause n) : List ℕ :=
  [c.1.1.1, cond c.1.2 1 0, c.2.1.1.1, cond c.2.1.2 1 0, c.2.2.1.1, cond c.2.2.2 1 0]

def threeSATTokens (Φ : ThreeSATInstance) : List ℕ :=
  Φ.numVars :: Φ.clauses.flatMap clauseRow

lemma encodeThreeSAT_eq_flatMap_tokens (Φ : ThreeSATInstance) :
    encodeThreeSAT Φ = (threeSATTokens Φ).flatMap encodeUnaryNat := by
  rw [encodeThreeSAT_def, threeSATTokens, zt, List.flatMap_assoc]
  congr 1; exact jl fun _ _ ↦ by simp [clauseRow, ze]

lemma filterMap_false_flatMap_encodeUnaryNat_PL46 (ts : List ℕ) :
    (ts.flatMap encodeUnaryNat).filterMap (fun b ↦ if b then none else some ()) =
      unaryUnit ts.length := by
  induction ts with
  | nil => simp [unaryUnit_zero]
  | cons k ts ih =>
    have hrep : (zh k true).filterMap (fun b ↦ if b then none else some ()) = [] := by
      induction k with | zero => rfl | succ k ihk => simp [z7, ihk]
    rw [zt, xi, encodeUnaryNat_def, xi, hrep,
      ih, z9, unaryUnit_succ]; rfl

lemma filterMap_false_encodeThreeSAT (Φ : ThreeSATInstance) :
    (encodeThreeSAT Φ).filterMap (fun b ↦ if b then none else some ()) =
      unaryUnit (1 + 6 * Φ.clauses.length) := by
  rw [encodeThreeSAT_eq_flatMap_tokens, filterMap_false_flatMap_encodeUnaryNat_PL46]
  congr 1; simp [threeSATTokens, clauseRow, qz, List.map_const',
    kd, j9, xo]

lemma flatMap_six_getD {α : Type*} (f : α → List ℕ) (hf : ∀ a, (f a).length = 6)
    (L : List α) (j r : ℕ) (hr : r < 6) :
    (L.flatMap f).getD (6 * j + r) 0 = (L[j]?.map fun a ↦ (f a).getD r 0).getD 0 := by
  induction L generalizing j with
  | nil => simp
  | cons a as ih =>
    rw [zt, zw]
    cases j with
    | zero =>
      rw [Nat.mul_zero, x8, x7 (by rw [hf]; omega)]
      simp [zw]
    | succ j' =>
      rw [zv (by rw [hf]; omega),
        show 6 * (j' + 1) + r - (f a).length = 6 * j' + r by rw [hf]; omega,
        ← zw, ih j']; rfl

lemma nthUnaryToken_encodeThreeSAT (Φ : ThreeSATInstance) (r : ℕ) :
    nthUnaryToken (encodeThreeSAT Φ) r = (threeSATTokens Φ).getD r 0 := by
  rw [encodeThreeSAT_eq_flatMap_tokens, nthUnaryToken_flatMap_encodeUnaryNat]

lemma decide_cond_one_zero (b : Bool) : decide ((cond b 1 0 : ℕ) = 1) = b := by
  cases b <;> rfl

lemma clauseToken_eq_map_getD (Φ : ThreeSATInstance) (j r : ℕ) (hr : r < 6) :
    nthUnaryToken (encodeThreeSAT Φ) (6 * j + (r + 1)) =
      (Φ.clauses[j]?.map fun c ↦ (clauseRow c).getD r 0).getD 0 := by
  rw [show 6 * j + (r + 1) = (6 * j + r) + 1 by omega, nthUnaryToken_encodeThreeSAT,
    threeSATTokens, List.getD_cons_succ, flatMap_six_getD _ (fun _ ↦ rfl) Φ.clauses j r hr]

section LocalCombinators

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

lemma pfst_PL46 [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

lemma psnd_PL46 [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

lemma pconst_PL46 [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

lemma padd_PL46 {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

lemma pmul_PL46 {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

lemma psub_PL46 {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

lemma pdiv_PL46 {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

lemma peq_PL46 {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

lemma papp_PL46 {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

end LocalCombinators

theorem threeSAT_encode_id :
    ComputableInPolyTime encodeThreeSAT (id : List Bool → List Bool) encodeThreeSAT :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

theorem computableInPolyTime_numVars_threeSAT :
    ComputableInPolyTime encodeThreeSAT unaryUnit (fun Φ ↦ Φ.numVars) :=
  ((threeSAT_encode_id.prodMk (pconst_PL46 0)).comp computableInPolyTime_nthUnaryToken).of_eq
    fun Φ ↦ nthUnaryToken_encodeThreeSAT Φ 0

theorem computableInPolyTime_numClauses_threeSAT :
    ComputableInPolyTime encodeThreeSAT unaryUnit (fun Φ ↦ Φ.clauses.length) := by
  have htok : ComputableInPolyTime encodeThreeSAT unaryUnit (fun Φ ↦ 1 + 6 * Φ.clauses.length) :=
    (computableInPolyTime_filterMap (fun b : Bool ↦ if b then none else some ())).reencode
      fun Φ ↦ (filterMap_false_encodeThreeSAT Φ).symm
  exact (pdiv_PL46 (psub_PL46 htok (pconst_PL46 1)) (pconst_PL46 6)).of_eq fun _ ↦ by omega

lemma computableInPolyTime_clauseToken_threeSAT (off : ℕ) :
    ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) unaryUnit
      (fun p ↦ nthUnaryToken (encodeThreeSAT p.1) (6 * p.2 + off)) :=
  ((pfst_PL46.comp threeSAT_encode_id).prodMk
    (padd_PL46 (pmul_PL46 (pconst_PL46 6) psnd_PL46) (pconst_PL46 off))).comp computableInPolyTime_nthUnaryToken

def clauseLit1Var (Φ : ThreeSATInstance) (j : ℕ) : ℕ := (Φ.clauses[j]?.map fun c ↦ c.1.1.1).getD 0

def clauseLit1Pol (Φ : ThreeSATInstance) (j : ℕ) : Bool :=
  (Φ.clauses[j]?.map fun c ↦ c.1.2).getD false

def clauseLit2Var (Φ : ThreeSATInstance) (j : ℕ) : ℕ := (Φ.clauses[j]?.map fun c ↦ c.2.1.1.1).getD 0

def clauseLit2Pol (Φ : ThreeSATInstance) (j : ℕ) : Bool :=
  (Φ.clauses[j]?.map fun c ↦ c.2.1.2).getD false

def clauseLit3Var (Φ : ThreeSATInstance) (j : ℕ) : ℕ := (Φ.clauses[j]?.map fun c ↦ c.2.2.1.1).getD 0

def clauseLit3Pol (Φ : ThreeSATInstance) (j : ℕ) : Bool :=
  (Φ.clauses[j]?.map fun c ↦ c.2.2.2).getD false

lemma clauseLit1Pol_def (Φ : ThreeSATInstance) (j : ℕ) :
    clauseLit1Pol Φ j = (Φ.clauses[j]?.map fun c ↦ c.1.2).getD false := rfl

lemma clauseLit2Pol_def (Φ : ThreeSATInstance) (j : ℕ) :
    clauseLit2Pol Φ j = (Φ.clauses[j]?.map fun c ↦ c.2.1.2).getD false := rfl

lemma clauseLit3Pol_def (Φ : ThreeSATInstance) (j : ℕ) :
    clauseLit3Pol Φ j = (Φ.clauses[j]?.map fun c ↦ c.2.2.2).getD false := rfl

@[simp] lemma clauseLit1Var_of_lt {Φ : ThreeSATInstance} {j : ℕ}
    (hj : j < Φ.clauses.length) : clauseLit1Var Φ j = (Φ.clauses[j]'hj).1.1.val := by
  simp [clauseLit1Var, zj hj]

@[simp] lemma clauseLit1Pol_of_lt {Φ : ThreeSATInstance} {j : ℕ}
    (hj : j < Φ.clauses.length) : clauseLit1Pol Φ j = (Φ.clauses[j]'hj).1.2 := by
  simp [clauseLit1Pol, zj hj]

@[simp] lemma clauseLit2Var_of_lt {Φ : ThreeSATInstance} {j : ℕ}
    (hj : j < Φ.clauses.length) : clauseLit2Var Φ j = (Φ.clauses[j]'hj).2.1.1.val := by
  simp [clauseLit2Var, zj hj]

@[simp] lemma clauseLit2Pol_of_lt {Φ : ThreeSATInstance} {j : ℕ}
    (hj : j < Φ.clauses.length) : clauseLit2Pol Φ j = (Φ.clauses[j]'hj).2.1.2 := by
  simp [clauseLit2Pol, zj hj]

@[simp] lemma clauseLit3Var_of_lt {Φ : ThreeSATInstance} {j : ℕ}
    (hj : j < Φ.clauses.length) : clauseLit3Var Φ j = (Φ.clauses[j]'hj).2.2.1.val := by
  simp [clauseLit3Var, zj hj]

@[simp] lemma clauseLit3Pol_of_lt {Φ : ThreeSATInstance} {j : ℕ}
    (hj : j < Φ.clauses.length) : clauseLit3Pol Φ j = (Φ.clauses[j]'hj).2.2.2 := by
  simp [clauseLit3Pol, zj hj]

lemma poly_clauseVar (r : ℕ) (hr : r < 6) (f : ThreeSATInstance → ℕ → ℕ)
    (hf : ∀ Φ j, f Φ j = (Φ.clauses[j]?.map fun c ↦ (clauseRow c).getD r 0).getD 0) :
    ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) unaryUnit
      (fun p ↦ f p.1 p.2) :=
  (computableInPolyTime_clauseToken_threeSAT (r + 1)).of_eq fun ⟨Φ, j⟩ ↦ by
    rw [hf, clauseToken_eq_map_getD Φ j r hr]

lemma poly_clausePol (r : ℕ) (hr : r < 6) (f : ThreeSATInstance → ℕ → Bool)
    (hf : ∀ Φ j, f Φ j = decide ((Φ.clauses[j]?.map fun c ↦ (clauseRow c).getD r 0).getD 0 = 1)) :
    ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) encodeBool
      (fun p ↦ f p.1 p.2) :=
  (peq_PL46 (computableInPolyTime_clauseToken_threeSAT (r + 1)) (pconst_PL46 1)).of_eq fun ⟨Φ, j⟩ ↦ by
    dsimp only; rw [hf, clauseToken_eq_map_getD Φ j r hr]

theorem computableInPolyTime_clauseLit1Var :
    ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) unaryUnit
      (fun p ↦ clauseLit1Var p.1 p.2) := poly_clauseVar 0 (by omega) clauseLit1Var fun _ _ ↦ rfl

theorem computableInPolyTime_clauseLit1Pol :
    ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) encodeBool
      (fun p ↦ clauseLit1Pol p.1 p.2) := poly_clausePol 1 (by omega) clauseLit1Pol fun Φ j ↦ by
  rw [clauseLit1Pol_def]; cases Φ.clauses[j]? <;> [rfl; exact (decide_cond_one_zero _).symm]

theorem computableInPolyTime_clauseLit2Var :
    ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) unaryUnit
      (fun p ↦ clauseLit2Var p.1 p.2) := poly_clauseVar 2 (by omega) clauseLit2Var fun _ _ ↦ rfl

theorem computableInPolyTime_clauseLit2Pol :
    ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) encodeBool
      (fun p ↦ clauseLit2Pol p.1 p.2) := poly_clausePol 3 (by omega) clauseLit2Pol fun Φ j ↦ by
  rw [clauseLit2Pol_def]; cases Φ.clauses[j]? <;> [rfl; exact (decide_cond_one_zero _).symm]

theorem computableInPolyTime_clauseLit3Var :
    ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) unaryUnit
      (fun p ↦ clauseLit3Var p.1 p.2) := poly_clauseVar 4 (by omega) clauseLit3Var fun _ _ ↦ rfl

theorem computableInPolyTime_clauseLit3Pol :
    ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) encodeBool
      (fun p ↦ clauseLit3Pol p.1 p.2) := poly_clausePol 5 (by omega) clauseLit3Pol fun Φ j ↦ by
  rw [clauseLit3Pol_def]; cases Φ.clauses[j]? <;> [rfl; exact (decide_cond_one_zero _).symm]

abbrev GadgetLit (M : ℕ) : Type := (Fin M ⊕ ℕ) × Bool

abbrev GadgetClause (M : ℕ) : Type := GadgetLit M × GadgetLit M × GadgetLit M

def evalGadgetLit {M : ℕ} (w : Fin M → Bool) (aux : ℕ → Bool) (l : GadgetLit M) : Bool :=
  (match l.1 with | .inl i => w i | .inr a => aux a) == l.2

@[simp] lemma evalGadgetLit_inl {M : ℕ} (w : Fin M → Bool) (aux : ℕ → Bool)
    (i : Fin M) (p : Bool) : evalGadgetLit w aux (.inl i, p) = (w i == p) := rfl

@[simp] lemma evalGadgetLit_inr {M : ℕ} (w : Fin M → Bool) (aux : ℕ → Bool)
    (a : ℕ) (p : Bool) : evalGadgetLit w aux (.inr a, p) = (aux a == p) := rfl

def evalRawClause {M : ℕ} (w : Fin M → Bool) (aux : ℕ → Bool)
    (ls : List (GadgetLit M)) : Bool := ls.any (evalGadgetLit w aux)

def evalGadgetClause {M : ℕ} (w : Fin M → Bool) (aux : ℕ → Bool) (c : GadgetClause M) : Bool :=
  evalGadgetLit w aux c.1 || evalGadgetLit w aux c.2.1 || evalGadgetLit w aux c.2.2

def litAuxLt {M : ℕ} (k : ℕ) (l : GadgetLit M) : Prop :=
  match l.1 with | .inl _ => True | .inr a => a < k

@[simp] lemma litAuxLt_inl {M : ℕ} (k : ℕ) (i : Fin M) (p : Bool) :
    litAuxLt (M := M) k (.inl i, p) ↔ True := Iff.rfl

@[simp] lemma litAuxLt_inr {M : ℕ} (k a : ℕ) (p : Bool) :
    litAuxLt (M := M) k (.inr a, p) ↔ a < k := Iff.rfl

def clauseAuxLt {M : ℕ} (k : ℕ) (c : GadgetClause M) : Prop :=
  litAuxLt k c.1 ∧ litAuxLt k c.2.1 ∧ litAuxLt k c.2.2

@[simp] lemma clauseAuxLt_iff {M : ℕ} {k : ℕ} {c : GadgetClause M} :
    clauseAuxLt k c ↔ litAuxLt k c.1 ∧ litAuxLt k c.2.1 ∧ litAuxLt k c.2.2 := Iff.rfl

lemma litAuxLt_mono {M : ℕ} {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) {l : GadgetLit M}
    (hl : litAuxLt k₁ l) : litAuxLt k₂ l := by
  rcases l with ⟨i | a, p⟩ <;> [trivial; exact lt_of_lt_of_le (show a < k₁ from hl) h]

lemma clauseAuxLt_mono {M : ℕ} {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) {c : GadgetClause M}
    (hc : clauseAuxLt k₁ c) : clauseAuxLt k₂ c :=
  ⟨litAuxLt_mono h hc.1, litAuxLt_mono h hc.2.1, litAuxLt_mono h hc.2.2⟩

lemma evalGadgetLit_congr {M : ℕ} {w : Fin M → Bool} {a₁ a₂ : ℕ → Bool} {k : ℕ}
    (h : ∀ j < k, a₁ j = a₂ j) {l : GadgetLit M} (hl : litAuxLt k l) :
    evalGadgetLit w a₁ l = evalGadgetLit w a₂ l := by
  rcases l with ⟨i | a, p⟩ <;> [rfl; simp [evalGadgetLit, h a hl]]

lemma evalGadgetClause_congr {M : ℕ} {w : Fin M → Bool} {a₁ a₂ : ℕ → Bool} {k : ℕ}
    (h : ∀ j < k, a₁ j = a₂ j) {c : GadgetClause M} (hc : clauseAuxLt k c) :
    evalGadgetClause w a₁ c = evalGadgetClause w a₂ c := by
  simp only [evalGadgetClause, evalGadgetLit_congr h hc.1, evalGadgetLit_congr h hc.2.1,
    evalGadgetLit_congr h hc.2.2]

lemma evalRawClause_congr {M : ℕ} {w : Fin M → Bool} {a₁ a₂ : ℕ → Bool} {k : ℕ}
    (h : ∀ j < k, a₁ j = a₂ j) {ls : List (GadgetLit M)} (hls : ∀ l ∈ ls, litAuxLt k l) :
    evalRawClause w a₁ ls = evalRawClause w a₂ ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [evalRawClause, qk, evalGadgetLit_congr h (hls l (xk ..))]
    exact congrArg _ (ih fun l' hl' ↦ hls l' (x2 _ hl'))

def splitRawClause {M : ℕ} (ls : List (GadgetLit M)) (nxt : ℕ) : List (GadgetClause M) × ℕ :=
  match ls with
  | [] => ([((.inr nxt, true), (.inr nxt, true), (.inr nxt, true)),
            ((.inr nxt, false), (.inr nxt, false), (.inr nxt, false))], nxt + 1)
  | [l] => ([(l, l, l)], nxt)
  | [l₁, l₂] => ([(l₁, l₂, l₂)], nxt)
  | [l₁, l₂, l₃] => ([(l₁, l₂, l₃)], nxt)
  | l₁ :: l₂ :: l₃ :: l₄ :: rest =>
    let res := splitRawClause ((.inr nxt, false) :: l₃ :: l₄ :: rest) (nxt + 1)
    ((l₁, l₂, (.inr nxt, true)) :: res.1, res.2)
termination_by ls.length

lemma splitSingle_spec {M : ℕ} {ls : List (GadgetLit M)} {c₀ : GadgetClause M} {nxt : ℕ}
    (hc₀ : clauseAuxLt nxt c₀) (hev : ∀ (w : Fin M → Bool) (aux : ℕ → Bool),
      evalGadgetClause w aux c₀ = evalRawClause w aux ls) :
    nxt ≤ nxt ∧ (∀ c ∈ [c₀], clauseAuxLt nxt c) ∧
    ∀ (w : Fin M → Bool) (aux : ℕ → Bool),
      (∃ aux', (∀ j < nxt, aux' j = aux j) ∧ ∀ c ∈ [c₀], evalGadgetClause w aux' c = true) ↔
        evalRawClause w aux ls = true :=
  ⟨le_rfl, fun _ hc ↦ by rcases xu.mp hc with rfl; exact hc₀,
    fun w aux ↦ ⟨fun ⟨aux', hpre, hall⟩ ↦ by
        have h := hall c₀ (xk ..); rwa [evalGadgetClause_congr hpre hc₀, hev] at h,
      fun h ↦ ⟨aux, fun _ _ ↦ rfl, fun _ hc ↦ by
        rcases xu.mp hc with rfl; rwa [hev]⟩⟩⟩

lemma splitRawClause_spec {M : ℕ} :
    ∀ (ls : List (GadgetLit M)) (nxt : ℕ), (∀ l ∈ ls, litAuxLt nxt l) →
      nxt ≤ (splitRawClause ls nxt).2 ∧
      (∀ c ∈ (splitRawClause ls nxt).1, clauseAuxLt (splitRawClause ls nxt).2 c) ∧
      ∀ (w : Fin M → Bool) (aux : ℕ → Bool),
        (∃ aux', (∀ j < nxt, aux' j = aux j) ∧
          ∀ c ∈ (splitRawClause ls nxt).1, evalGadgetClause w aux' c = true) ↔
        evalRawClause w aux ls = true
  | [], nxt, _ => by
    rw [splitRawClause]; dsimp only; have hs := qt nxt
    refine ⟨by omega, fun c hc ↦ (xe.mp hc).elim (· ▸ ⟨hs, hs, hs⟩)
      (fun h ↦ (xu.mp h) ▸ ⟨hs, hs, hs⟩),
      fun w aux ↦ ⟨fun ⟨aux', _, h⟩ ↦ ?_, fun h ↦ by simp [evalRawClause] at h⟩⟩
    have h1 := h _ (xk ..)
    have h2 := h _ (x2 _ (xk ..))
    simp only [evalGadgetClause, evalGadgetLit, Bool.or_self, beq_iff_eq] at h1 h2
    exact Bool.noConfusion (h1.symm.trans h2)
  | [l], nxt, hl => by
    rw [splitRawClause]; have h := hl l (by simp)
    exact splitSingle_spec ⟨h, h, h⟩ fun _ _ ↦ by simp [evalGadgetClause, evalRawClause]
  | [l₁, l₂], nxt, hl => by
    rw [splitRawClause]
    exact splitSingle_spec ⟨hl l₁ (by simp), hl l₂ (by simp), hl l₂ (by simp)⟩ fun _ _ ↦ by
      simp [evalGadgetClause, evalRawClause]
  | [l₁, l₂, l₃], nxt, hl => by
    rw [splitRawClause]
    exact splitSingle_spec ⟨hl l₁ (by simp), hl l₂ (by simp), hl l₃ (by simp)⟩ fun _ _ ↦ by
      simp [evalGadgetClause, evalRawClause, Bool.or_assoc]
  | l₁ :: l₂ :: l₃ :: l₄ :: rest, nxt, hl => by
    have hlt : ∀ l ∈ (.inr nxt, false) :: l₃ :: l₄ :: rest, litAuxLt (nxt + 1) l := fun l h ↦
      (xe.mp h).elim (· ▸ qt nxt) fun hm ↦
        litAuxLt_mono (k9 nxt) (hl l (by simp [hm]))
    have ⟨hle, hbound, hiff⟩ :=
      splitRawClause_spec ((.inr nxt, false) :: l₃ :: l₄ :: rest) (nxt + 1) hlt
    have h1 := hl l₁ (by simp); have h2 := hl l₂ (by simp)
    have hfirst : clauseAuxLt (nxt + 1) (l₁, l₂, (.inr nxt, true)) :=
      ⟨litAuxLt_mono (k9 nxt) h1, litAuxLt_mono (k9 nxt) h2, qt nxt⟩
    have htl_lt : ∀ l ∈ l₃ :: l₄ :: rest, litAuxLt nxt l := fun l hm ↦ hl l (by simp [hm])
    rw [splitRawClause]; dsimp only
    refine ⟨by omega, fun c hc ↦ (xe.mp hc).elim (· ▸ clauseAuxLt_mono hle hfirst)
      (hbound c), fun w aux ↦ ⟨fun ⟨aux', hpre, hall⟩ ↦ ?_, fun hev ↦ ?_⟩⟩
    · have hhd := hall _ (xk ..)
      have htl := (hiff w aux').mp ⟨aux', fun _ _ ↦ rfl,
        fun c hc ↦ hall c (x2 _ hc)⟩
      rw [evalRawClause, qk] at htl
      rw [evalRawClause, qk, qk,
        evalGadgetLit_congr (fun j hj ↦ (hpre j hj).symm) h1,
        evalGadgetLit_congr (fun j hj ↦ (hpre j hj).symm) h2, ← evalRawClause,
        ← evalRawClause_congr (w := w) hpre htl_lt]
      change (evalGadgetLit w aux' l₁ || evalGadgetLit w aux' l₂ || (aux' nxt == true)) = true
        at hhd
      change ((aux' nxt == false) || evalRawClause w aux' (l₃ :: l₄ :: rest)) = true at htl
      cases hax : aux' nxt
      · rw [hax] at hhd
        cases h1' : evalGadgetLit w aux' l₁
        · cases h2' : evalGadgetLit w aux' l₂
          · rw [h1', h2'] at hhd; exact absurd hhd (by decide)
          · simp
        · simp
      · rw [hax] at htl
        have htl' : evalRawClause w aux' (l₃ :: l₄ :: rest) = true := htl
        rw [htl', Bool.or_true, Bool.or_true]
    · let y : Bool := !(evalGadgetLit w aux l₁ || evalGadgetLit w aux l₂)
      let aux1 : ℕ → Bool := z0 aux nxt y
      have h1pre : ∀ j < nxt, aux1 j = aux j := fun j hj ↦
        z1 (Nat.ne_of_lt hj) _ _
      have hsub_ev : evalRawClause w aux1 ((.inr nxt, false) :: l₃ :: l₄ :: rest) = true := by
        rw [evalRawClause, qk, ← evalRawClause,
          evalRawClause_congr (w := w) h1pre htl_lt]
        change ((aux1 nxt == false) || evalRawClause w aux (l₃ :: l₄ :: rest)) = true
        rw [show aux1 nxt = y from zl nxt y aux]
        rw [evalRawClause, qk, qk, ← evalRawClause] at hev; dsimp only [y]
        cases h1v : evalGadgetLit w aux l₁
        · cases h2v : evalGadgetLit w aux l₂
          · rw [h1v, h2v] at hev; exact hev
          · rfl
        · cases evalGadgetLit w aux l₂ <;> rfl
      obtain ⟨aux', hpre', hall'⟩ := (hiff w aux1).mpr hsub_ev
      refine ⟨aux', fun j hj ↦ (hpre' j (by omega)).trans (h1pre j hj), fun c hc ↦ ?_⟩
      rcases xe.mp hc with rfl | hc
      · rw [evalGadgetClause_congr hpre' hfirst, evalGadgetClause,
          evalGadgetLit_congr h1pre h1, evalGadgetLit_congr h1pre h2]
        change (_ || _ || (aux1 nxt == true)) = true
        rw [show aux1 nxt = y from zl nxt y aux]; dsimp only [y]
        cases evalGadgetLit w aux l₁ <;> cases evalGadgetLit w aux l₂ <;> rfl
      · exact hall' c hc
termination_by ls => ls.length

def splitRawCNF {M : ℕ} : List (List (GadgetLit M)) → ℕ → List (GadgetClause M) × ℕ
  | [], nxt => ([], nxt)
  | cl :: cls, nxt =>
    let r1 := splitRawClause cl nxt; let r2 := splitRawCNF cls r1.2; (r1.1 ++ r2.1, r2.2)

lemma splitRawCNF_spec {M : ℕ} (cls : List (List (GadgetLit M))) :
    ∀ nxt, (∀ cl ∈ cls, ∀ l ∈ cl, litAuxLt nxt l) →
      nxt ≤ (splitRawCNF cls nxt).2 ∧
      (∀ c ∈ (splitRawCNF cls nxt).1, clauseAuxLt (splitRawCNF cls nxt).2 c) ∧
      ∀ (w : Fin M → Bool) (aux : ℕ → Bool),
        (∃ aux', (∀ j < nxt, aux' j = aux j) ∧
          ∀ c ∈ (splitRawCNF cls nxt).1, evalGadgetClause w aux' c = true) ↔
        ∀ cl ∈ cls, evalRawClause w aux cl = true := by
  induction cls with
  | nil =>
    exact fun _ _ ↦ ⟨le_rfl, fun _ h ↦ (jp h).elim, fun _ aux ↦
      ⟨fun _ _ h ↦ (jp h).elim,
       fun _ ↦ ⟨aux, fun _ _ ↦ rfl, fun _ h ↦ (jp h).elim⟩⟩⟩
  | cons cl cls ih =>
    intro nxt hlt
    have ⟨hle1, hb1, hiff1⟩ := splitRawClause_spec cl nxt (hlt cl (xk ..))
    have ⟨hle2, hb2, hiff2⟩ := ih (splitRawClause cl nxt).2 fun c hc l hl ↦
      litAuxLt_mono hle1 (hlt c (x2 _ hc) l hl)
    refine ⟨le_trans hle1 hle2, fun c hc ↦ (xg.mp hc).elim
      (fun h ↦ clauseAuxLt_mono hle2 (hb1 c h)) (hb2 c), fun w aux ↦ ⟨?_, ?_⟩⟩
    · rintro ⟨aux', hpre, hall⟩ c hc
      rcases xe.mp hc with rfl | hc
      · exact (hiff1 w aux).mp ⟨aux', hpre, fun g hg ↦ hall g (ka _ hg)⟩
      · have hsub := (hiff2 w aux').mp
          ⟨aux', fun _ _ ↦ rfl, fun g hg ↦ hall g (k5 _ hg)⟩ c hc
        rwa [evalRawClause_congr hpre (hlt c (x2 _ hc))] at hsub
    · intro hall
      obtain ⟨aux1, hpre1, hall1⟩ := (hiff1 w aux).mpr (hall cl (xk ..))
      obtain ⟨aux2, hpre2, hall2⟩ := (hiff2 w aux1).mpr fun c hc ↦ by
        rw [evalRawClause_congr hpre1 (hlt c (x2 _ hc))]
        exact hall c (x2 _ hc)
      refine ⟨aux2, fun j hj ↦ (hpre2 j (lt_of_lt_of_le hj hle1)).trans (hpre1 j hj), fun c hc ↦ ?_⟩
      rcases xg.mp hc with hc | hc
      · rw [evalGadgetClause_congr hpre2 (hb1 c hc)]; exact hall1 c hc
      · exact hall2 c hc

def allAssignments : (M : ℕ) → List (Fin M → Bool)
  | 0 => [Fin.elim0]
  | M + 1 => (allAssignments M).flatMap fun f ↦ [Fin.cons false f, Fin.cons true f]

lemma mem_allAssignments : ∀ {M : ℕ} (w : Fin M → Bool), w ∈ allAssignments M
  | 0, w => by simp [allAssignments, show w = Fin.elim0 from funext fun i ↦ Fin.elim0 i]
  | M + 1, w => by
    rw [allAssignments, xl]
    refine ⟨w ∘ Fin.succ, mem_allAssignments (w ∘ Fin.succ), ?_⟩
    have hw : Fin.cons (w 0) (w ∘ Fin.succ) = w := funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
    cases h0 : w 0 <;> rw [h0] at hw
    · exact xe.mpr (Or.inl hw.symm)
    · exact x2 _ (xu.mpr hw.symm)

def compileBoolRel {M : ℕ} (R : (Fin M → Bool) → Bool) : List (GadgetClause M) × ℕ :=
  splitRawCNF ((allAssignments M).filterMap fun a ↦
    if R a then none else some ((z2 M).map fun i ↦ (Sum.inl i, !(a i)))) 0

theorem compileBoolRel_spec {M : ℕ} (R : (Fin M → Bool) → Bool) :
    (∀ c ∈ (compileBoolRel R).1, clauseAuxLt (compileBoolRel R).2 c) ∧
    ∀ w : Fin M → Bool, R w = true ↔
      ∃ aux : ℕ → Bool, ∀ c ∈ (compileBoolRel R).1, evalGadgetClause w aux c = true := by
  let raw : List (List (GadgetLit M)) := (allAssignments M).filterMap fun a ↦
    if R a then none else some ((z2 M).map fun i ↦ (Sum.inl i, !(a i)))
  have hdef : compileBoolRel R = splitRawCNF raw 0 := rfl
  have hlt : ∀ cl ∈ raw, ∀ l ∈ cl, litAuxLt 0 l := fun cl hcl l hl ↦ by
    rcases ji.mp hcl with ⟨a, _, ha⟩; split_ifs at ha
    have hcl' := q4 ha; subst hcl'
    rcases xh.mp hl with ⟨_, _, rfl⟩; trivial
  have ⟨_, hb, hiff⟩ := splitRawCNF_spec raw 0 hlt
  rw [hdef]; refine ⟨hb, fun w ↦ ?_⟩
  have h0 := hiff w (fun _ ↦ false)
  rw [show (∃ aux, ∀ c ∈ (splitRawCNF raw 0).1, evalGadgetClause w aux c = true) ↔
      ∀ cl ∈ raw, evalRawClause w (fun _ ↦ false) cl = true from
    ⟨fun ⟨aux, h⟩ ↦ h0.mp ⟨aux, fun _ hj ↦ (Nat.not_lt_zero _ hj).elim, h⟩,
      fun h ↦ let ⟨aux, _, hc⟩ := h0.mpr h; ⟨aux, hc⟩⟩]
  constructor
  · intro hRw cl hcl
    rcases ji.mp hcl with ⟨a, _, ha⟩; split_ifs at ha with hRa
    have hcl' := q4 ha; subst hcl'
    have hne : w ≠ a := fun h ↦ by subst h; exact hRa hRw
    obtain ⟨i, hi⟩ : ∃ i, w i ≠ a i := by
      by_contra hall; exact hne (funext fun j ↦ Classical.not_not.mp fun hnj ↦ hall ⟨j, hnj⟩)
    refine List.any_eq_true.mpr
      ⟨(Sum.inl i, !(a i)), xh.mpr ⟨i, zs i, rfl⟩, ?_⟩
    change (w i == !(a i)) = true
    cases hwi : w i <;> cases hai : a i <;>
      (rw [hwi, hai] at hi; first | exact (hi rfl).elim | rfl)
  · intro hall; by_contra hRw
    have hmem : ((z2 M).map fun i ↦ (Sum.inl i, !(w i))) ∈ raw :=
      ji.mpr ⟨w, mem_allAssignments w, by simp [Bool.eq_false_iff.mpr hRw]⟩
    rcases List.any_eq_true.mp (hall _ hmem) with ⟨l, hl, hlt'⟩
    rcases xh.mp hl with ⟨i, _, rfl⟩
    change (w i == !(w i)) = true at hlt'; cases hwi : w i <;> simp [hwi] at hlt'

def instantiateGadgetLit {M N : ℕ} (wires : Fin M → ℕ) (hw : ∀ i, wires i < N)
    (auxBase k : ℕ) (hk : auxBase + k ≤ N) (l : GadgetLit M) (hl : litAuxLt k l) :
    ThreeSATLiteral N :=
  match l with
  | (.inl i, p) => (⟨wires i, hw i⟩, p)
  | (.inr a, p) => (⟨auxBase + a, by have : a < k := hl; omega⟩, p)

def instantiateGadget {M N : ℕ} (cs : List (GadgetClause M)) (k : ℕ)
    (hcs : ∀ c ∈ cs, clauseAuxLt k c) (wires : Fin M → ℕ) (hw : ∀ i, wires i < N)
    (auxBase : ℕ) (hk : auxBase + k ≤ N) : List (ThreeSATClause N) :=
  cs.pmap (fun c hc ↦ (instantiateGadgetLit wires hw auxBase k hk c.1 hc.1,
    instantiateGadgetLit wires hw auxBase k hk c.2.1 hc.2.1,
    instantiateGadgetLit wires hw auxBase k hk c.2.2 hc.2.2)) hcs

def encodeGadgetLit {M : ℕ} (wires : Fin M → ℕ) (auxBase : ℕ) (l : GadgetLit M) : List Bool :=
  encodeUnaryNat (match l.1 with | .inl i => wires i | .inr a => auxBase + a) ++
    encodeUnaryNat (cond l.2 1 0)

def encodeGadget {M : ℕ} (cs : List (GadgetClause M)) (wires : Fin M → ℕ) (auxBase : ℕ) :
    List Bool :=
  cs.flatMap fun c ↦ encodeGadgetLit wires auxBase c.1 ++
    encodeGadgetLit wires auxBase c.2.1 ++ encodeGadgetLit wires auxBase c.2.2

lemma encode_instantiateGadget {M N : ℕ} (cs : List (GadgetClause M)) (k : ℕ)
    (hcs : ∀ c ∈ cs, clauseAuxLt k c) (wires : Fin M → ℕ) (hw : ∀ i, wires i < N)
    (auxBase : ℕ) (hk : auxBase + k ≤ N) :
    ((instantiateGadget cs k hcs wires hw auxBase hk).flatMap fun c ↦
      encodeUnaryNat c.1.1.1 ++ encodeUnaryNat (cond c.1.2 1 0) ++
      encodeUnaryNat c.2.1.1.1 ++ encodeUnaryNat (cond c.2.1.2 1 0) ++
      encodeUnaryNat c.2.2.1.1 ++ encodeUnaryNat (cond c.2.2.2 1 0)) =
      encodeGadget cs wires auxBase := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hc := hcs c (xk ..)
    have hcs' : ∀ c' ∈ cs, clauseAuxLt k c' := fun c' m ↦ hcs c' (x2 _ m)
    have hlit : ∀ (l : GadgetLit M) (hl : litAuxLt k l),
        encodeUnaryNat (instantiateGadgetLit wires hw auxBase k hk l hl).1.1 ++
          encodeUnaryNat (cond (instantiateGadgetLit wires hw auxBase k hk l hl).2 1 0) =
          encodeGadgetLit wires auxBase l := by rintro ⟨_ | _, _⟩ _ <;> rfl
    change _ ++ ((instantiateGadget cs k hcs' wires hw auxBase hk).flatMap _) =
      (encodeGadgetLit wires auxBase c.1 ++ encodeGadgetLit wires auxBase c.2.1 ++
        encodeGadgetLit wires auxBase c.2.2) ++ encodeGadget cs wires auxBase
    rw [ih hcs']
    simp only [ze, ← hlit c.1 hc.1, ← hlit c.2.1 hc.2.1, ← hlit c.2.2 hc.2.2]

lemma satisfies_instantiateGadget_iff {M N : ℕ} (R : (Fin M → Bool) → Bool)
    (wires : Fin M → ℕ) (hw : ∀ i, wires i < N) (auxBase : ℕ)
    (hk : auxBase + (compileBoolRel R).2 ≤ N) (τ : Fin N → Bool) :
    (∀ c ∈ instantiateGadget (compileBoolRel R).1 (compileBoolRel R).2
        (compileBoolRel_spec R).1 wires hw auxBase hk, c.Satisfies τ) →
      R (fun i ↦ τ ⟨wires i, hw i⟩) = true := fun hsat ↦ by
  refine ((compileBoolRel_spec R).2 _).mpr ⟨fun a ↦
    if ha : auxBase + a < N then τ ⟨auxBase + a, ha⟩ else false, fun c hc ↦ ?_⟩
  have hlit : ∀ (l : GadgetLit M) (hl : litAuxLt (compileBoolRel R).2 l),
      τ (instantiateGadgetLit wires hw auxBase (compileBoolRel R).2 hk l hl).1 =
        (instantiateGadgetLit wires hw auxBase (compileBoolRel R).2 hk l hl).2 →
      evalGadgetLit (fun i ↦ τ ⟨wires i, hw i⟩)
        (fun a ↦ if ha : auxBase + a < N then τ ⟨auxBase + a, ha⟩ else false) l = true := by
    rintro ⟨i | a, p⟩ hl heq
    · simpa [instantiateGadgetLit, evalGadgetLit] using heq
    · have haN : auxBase + a < N := by have : a < (compileBoolRel R).2 := hl; omega
      simpa [instantiateGadgetLit, evalGadgetLit, haN] using heq
  dsimp only [evalGadgetClause]
  rcases ThreeSATClause.satisfies_iff.mp (hsat _ (qj.mpr ⟨c, hc, rfl⟩)) with
    h1 | h2 | h3 <;> [simp [hlit c.1 _ h1]; simp [hlit c.2.1 _ h2]; simp [hlit c.2.2 _ h3]]

abbrev GSpec (N₀ : ℕ) : Type := Σ M : ℕ, ((Fin M → Bool) → Bool) × (Fin M → Fin N₀)

lemma slot_aux_bound {N₀ B s len k : ℕ} (hk : k ≤ B) (hs : s < len) :
    N₀ + s * B + k ≤ N₀ + len * B := by
  have := le_trans (qy hk (s * B))
    ((qg s B).symm ▸ x1 B hs)
  omega

lemma mem_and_lt_of_mem_zipIdx {α : Type*} {gs : List α} {p : α × ℕ}
    (hm : p ∈ gs.zipIdx) : p.1 ∈ gs ∧ p.2 < gs.length := by
  have hget : gs[p.2]? = some p.1 := by simpa using qx.mp hm
  have hlt : p.2 < gs.length := by
    by_contra hge; rw [q3 (by omega)] at hget; cases hget
  exact ⟨List.mem_of_getElem? hget, hlt⟩

def instSlot {N₀ : ℕ} (B len : ℕ) (g : GSpec N₀) (s : ℕ)
    (hb : (compileBoolRel g.2.1).2 ≤ B) (hs : s < len) : List (ThreeSATClause (N₀ + len * B)) :=
  instantiateGadget (compileBoolRel g.2.1).1 (compileBoolRel g.2.1).2
    (compileBoolRel_spec g.2.1).1 (fun i ↦ (g.2.2 i).1)
    (fun i ↦ lt_of_lt_of_le (g.2.2 i).2 (zp _ _)) (N₀ + s * B) (slot_aux_bound hb hs)

def instGadgetList {N₀ : ℕ} (B : ℕ) (gs : List (GSpec N₀))
    (hB : ∀ g ∈ gs, (compileBoolRel g.2.1).2 ≤ B) : ThreeSATInstance :=
  ⟨N₀ + gs.length * B, (gs.zipIdx.pmap (fun p (h : p.1 ∈ gs ∧ p.2 < gs.length) ↦
      instSlot B gs.length p.1 p.2 (hB p.1 h.1) h.2)
    (fun _ hm ↦ mem_and_lt_of_mem_zipIdx hm)).flatten⟩

theorem encode_instGadgetList {N₀ : ℕ} (B : ℕ) (gs : List (GSpec N₀))
    (hB : ∀ g ∈ gs, (compileBoolRel g.2.1).2 ≤ B) :
    encodeThreeSAT (instGadgetList B gs hB) = encodeUnaryNat (N₀ + gs.length * B) ++
      (gs.zipIdx.flatMap fun p ↦
        encodeGadget (compileBoolRel p.1.2.1).1 (fun i ↦ (p.1.2.2 i).1) (N₀ + p.2 * B)) := by
  rw [encodeThreeSAT_def]; dsimp only [instGadgetList]; congr 1
  have haux : ∀ (L : List (GSpec N₀ × ℕ)) (hL : ∀ p ∈ L, p.1 ∈ gs ∧ p.2 < gs.length),
      ((L.pmap (fun p (h : p.1 ∈ gs ∧ p.2 < gs.length) ↦
        instSlot B gs.length p.1 p.2 (hB p.1 h.1) h.2) hL).flatten.flatMap fun c ↦
        encodeUnaryNat c.1.1.1 ++ encodeUnaryNat (cond c.1.2 1 0) ++
        encodeUnaryNat c.2.1.1.1 ++ encodeUnaryNat (cond c.2.1.2 1 0) ++
        encodeUnaryNat c.2.2.1.1 ++ encodeUnaryNat (cond c.2.2.2 1 0)) =
      L.flatMap fun p ↦
        encodeGadget (compileBoolRel p.1.2.1).1 (fun i ↦ (p.1.2.2 i).1) (N₀ + p.2 * B) := by
    intro L; induction L with
    | nil => intro _; rfl
    | cons p ps ih =>
      intro hL; simp only [List.pmap, List.flatten_cons, jg, zt]
      rw [instSlot, encode_instantiateGadget, ih (fun q hq ↦ hL q (x2 _ hq))]
  exact haux gs.zipIdx (fun _ hm ↦ mem_and_lt_of_mem_zipIdx hm)

theorem instGadgetList_isSatisfiable_iff {N₀ : ℕ} (B : ℕ)
    (gs : List (GSpec N₀)) (hB : ∀ g ∈ gs, (compileBoolRel g.2.1).2 ≤ B) :
    (instGadgetList B gs hB).IsSatisfiable ↔
      ∃ base : Fin N₀ → Bool, ∀ g ∈ gs, g.2.1 (base ∘ g.2.2) = true := by
  rw [ThreeSATInstance.isSatisfiable_iff]; dsimp only [instGadgetList]; constructor
  · rintro ⟨τ, hτ⟩
    refine ⟨fun u ↦ τ ⟨u.1, lt_of_lt_of_le u.2 (zp _ _)⟩, fun g hg ↦ ?_⟩
    obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hg
    have hzip : (gs[s], s) ∈ gs.zipIdx :=
      qx.mpr (by simp [zj hs])
    exact satisfies_instantiateGadget_iff (gs[s]).2.1 (fun i ↦ ((gs[s]).2.2 i).1)
      (fun i ↦ lt_of_lt_of_le ((gs[s]).2.2 i).2 (zp _ _)) (N₀ + s * B)
      (slot_aux_bound (hB gs[s] (jq hs)) hs) τ
      fun c hc ↦ hτ c (kl.mpr ⟨_, qj.mpr ⟨(gs[s], s), hzip, rfl⟩, hc⟩)
  · rintro ⟨base, hbase⟩; classical
    let chs (s : ℕ) (hs : s < gs.length) :=
      ((compileBoolRel_spec (gs[s]).2.1).2 (base ∘ (gs[s]).2.2)).mp
        (hbase gs[s] (jq hs))
    let slotAux (s : ℕ) : ℕ → Bool := if hs : s < gs.length then Classical.choose (chs s hs)
      else fun _ ↦ false
    let τ : Fin (N₀ + gs.length * B) → Bool := fun v ↦
      if hv : v.1 < N₀ then base ⟨v.1, hv⟩ else slotAux ((v.1 - N₀) / B) ((v.1 - N₀) % B)
    refine ⟨τ, fun c hc ↦ ?_⟩
    rcases kl.mp hc with ⟨sub, hsub, hc⟩
    rcases qj.mp hsub with ⟨⟨g, s⟩, hzip, rfl⟩
    have hs : s < gs.length := (mem_and_lt_of_mem_zipIdx hzip).2
    have hget : gs[s]? = some g := by simpa using qx.mp hzip
    have hgs := q4 ((zj hs).symm.trans hget); subst hgs
    rcases qj.mp hc with ⟨gc, hgc, rfl⟩
    have hspec := Classical.choose_spec (chs s hs) gc hgc
    have hbnd := (compileBoolRel_spec (gs[s]).2.1).1 gc hgc
    have hB_s := hB gs[s] (jq hs)
    rw [show Classical.choose (chs s hs) = slotAux s by simp [slotAux, hs]] at hspec
    let litInst := instantiateGadgetLit (fun i ↦ ((gs[s]).2.2 i).1)
      (fun i ↦ lt_of_lt_of_le ((gs[s]).2.2 i).2 (zp _ _))
      (N₀ + s * B) (compileBoolRel (gs[s]).2.1).2 (slot_aux_bound hB_s hs)
    have hlit : ∀ (l : GadgetLit (gs[s]).1) (hl : litAuxLt (compileBoolRel (gs[s]).2.1).2 l),
        evalGadgetLit (base ∘ (gs[s]).2.2) (slotAux s) l = true →
        τ (litInst l hl).1 = (litInst l hl).2 := by
      rintro ⟨i | a, p⟩ hl hev
      · dsimp only [litInst, instantiateGadgetLit, τ]
        simp only [((gs[s]).2.2 i).2, ↓reduceDIte, Fin.eta]; simpa [evalGadgetLit] using hev
      · have haB : a < B := lt_of_lt_of_le hl hB_s
        have hB_pos : 0 < B := lt_of_le_of_lt (z5 a) haB
        dsimp only [litInst, instantiateGadgetLit, τ]
        simp only [show ¬ (N₀ + s * B + a < N₀) by omega, ↓reduceDIte,
          show N₀ + s * B + a - N₀ = s * B + a by omega,
          show (s * B + a) / B = s by
            rw [xo, qn hB_pos, qa haB, qc],
          show (s * B + a) % B = a by rw [xo, qm, xq haB]]
        simpa [evalGadgetLit] using hev
    rw [ThreeSATClause.satisfies_iff]
    dsimp only [evalGadgetClause] at hspec; simp only [ju] at hspec
    exact hspec.elim (fun h12 ↦ h12.elim (Or.inl ∘ hlit gc.1 hbnd.1)
      (Or.inr ∘ Or.inl ∘ hlit gc.2.1 hbnd.2.1)) (Or.inr ∘ Or.inr ∘ hlit gc.2.2 hbnd.2.2)

lemma computableInPolyTime_encodeGadgetLit {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {M : ℕ} (wires : Fin M → α → ℕ) (auxBase : α → ℕ)
    (hw : ∀ i, ComputableInPolyTime ea unaryUnit (wires i))
    (ha : ComputableInPolyTime ea unaryUnit auxBase) (l : GadgetLit M) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeGadgetLit (fun i ↦ wires i x) (auxBase x) l) := by
  have hv : ComputableInPolyTime ea unaryUnit
      (fun x ↦ match l.1 with | .inl i => wires i x | .inr a => auxBase x + a) := by
    rcases l with ⟨i | a, _⟩ <;> [exact hw i; exact padd_PL46 ha (pconst_PL46 a)]
  exact papp_PL46 (hv.comp computableInPolyTime_encodeUnaryNat)
    (pconst_PL46 (encodeUnaryNat (cond l.2 1 0)))

theorem computableInPolyTime_encodeGadget {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {M : ℕ} (cs : List (GadgetClause M)) (wires : Fin M → α → ℕ) (auxBase : α → ℕ)
    (hw : ∀ i, ComputableInPolyTime ea unaryUnit (wires i))
    (ha : ComputableInPolyTime ea unaryUnit auxBase) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeGadget cs (fun i ↦ wires i x) (auxBase x)) := by
  let pl := computableInPolyTime_encodeGadgetLit wires auxBase hw ha
  induction cs with
  | nil => exact pconst_PL46 []
  | cons c cs ih =>
    exact (papp_PL46 (papp_PL46 (papp_PL46 (pl c.1) (pl c.2.1)) (pl c.2.2)) ih).of_eq fun _ ↦ by
      simp [encodeGadget, ze]

end Computability

end

end PLM46

section PLM48

section

namespace Computability

open Turing StateTransition

inductive MicroOp (K PC σ Sym : Type) where

  | push (k : K) (f : σ → Sym) (next : PC)

  | peek (k : K) (f : σ → Option Sym → σ) (next : PC)

  | pop (k : K) (f : σ → Option Sym → σ) (next : PC)

  | load (a : σ → σ) (next : PC)

  | branch (c : σ → Bool) (nextT nextF : PC)

  | goto (l : σ → PC)

  | halt

abbrev MicroCfg (K PC σ Sym : Type) : Type := Option PC × σ × (K → List Sym)

def microStepCtrl {K PC σ Sym : Type} (prog : PC → MicroOp K PC σ Sym) :
    Option PC → σ → Option Sym → Option PC × σ
  | none, v, _ => (none, v)
  | some pc, v, hSym =>
    match prog pc with
    | .push _ _ next => (some next, v)
    | .peek _ f next => (some next, f v hSym)
    | .pop _ f next => (some next, f v hSym)
    | .load a next => (some next, a v)
    | .branch c nextT nextF => (some (if c v then nextT else nextF), v)
    | .goto l => (some (l v), v)
    | .halt => (none, v)

lemma microStepCtrl_def {K PC σ Sym : Type} (prog : PC → MicroOp K PC σ Sym)
    (opc : Option PC) (v : σ) (hSym : Option Sym) :
    microStepCtrl prog opc v hSym =
      match opc with
      | none => (none, v)
      | some pc =>
        match prog pc with
        | .push _ _ next => (some next, v)
        | .peek _ f next => (some next, f v hSym)
        | .pop _ f next => (some next, f v hSym)
        | .load a next => (some next, a v)
        | .branch c nextT nextF => (some (if c v then nextT else nextF), v)
        | .goto l => (some (l v), v)
        | .halt => (none, v) := by cases opc <;> rfl

def microStepStk {K PC σ Sym : Type} [DecidableEq K] (prog : PC → MicroOp K PC σ Sym)
    (k : K) : Option PC → σ → List Sym → List Sym
  | none, _, L => L
  | some pc, v, L =>
    match prog pc with
    | .push k' f _ => if k' = k then f v :: L else L
    | .pop k' _ _ => if k' = k then L.tail else L
    | .peek _ _ _ | .load _ _ | .branch _ _ _ | .goto _ | .halt => L

lemma microStepStk_def {K PC σ Sym : Type} [DecidableEq K] (prog : PC → MicroOp K PC σ Sym)
    (k : K) (opc : Option PC) (v : σ) (L : List Sym) :
    microStepStk prog k opc v L =
      match opc with
      | none => L
      | some pc =>
        match prog pc with
        | .push k' f _ => if k' = k then f v :: L else L
        | .pop k' _ _ => if k' = k then L.tail else L
        | .peek _ _ _ | .load _ _ | .branch _ _ _ | .goto _ | .halt => L := by cases opc <;> rfl

def microReadHead {K PC σ Sym : Type} (prog : PC → MicroOp K PC σ Sym)
    (opc : Option PC) (S : K → List Sym) : Option Sym :=
  match opc with
  | none => none
  | some pc =>
    match prog pc with
    | .peek k _ _ | .pop k _ _ => (S k).head?
    | .push _ _ _ | .load _ _ | .branch _ _ _ | .goto _ | .halt => none

lemma microReadHead_def {K PC σ Sym : Type} (prog : PC → MicroOp K PC σ Sym)
    (opc : Option PC) (S : K → List Sym) :
    microReadHead prog opc S =
      match opc with
      | none => none
      | some pc =>
        match prog pc with
        | .peek k _ _ | .pop k _ _ => (S k).head?
        | .push _ _ _ | .load _ _ | .branch _ _ _ | .goto _ | .halt => none := rfl

def microStep {K PC σ Sym : Type} [DecidableEq K] (prog : PC → MicroOp K PC σ Sym)
    (cfg : MicroCfg K PC σ Sym) : MicroCfg K PC σ Sym :=
  let ctrl := microStepCtrl prog cfg.1 cfg.2.1 (microReadHead prog cfg.1 cfg.2.2)
  (ctrl.1, ctrl.2, fun k ↦ microStepStk prog k cfg.1 cfg.2.1 (cfg.2.2 k))

lemma microStep_def {K PC σ Sym : Type} [DecidableEq K] (prog : PC → MicroOp K PC σ Sym)
    (cfg : MicroCfg K PC σ Sym) :
    microStep prog cfg =
      let ctrl := microStepCtrl prog cfg.1 cfg.2.1 (microReadHead prog cfg.1 cfg.2.2)
      (ctrl.1, ctrl.2, fun k ↦ microStepStk prog k cfg.1 cfg.2.1 (cfg.2.2 k)) := rfl

@[simp] theorem microStep_none {K PC σ Sym : Type} [DecidableEq K]
    (prog : PC → MicroOp K PC σ Sym) (v : σ) (S : K → List Sym) :
    microStep prog (none, v, S) = (none, v, S) := rfl

@[simp] theorem iterate_microStep_none {K PC σ Sym : Type} [DecidableEq K]
    (prog : PC → MicroOp K PC σ Sym) (v : σ) (S : K → List Sym) (t : ℕ) :
    (microStep prog)^[t] (none, v, S) = (none, v, S) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [za, microStep_none, ih]

theorem length_microStepStk_le {K PC σ Sym : Type} [DecidableEq K]
    (prog : PC → MicroOp K PC σ Sym) (k : K) (opc : Option PC) (v : σ) (L : List Sym) :
    (microStepStk prog k opc v L).length ≤ L.length + 1 := by
  cases opc with
  | none => simp [microStepStk]
  | some pc =>
    dsimp only [microStepStk]
    cases hpc : prog pc with
    | push k' f _ => by_cases h : k' = k <;> simp [h]
    | pop k' _ _ =>
      by_cases h : k' = k
      · simp [h]; have := j6 (l := L); omega
      · simp [h]
    | peek _ _ _ | load _ _ | branch _ _ _ | goto _ | halt => simp

theorem length_iterate_microStep_le {K PC σ Sym : Type} [DecidableEq K]
    (prog : PC → MicroOp K PC σ Sym) (cfg : MicroCfg K PC σ Sym) (t : ℕ) (k : K) :
    (((microStep prog)^[t] cfg).2.2 k).length ≤ (cfg.2.2 k).length + t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [qd]
    exact (length_microStepStk_le prog k _ _ _).trans (by omega)

inductive StmtPos {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → Type

  | here (q : TM2.Stmt Γ Λ σ) : StmtPos q

  | push {k f q} : StmtPos q → StmtPos (.push k f q)

  | peek {k f q} : StmtPos q → StmtPos (.peek k f q)

  | pop {k f q} : StmtPos q → StmtPos (.pop k f q)

  | load {a q} : StmtPos q → StmtPos (.load a q)

  | branchL {c q₁ q₂} : StmtPos q₁ → StmtPos (.branch c q₁ q₂)

  | branchR {c q₁ q₂} : StmtPos q₂ → StmtPos (.branch c q₁ q₂)

noncomputable instance instFintypeStmtPos {K : Type} {Γ : K → Type} {Λ σ : Type}
    (q : TM2.Stmt Γ Λ σ) : Fintype (StmtPos q) := by
  induction q with
  | push k f q ih =>
    let e : StmtPos (.push k f q) ≃ Unit ⊕ StmtPos q :=
      { toFun := fun | .here _ => .inl () | .push p => .inr p
        invFun := fun | .inl () => .here _ | .inr p => .push p
        left_inv := fun | .here _ => rfl | .push _ => rfl
        right_inv := fun | .inl () => rfl | .inr _ => rfl }
    exact x4 _ e.symm
  | peek k f q ih =>
    let e : StmtPos (.peek k f q) ≃ Unit ⊕ StmtPos q :=
      { toFun := fun | .here _ => .inl () | .peek p => .inr p
        invFun := fun | .inl () => .here _ | .inr p => .peek p
        left_inv := fun | .here _ => rfl | .peek _ => rfl
        right_inv := fun | .inl () => rfl | .inr _ => rfl }
    exact x4 _ e.symm
  | pop k f q ih =>
    let e : StmtPos (.pop k f q) ≃ Unit ⊕ StmtPos q :=
      { toFun := fun | .here _ => .inl () | .pop p => .inr p
        invFun := fun | .inl () => .here _ | .inr p => .pop p
        left_inv := fun | .here _ => rfl | .pop _ => rfl
        right_inv := fun | .inl () => rfl | .inr _ => rfl }
    exact x4 _ e.symm
  | load a q ih =>
    let e : StmtPos (.load a q) ≃ Unit ⊕ StmtPos q :=
      { toFun := fun | .here _ => .inl () | .load p => .inr p
        invFun := fun | .inl () => .here _ | .inr p => .load p
        left_inv := fun | .here _ => rfl | .load _ => rfl
        right_inv := fun | .inl () => rfl | .inr _ => rfl }
    exact x4 _ e.symm
  | branch c q₁ q₂ ih₁ ih₂ =>
    let e : StmtPos (.branch c q₁ q₂) ≃ Unit ⊕ (StmtPos q₁ ⊕ StmtPos q₂) :=
      { toFun := fun
          | .here _ => .inl ()
          | .branchL p => .inr (.inl p)
          | .branchR p => .inr (.inr p)
        invFun := fun
          | .inl () => .here _
          | .inr (.inl p) => .branchL p
          | .inr (.inr p) => .branchR p
        left_inv := fun | .here _ => rfl | .branchL _ => rfl | .branchR _ => rfl
        right_inv := fun | .inl () => rfl | .inr (.inl _) => rfl | .inr (.inr _) => rfl }
    exact x4 _ e.symm
  | goto l =>
    let e : StmtPos (.goto (Γ := Γ) l) ≃ Unit :=
      { toFun := fun _ ↦ ()
        invFun := fun _ ↦ .here _
        left_inv := fun | .here _ => rfl
        right_inv := fun () ↦ rfl }
    exact x4 _ e.symm
  | halt =>
    let e : StmtPos (TM2.Stmt.halt (Γ := Γ) (Λ := Λ) (σ := σ)) ≃ Unit :=
      { toFun := fun _ ↦ ()
        invFun := fun _ ↦ .here _
        left_inv := fun | .here _ => rfl
        right_inv := fun () ↦ rfl }
    exact x4 _ e.symm

def stmtDepth {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q | .peek _ _ q | .pop _ _ q | .load _ q => stmtDepth q + 1
  | .branch _ q₁ q₂ => max (stmtDepth q₁) (stmtDepth q₂) + 1
  | .goto _ | .halt => 1

lemma one_le_stmtDepth {K : Type} {Γ : K → Type} {Λ σ : Type} (q : TM2.Stmt Γ Λ σ) :
    1 ≤ stmtDepth q := by cases q <;> simp [stmtDepth]

def compilePos {K Λ σ Sym PC : Type} (entry : Λ → PC) :
    (q : TM2.Stmt (fun _ : K ↦ Sym) Λ σ) → (StmtPos q → PC) → StmtPos q → MicroOp K PC σ Sym
  | .push k f q, emb, .here _ => .push k f (emb (.push (.here q)))
  | .push _ _ q, emb, .push p => compilePos entry q (emb ∘ .push) p
  | .peek k f q, emb, .here _ => .peek k f (emb (.peek (.here q)))
  | .peek _ _ q, emb, .peek p => compilePos entry q (emb ∘ .peek) p
  | .pop k f q, emb, .here _ => .pop k f (emb (.pop (.here q)))
  | .pop _ _ q, emb, .pop p => compilePos entry q (emb ∘ .pop) p
  | .load a q, emb, .here _ => .load a (emb (.load (.here q)))
  | .load _ q, emb, .load p => compilePos entry q (emb ∘ .load) p
  | .branch c q₁ q₂, emb, .here _ =>
      .branch c (emb (.branchL (.here q₁))) (emb (.branchR (.here q₂)))
  | .branch _ q₁ _, emb, .branchL p => compilePos entry q₁ (emb ∘ .branchL) p
  | .branch _ _ q₂, emb, .branchR p => compilePos entry q₂ (emb ∘ .branchR) p
  | .goto l, _, .here _ => .goto (entry ∘ l)
  | .halt, _, .here _ => .halt

lemma microStep_compilePos {K Λ σ Sym PC : Type} [DecidableEq K]
    (entry : Λ → PC) (prog : PC → MicroOp K PC σ Sym)
    (q : TM2.Stmt (fun _ : K ↦ Sym) Λ σ) (emb : StmtPos q → PC)
    (hprog : ∀ p, prog (emb p) = compilePos entry q emb p)
    (v : σ) (S : K → List Sym) :
    ∃ d, 1 ≤ d ∧ d ≤ stmtDepth q ∧
      (microStep prog)^[d] (some (emb (.here q)), v, S) =
        let res := TM2.stepAux q v S
        (res.l.map entry, res.var, res.stk) := by
  induction q generalizing v S with
  | push k f q ih =>
    have h0 : microStep prog (some (emb (.here (.push k f q))), v, S) =
        (some (emb (.push (.here q))), v, z0 S k (f v :: S k)) := by
      simp only [microStep, microStepCtrl, hprog (.here _), compilePos]
      congr 1; congr 1; funext k'
      simp only [microStepStk, hprog (.here _), compilePos]
      by_cases hk : k = k'
      · subst hk; simp
      · simp [hk, Ne.symm hk]
    rcases ih (emb ∘ .push) (fun p ↦ hprog (.push p)) v (z0 S k (f v :: S k))
      with ⟨d, hd1, hdd, hrun⟩
    refine ⟨d + 1, by omega, by simp [stmtDepth]; omega, ?_⟩
    rw [za, h0]; exact hrun
  | peek k f q ih =>
    have h0 : microStep prog (some (emb (.here (.peek k f q))), v, S) =
        (some (emb (.peek (.here q))), f v (S k).head?, S) := by
      simp [microStep, microStepCtrl, microReadHead, microStepStk, hprog (.here _), compilePos]
    rcases ih (emb ∘ .peek) (fun p ↦ hprog (.peek p)) (f v (S k).head?) S with ⟨d, hd1, hdd, hrun⟩
    refine ⟨d + 1, by omega, by simp [stmtDepth]; omega, ?_⟩
    rw [za, h0]; exact hrun
  | pop k f q ih =>
    have h0 : microStep prog (some (emb (.here (.pop k f q))), v, S) =
        (some (emb (.pop (.here q))), f v (S k).head?, z0 S k (S k).tail) := by
      simp only [microStep, microStepCtrl, microReadHead, hprog (.here _), compilePos]
      congr 1; congr 1; funext k'
      simp only [microStepStk, hprog (.here _), compilePos]
      by_cases hk : k = k'
      · subst hk; simp
      · simp [hk, Ne.symm hk]
    rcases ih (emb ∘ .pop) (fun p ↦ hprog (.pop p)) (f v (S k).head?)
      (z0 S k (S k).tail) with ⟨d, hd1, hdd, hrun⟩
    refine ⟨d + 1, by omega, by simp [stmtDepth]; omega, ?_⟩
    rw [za, h0]; exact hrun
  | load a q ih =>
    have h0 : microStep prog (some (emb (.here (.load a q))), v, S) =
        (some (emb (.load (.here q))), a v, S) := by
      simp [microStep, microStepCtrl, microStepStk, hprog (.here _), compilePos]
    rcases ih (emb ∘ .load) (fun p ↦ hprog (.load p)) (a v) S with ⟨d, hd1, hdd, hrun⟩
    refine ⟨d + 1, by omega, by simp [stmtDepth]; omega, ?_⟩
    rw [za, h0]; exact hrun
  | branch c q₁ q₂ ih₁ ih₂ =>
    cases hcv : c v
    · have h0 : microStep prog (some (emb (.here (.branch c q₁ q₂))), v, S) =
          (some (emb (.branchR (.here q₂))), v, S) := by
        simp [microStep, microStepCtrl, microStepStk, hprog (.here _), compilePos, hcv]
      rcases ih₂ (emb ∘ .branchR) (fun p ↦ hprog (.branchR p)) v S with ⟨d, hd1, hdd, hrun⟩
      refine ⟨d + 1, by omega, by simp [stmtDepth]; omega, ?_⟩
      rw [za, h0]; simpa [TM2.stepAux, hcv] using hrun
    · have h0 : microStep prog (some (emb (.here (.branch c q₁ q₂))), v, S) =
          (some (emb (.branchL (.here q₁))), v, S) := by
        simp [microStep, microStepCtrl, microStepStk, hprog (.here _), compilePos, hcv]
      rcases ih₁ (emb ∘ .branchL) (fun p ↦ hprog (.branchL p)) v S with ⟨d, hd1, hdd, hrun⟩
      refine ⟨d + 1, by omega, by simp [stmtDepth]; omega, ?_⟩
      rw [za, h0]; simpa [TM2.stepAux, hcv] using hrun
  | goto l =>
    refine ⟨1, le_rfl, le_rfl, ?_⟩
    simp [microStep, microStepCtrl, microStepStk, hprog (.here _), compilePos, TM2.stepAux]
  | halt =>
    refine ⟨1, le_rfl, le_rfl, ?_⟩
    simp [microStep, microStepCtrl, microStepStk, hprog (.here _), compilePos, TM2.stepAux]

section UniformNormalization

def stmtPushCount {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => stmtPushCount q + 1
  | .peek _ _ q | .pop _ _ q | .load _ q => stmtPushCount q
  | .branch _ q₁ q₂ => stmtPushCount q₁ + stmtPushCount q₂
  | .goto _ | .halt => 0

def stmtPushLookup {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (k : K) : (q : TM2.Stmt Γ Λ σ) → Fin (stmtPushCount q) → σ → Option (Γ k)
  | .push k' f q, i, s =>
    Fin.lastCases (motive := fun _ ↦ Option (Γ k))
      (if h : k' = k then some (h ▸ f s) else none) (fun j ↦ stmtPushLookup k q j s) i
  | .peek _ _ q, i, s | .pop _ _ q, i, s | .load _ q, i, s => stmtPushLookup k q i s
  | .branch _ q₁ q₂, i, s =>
    Fin.addCases (motive := fun _ ↦ Option (Γ k))
      (fun j ↦ stmtPushLookup k q₁ j s) (fun j ↦ stmtPushLookup k q₂ j s) i
  | .goto _, i, _ | .halt, i, _ => Fin.elim0 i

abbrev RawSym (tm : FinTM2) : Type :=
  (tm.Γ tm.k₀) ⊕ (Σ l : tm.Λ, Fin (stmtPushCount (tm.m l)) × tm.σ)

instance instFintypeRawSym (tm : FinTM2) : Fintype (RawSym tm) := by
  let _ := tm.ΛFin; let _ := tm.σFin; let _ := tm.Γk₀Fin; infer_instance

def evalRawSym (tm : FinTM2) (k : tm.K) : RawSym tm → Option (tm.Γ k)
  | .inl a => let _ := tm.kDecidableEq; if h : tm.k₀ = k then some (h ▸ a) else none
  | .inr ⟨l, idx, s⟩ => let _ := tm.kDecidableEq; stmtPushLookup k (tm.m l) idx s

def compileStmtUni {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    {nK nΛ nσ C : ℕ} (eK : K ≃ Fin nK) (eΛ : Λ ≃ Fin nΛ) (eσ : σ ≃ Fin nσ)
    (ev : ∀ k, Fin C → Option (Γ k)) :
    (q : TM2.Stmt Γ Λ σ) → (Fin (stmtPushCount q) × σ → Fin C) →
      TM2.Stmt (fun _ : Fin nK ↦ Fin C) (Fin nΛ) (Fin nσ)
  | .push k _ q, mkC =>
    .push (eK k) (fun sv ↦ mkC (Fin.last _, eσ.symm sv))
      (compileStmtUni eK eΛ eσ ev q (fun p ↦ mkC (p.1.castSucc, p.2)))
  | .peek k f q, mkC =>
    .peek (eK k) (fun sv o ↦ eσ (f (eσ.symm sv) (o.bind (ev k))))
      (compileStmtUni eK eΛ eσ ev q mkC)
  | .pop k f q, mkC =>
    .pop (eK k) (fun sv o ↦ eσ (f (eσ.symm sv) (o.bind (ev k))))
      (compileStmtUni eK eΛ eσ ev q mkC)
  | .load a q, mkC =>
    .load (fun sv ↦ eσ (a (eσ.symm sv))) (compileStmtUni eK eΛ eσ ev q mkC)
  | .branch c q₁ q₂, mkC =>
    .branch (fun sv ↦ c (eσ.symm sv))
      (compileStmtUni eK eΛ eσ ev q₁ (fun p ↦ mkC (Fin.castAdd _ p.1, p.2)))
      (compileStmtUni eK eΛ eσ ev q₂ (fun p ↦ mkC (Fin.natAdd _ p.1, p.2)))
  | .goto l, _ => .goto (fun sv ↦ eΛ (l (eσ.symm sv)))
  | .halt, _ => .halt

def decodeUniCfg {K : Type} {Γ : K → Type} {Λ σ : Type}
    {nK nΛ nσ C : ℕ} (eK : K ≃ Fin nK) (eΛ : Λ ≃ Fin nΛ) (eσ : σ ≃ Fin nσ)
    (ev : ∀ k, Fin C → Option (Γ k))
    (u : TM2.Cfg (fun _ : Fin nK ↦ Fin C) (Fin nΛ) (Fin nσ)) : TM2.Cfg Γ Λ σ :=
  ⟨u.l.map eΛ.symm, eσ.symm u.var, fun k ↦ (u.stk (eK k)).filterMap (ev k)⟩

end UniformNormalization

lemma stepAux_compileStmtUni {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    {nK nΛ nσ C : ℕ} (eK : K ≃ Fin nK) (eΛ : Λ ≃ Fin nΛ) (eσ : σ ≃ Fin nσ)
    (ev : ∀ k, Fin C → Option (Γ k))
    (q : TM2.Stmt Γ Λ σ) (mkC : Fin (stmtPushCount q) × σ → Fin C)
    (hmk : ∀ (i : Fin (stmtPushCount q)) (s : σ) (k : K),
      ev k (mkC (i, s)) = stmtPushLookup k q i s)
    (v : Fin nσ) (S : Fin nK → List (Fin C))
    (hS : ∀ k c, c ∈ S (eK k) → (ev k c).isSome) :
    (∀ k c, c ∈ (TM2.stepAux (compileStmtUni eK eΛ eσ ev q mkC) v S).stk (eK k) →
      (ev k c).isSome) ∧
    decodeUniCfg eK eΛ eσ ev (TM2.stepAux (compileStmtUni eK eΛ eσ ev q mkC) v S) =
      TM2.stepAux q (eσ.symm v) (fun k ↦ (S (eK k)).filterMap (ev k)) := by
  induction q generalizing v S with
  | push k f q ih =>
    dsimp only [compileStmtUni, TM2.stepAux]
    have hev_last : ev k (mkC (Fin.last _, eσ.symm v)) = some (f (eσ.symm v)) := by
      simpa [stmtPushLookup] using hmk (Fin.last (stmtPushCount q)) (eσ.symm v) k
    have hS' : ∀ k' c,
        c ∈ z0 S (eK k) (mkC (Fin.last _, eσ.symm v) :: S (eK k)) (eK k') →
        (ev k' c).isSome := fun k' c hc ↦ by
      by_cases hk : k' = k
      · subst hk; rw [zl] at hc
        rcases xe.mp hc with rfl | hc <;> [simp [hev_last]; exact hS _ c hc]
      · rw [z1 (eK.injective.ne hk)] at hc; exact hS _ c hc
    have hmk' : ∀ (j : Fin (stmtPushCount q)) (s : σ) (k' : K),
        ev k' ((fun p : Fin (stmtPushCount q) × σ ↦ mkC (p.1.castSucc, p.2)) (j, s)) =
          stmtPushLookup k' q j s := fun j s k' ↦ by
      simpa [stmtPushLookup] using hmk j.castSucc s k'
    have ⟨hinv, hdec⟩ := ih (fun p ↦ mkC (p.1.castSucc, p.2)) hmk' v _ hS'
    refine ⟨hinv, hdec.trans ?_⟩
    congr 1; funext k'
    by_cases hk : k' = k <;> [ (subst hk; simp [hev_last]); simp [hk, eK.injective.ne hk] ]
  | peek k f q ih =>
    dsimp only [compileStmtUni, TM2.stepAux]
    have hhead : (S (eK k)).head?.bind (ev k) = ((S (eK k)).filterMap (ev k)).head? := by
      rcases hSk : S (eK k) with _ | ⟨c, cs⟩; · rfl
      have hc : (ev k c).isSome := hS k c (by simp [hSk])
      rcases hev : ev k c with _ | x <;> [ (rw [hev] at hc; cases hc); simp [hev] ]
    have ⟨hinv, hdec⟩ := ih mkC hmk (eσ (f (eσ.symm v) ((S (eK k)).head?.bind (ev k)))) S hS
    exact ⟨hinv, hdec.trans (by rw [Equiv.symm_apply_apply, hhead])⟩
  | pop k f q ih =>
    dsimp only [compileStmtUni, TM2.stepAux]
    have hhead : (S (eK k)).head?.bind (ev k) = ((S (eK k)).filterMap (ev k)).head? := by
      rcases hSk : S (eK k) with _ | ⟨c, cs⟩; · rfl
      have hc : (ev k c).isSome := hS k c (by simp [hSk])
      rcases hev : ev k c with _ | x <;> [ (rw [hev] at hc; cases hc); simp [hev] ]
    have htail : ((S (eK k)).tail).filterMap (ev k) = ((S (eK k)).filterMap (ev k)).tail := by
      rcases hSk : S (eK k) with _ | ⟨c, cs⟩; · rfl
      have hc : (ev k c).isSome := hS k c (by simp [hSk])
      rcases hev : ev k c with _ | x <;> [ (rw [hev] at hc; cases hc); simp [hev] ]
    have hS' : ∀ k' c, c ∈ z0 S (eK k) (S (eK k)).tail (eK k') → (ev k' c).isSome := by
      intro k' c hc
      by_cases hk : k' = k
      · subst hk; rw [zl] at hc; exact hS _ c (List.mem_of_mem_tail hc)
      · rw [z1 (eK.injective.ne hk)] at hc; exact hS _ c hc
    have ⟨hinv, hdec⟩ :=
      ih mkC hmk (eσ (f (eσ.symm v) ((S (eK k)).head?.bind (ev k)))) _ hS'
    refine ⟨hinv, hdec.trans ?_⟩
    rw [Equiv.symm_apply_apply, hhead]; congr 1; funext k'
    by_cases hk : k' = k <;> [ (subst hk; simp [htail]); simp [hk, eK.injective.ne hk] ]
  | load a q ih =>
    dsimp only [compileStmtUni, TM2.stepAux]
    have ⟨hinv, hdec⟩ := ih mkC hmk (eσ (a (eσ.symm v))) S hS
    exact ⟨hinv, hdec.trans (by rw [Equiv.symm_apply_apply])⟩
  | branch c q₁ q₂ ih₁ ih₂ =>
    dsimp only [compileStmtUni, TM2.stepAux]
    cases hc : c (eσ.symm v)
    · try dsimp only [Bool.cond_false]
      refine ih₂ (fun p ↦ mkC (Fin.natAdd _ p.1, p.2)) (fun j s k' ↦ ?_) v S hS
      simpa [stmtPushLookup] using hmk (Fin.natAdd (stmtPushCount q₁) j) s k'
    · try dsimp only [Bool.cond_true]
      refine ih₁ (fun p ↦ mkC (Fin.castAdd _ p.1, p.2)) (fun j s k' ↦ ?_) v S hS
      simpa [stmtPushLookup] using hmk (Fin.castAdd (stmtPushCount q₂) j) s k'
  | goto _ | halt => exact ⟨hS, by simp [compileStmtUni, TM2.stepAux, decodeUniCfg]⟩

structure MicroCompiled (tm : FinTM2) where

  nK : ℕ

  nPC : ℕ

  nσ : ℕ

  C : ℕ

  eK : tm.K ≃ Fin nK

  ev : ∀ k : tm.K, Fin C → Option (tm.Γ k)

  inSym : tm.Γ tm.k₀ → Fin C

  inSym_ev : ∀ a, ev tm.k₀ (inSym a) = some a

  inSym_injective : zu inSym

  pcMain : Fin nPC

  vInit : Fin nσ

  prog : Fin nPC → MicroOp (Fin nK) (Fin nPC) (Fin nσ) (Fin C)

  maxDepth : ℕ

  maxDepth_pos : 0 < maxDepth

  simulate_outputsInTime :
    ∀ {L : List (tm.Γ tm.k₀)} {L' : List (tm.Γ tm.k₁)} {T : ℕ},
      TM2OutputsInTime tm L (some L') T →
        let initCfg : MicroCfg (Fin nK) (Fin nPC) (Fin nσ) (Fin C) :=
          (some pcMain, vInit, fun k ↦ if k = eK tm.k₀ then L.map inSym else [])
        let res := (microStep prog)^[maxDepth * T] initCfg
        res.1 = none ∧ (res.2.2 (eK tm.k₁)).head?.bind (ev tm.k₁) = L'.head?

lemma compileFinTM2_sim {tm : FinTM2} {L : List (tm.Γ tm.k₀)} {L' : List (tm.Γ tm.k₁)}
    {T : ℕ} (hout : TM2OutputsInTime tm L (some L') T) :
    let _ := tm.kDecidableEq; let _ := tm.kFin; let _ := tm.ΛFin
    let _ := tm.σFin; let _ := tm.Γk₀Fin
    let eK : tm.K ≃ Fin (zb tm.K) := zq tm.K
    let eΛ : tm.Λ ≃ Fin (zb tm.Λ) := zq tm.Λ
    let eσ : tm.σ ≃ Fin (zb tm.σ) := zq tm.σ
    let eC : RawSym tm ≃ Fin (zb (RawSym tm)) := zq (RawSym tm)
    let nK := zb tm.K; let nΛ := zb tm.Λ
    let nσ := zb tm.σ; let C := zb (RawSym tm)
    let ev : ∀ k, Fin C → Option (tm.Γ k) := fun k c ↦ evalRawSym tm k (eC.symm c)
    let mUni : Fin nΛ → TM2.Stmt (fun _ : Fin nK ↦ Fin C) (Fin nΛ) (Fin nσ) :=
      fun l ↦ compileStmtUni eK eΛ eσ ev (tm.m (eΛ.symm l))
        (fun p ↦ eC (.inr ⟨eΛ.symm l, p.1, p.2⟩))
    let PC := Σ l : Fin nΛ, StmtPos (mUni l)
    let ePC : PC ≃ Fin (zb PC) := zq PC
    let entry : Fin nΛ → Fin (zb PC) := fun l ↦ ePC ⟨l, .here (mUni l)⟩
    let prog : Fin (zb PC) → MicroOp (Fin nK) (Fin (zb PC)) (Fin nσ) (Fin C) :=
      fun pc ↦
        let node := ePC.symm pc
        compilePos entry (mUni node.1) (fun p ↦ ePC ⟨node.1, p⟩) node.2
    let maxDepth : ℕ := q7.sup (fun l : Fin nΛ ↦ stmtDepth (mUni l))
    let inSym : tm.Γ tm.k₀ → Fin C := fun a ↦ eC (.inl a)
    let initCfg : MicroCfg (Fin nK) (Fin (zb PC)) (Fin nσ) (Fin C) :=
      (some (entry (eΛ tm.main)), eσ tm.initialState,
        fun k ↦ if k = eK tm.k₀ then L.map inSym else [])
    let res := (microStep prog)^[maxDepth * T] initCfg
    res.1 = none ∧ (res.2.2 (eK tm.k₁)).head?.bind (ev tm.k₁) = L'.head? := by
  let _ := tm.kDecidableEq; let _ := tm.kFin; let _ := tm.ΛFin
  let _ := tm.σFin; let _ := tm.Γk₀Fin
  let eK : tm.K ≃ Fin (zb tm.K) := zq tm.K
  let eΛ : tm.Λ ≃ Fin (zb tm.Λ) := zq tm.Λ
  let eσ : tm.σ ≃ Fin (zb tm.σ) := zq tm.σ
  let eC : RawSym tm ≃ Fin (zb (RawSym tm)) := zq (RawSym tm)
  let nK := zb tm.K; let nΛ := zb tm.Λ
  let nσ := zb tm.σ; let C := zb (RawSym tm)
  let ev : ∀ k, Fin C → Option (tm.Γ k) := fun k c ↦ evalRawSym tm k (eC.symm c)
  let mUni : Fin nΛ → TM2.Stmt (fun _ : Fin nK ↦ Fin C) (Fin nΛ) (Fin nσ) :=
    fun l ↦ compileStmtUni eK eΛ eσ ev (tm.m (eΛ.symm l))
      (fun p ↦ eC (.inr ⟨eΛ.symm l, p.1, p.2⟩))
  let PC := Σ l : Fin nΛ, StmtPos (mUni l)
  let ePC : PC ≃ Fin (zb PC) := zq PC
  let entry : Fin nΛ → Fin (zb PC) := fun l ↦ ePC ⟨l, .here (mUni l)⟩
  let prog : Fin (zb PC) → MicroOp (Fin nK) (Fin (zb PC)) (Fin nσ) (Fin C) :=
    fun pc ↦
      let node := ePC.symm pc
      compilePos entry (mUni node.1) (fun p ↦ ePC ⟨node.1, p⟩) node.2
  let maxDepth : ℕ := q7.sup (fun l : Fin nΛ ↦ stmtDepth (mUni l))
  have hDepth_ge : ∀ l : Fin nΛ, stmtDepth (mUni l) ≤ maxDepth := fun l ↦
    qu (f := fun l' : Fin nΛ ↦ stmtDepth (mUni l')) (zf l)
  let inSym : tm.Γ tm.k₀ → Fin C := fun a ↦ eC (.inl a)
  have hinSym_ev : ∀ a, ev tm.k₀ (inSym a) = some a := fun a ↦ by simp [ev, inSym, evalRawSym]
  have hsim : ∀ (s : ℕ) (ol : Option (Fin nΛ)) (v : Fin nσ) (S : Fin nK → List (Fin C)),
      (∀ k c, c ∈ S (eK k) → (ev k c).isSome) →
      (flip bind tm.step)^[s] (some (decodeUniCfg eK eΛ eσ ev ⟨ol, v, S⟩)) =
        some (haltList tm L') →
      ∃ d ≤ maxDepth * s,
        let res := (microStep prog)^[d] (ol.map entry, v, S)
        res.1 = none ∧ (∀ k c, c ∈ res.2.2 (eK k) → (ev k c).isSome) ∧
          (res.2.2 (eK tm.k₁)).filterMap (ev tm.k₁) = L' := by
    intro s; induction s with
    | zero =>
      intro ol v S hS h0
      have hcfg : decodeUniCfg eK eΛ eσ ev ⟨ol, v, S⟩ = haltList tm L' := q4 h0
      cases ol with
      | none =>
        refine ⟨0, z5 _, rfl, hS, ?_⟩
        simpa [decodeUniCfg, haltList] using
          congrArg (fun c : TM2.Cfg tm.Γ tm.Λ tm.σ ↦ c.stk tm.k₁) hcfg
      | some l =>
        have hl := congrArg (fun c : TM2.Cfg tm.Γ tm.Λ tm.σ ↦ c.l) hcfg
        simp [decodeUniCfg, haltList] at hl
    | succ s ih =>
      intro ol v S hS hst
      cases ol with
      | none =>
        rw [za] at hst
        have hs0 : flip bind tm.step (some (decodeUniCfg eK eΛ eσ ev ⟨none, v, S⟩)) = none := rfl
        rw [hs0, iterate_bind_none] at hst; cases hst
      | some l =>
        have hmk : ∀ (i : Fin (stmtPushCount (tm.m (eΛ.symm l)))) (st : tm.σ) (k : tm.K),
            ev k (eC (.inr ⟨eΛ.symm l, i, st⟩)) = stmtPushLookup k (tm.m (eΛ.symm l)) i st :=
          fun _ _ _ ↦ by simp [ev, evalRawSym]
        have ⟨hinv, hdec⟩ := stepAux_compileStmtUni eK eΛ eσ ev (tm.m (eΛ.symm l))
          (fun p ↦ eC (.inr ⟨eΛ.symm l, p.1, p.2⟩)) hmk v S hS
        have hs1 : tm.step (decodeUniCfg eK eΛ eσ ev ⟨some l, v, S⟩) =
            some (decodeUniCfg eK eΛ eσ ev (TM2.stepAux (mUni l) v S)) := by
          change some (TM2.stepAux (tm.m (eΛ.symm l)) (eσ.symm v)
            (fun k ↦ (S (eK k)).filterMap (ev k))) = _
          exact congrArg some hdec.symm
        rw [iterate_bind_some_step tm.step s hs1] at hst
        have hprog_l : ∀ p : StmtPos (mUni l),
            prog (ePC ⟨l, p⟩) = compilePos entry (mUni l) (fun q ↦ ePC ⟨l, q⟩) p := fun p ↦ by
          dsimp only [prog]; rw [Equiv.symm_apply_apply]
        obtain ⟨d₁, _, hd₁, hmicro₁⟩ := microStep_compilePos entry prog (mUni l)
          (fun p ↦ ePC ⟨l, p⟩) hprog_l v S
        set nxt := TM2.stepAux (mUni l) v S
        obtain ⟨d₂, hd₂, hres⟩ := ih nxt.l nxt.var nxt.stk hinv hst
        refine ⟨d₁ + d₂, ?_, ?_⟩
        · have hd₁' : d₁ ≤ maxDepth := hd₁.trans (hDepth_ge l)
          rw [Nat.mul_succ]; omega
        · rw [j9 d₁ d₂, j3]
          have hmicro₁' :
              (microStep prog)^[d₁] (jv entry (some l), v, S) =
                (jv entry nxt.l, nxt.var, nxt.stk) := hmicro₁
          dsimp only; rw [hmicro₁']; exact hres
  let initS : Fin nK → List (Fin C) := fun k ↦ if k = eK tm.k₀ then L.map inSym else []
  have hinit_inv : ∀ k c, c ∈ initS (eK k) → (ev k c).isSome := fun k c hc ↦ by
    dsimp only [initS] at hc
    by_cases hk : k = tm.k₀
    · subst hk; rw [if_pos rfl] at hc
      rcases xh.mp hc with ⟨a, _, rfl⟩; simp [hinSym_ev]
    · rw [if_neg (eK.injective.ne hk)] at hc; cases hc
  have hinit_dec : decodeUniCfg eK eΛ eσ ev ⟨some (eΛ tm.main), eσ tm.initialState, initS⟩ =
      initList tm L := by
    refine cfg_ext (by simp [decodeUniCfg, initList]) (by simp [decodeUniCfg, initList]) fun k ↦ ?_
    dsimp only [decodeUniCfg, initS]
    by_cases hk : k = tm.k₀
    · subst hk; rw [if_pos rfl, j2]
      have hflt : L.filterMap (ev tm.k₀ ∘ inSym) = L := by
        have hgo : ∀ xs : List (tm.Γ tm.k₀), xs.filterMap (ev tm.k₀ ∘ inSym) = xs := by
          intro xs; induction xs with
          | nil => rfl
          | cons a as ih => rw [q8 (by simpa using hinSym_ev a), ih]
        exact hgo L
      rw [hflt]; simp [initList]
    · rw [if_neg (eK.injective.ne hk), j1]; simp [initList, hk]
  have hout_eq : (flip bind tm.step)^[hout.steps]
      (some (decodeUniCfg eK eΛ eσ ev ⟨some (eΛ tm.main), eσ tm.initialState, initS⟩)) =
      some (haltList tm L') := by
    rw [hinit_dec]; exact hout.evals_in_steps
  obtain ⟨d, hd, hpc_none, hres_inv, hres_flt⟩ :=
    hsim hout.steps (some (eΛ tm.main)) (eσ tm.initialState) initS hinit_inv hout_eq
  change ((microStep prog)^[d] (some (entry (eΛ tm.main)), eσ tm.initialState, initS)).1 = none
    at hpc_none
  change ∀ (k : tm.K), ∀ c ∈ ((microStep prog)^[d]
    (some (entry (eΛ tm.main)), eσ tm.initialState, initS)).2.2 (eK k), (ev k c).isSome = true
    at hres_inv
  change (((microStep prog)^[d]
    (some (entry (eΛ tm.main)), eσ tm.initialState, initS)).2.2 (eK tm.k₁)).filterMap (ev tm.k₁) =
    L' at hres_flt
  have hdT : d ≤ maxDepth * T := hd.trans (kb maxDepth hout.steps_le_m)
  obtain ⟨rem, hrem⟩ := k1 hdT
  dsimp only
  have hres_eq :
      (microStep prog)^[maxDepth * T] (some (entry (eΛ tm.main)), eσ tm.initialState, initS) =
        (microStep prog)^[d] (some (entry (eΛ tm.main)), eσ tm.initialState, initS) := by
    rw [hrem, j9 d rem, j3]
    rcases hr : (microStep prog)^[d] (some (entry (eΛ tm.main)), eσ tm.initialState, initS)
      with ⟨opc, v, S⟩
    rw [hr] at hpc_none; dsimp only at hpc_none; subst hpc_none
    exact iterate_microStep_none prog v S rem
  rw [hres_eq]
  refine ⟨hpc_none, ?_⟩
  rw [← hres_flt]
  rcases hSk : ((microStep prog)^[d]
      (some (entry (eΛ tm.main)), eσ tm.initialState, initS)).2.2 (eK tm.k₁) with _ | ⟨c, cs⟩
  · simp
  · have hc : (ev tm.k₁ c).isSome := hres_inv tm.k₁ c (by simp [hSk])
    rcases hev : ev tm.k₁ c with _ | x
    · rw [hev] at hc; cases hc
    · simp only [qo, qh, q8 hev]
      exact hev

noncomputable def compileFinTM2 (tm : FinTM2) : MicroCompiled tm :=
  let _ := tm.kDecidableEq; let _ := tm.kFin; let _ := tm.ΛFin
  let _ := tm.σFin; let _ := tm.Γk₀Fin
  let eK : tm.K ≃ Fin (zb tm.K) := zq tm.K
  let eΛ : tm.Λ ≃ Fin (zb tm.Λ) := zq tm.Λ
  let eσ : tm.σ ≃ Fin (zb tm.σ) := zq tm.σ
  let eC : RawSym tm ≃ Fin (zb (RawSym tm)) := zq (RawSym tm)
  let nK := zb tm.K; let nΛ := zb tm.Λ
  let nσ := zb tm.σ; let C := zb (RawSym tm)
  let ev : ∀ k, Fin C → Option (tm.Γ k) := fun k c ↦ evalRawSym tm k (eC.symm c)
  let mUni : Fin nΛ → TM2.Stmt (fun _ : Fin nK ↦ Fin C) (Fin nΛ) (Fin nσ) :=
    fun l ↦ compileStmtUni eK eΛ eσ ev (tm.m (eΛ.symm l))
      (fun p ↦ eC (.inr ⟨eΛ.symm l, p.1, p.2⟩))
  let PC := Σ l : Fin nΛ, StmtPos (mUni l)
  let ePC : PC ≃ Fin (zb PC) := zq PC
  let entry : Fin nΛ → Fin (zb PC) := fun l ↦ ePC ⟨l, .here (mUni l)⟩
  let prog : Fin (zb PC) → MicroOp (Fin nK) (Fin (zb PC)) (Fin nσ) (Fin C) :=
    fun pc ↦
      let node := ePC.symm pc
      compilePos entry (mUni node.1) (fun p ↦ ePC ⟨node.1, p⟩) node.2
  let maxDepth : ℕ := q7.sup (fun l : Fin nΛ ↦ stmtDepth (mUni l))
  have hDepth_ge : ∀ l : Fin nΛ, stmtDepth (mUni l) ≤ maxDepth := fun l ↦
    qu (f := fun l' : Fin nΛ ↦ stmtDepth (mUni l')) (zf l)
  have hDepth_pos : 0 < maxDepth := by
    have h1 := one_le_stmtDepth (mUni (eΛ tm.main))
    have h2 := hDepth_ge (eΛ tm.main); omega
  let inSym : tm.Γ tm.k₀ → Fin C := fun a ↦ eC (.inl a)
  { nK := nK, nPC := zb PC, nσ := nσ, C := C, eK := eK, ev := ev,
    inSym := inSym,
    inSym_ev := fun a ↦ by simp [ev, inSym, evalRawSym],
    inSym_injective := fun a b h ↦ by have h' := eC.injective h; cases h'; rfl,
    pcMain := entry (eΛ tm.main), vInit := eσ tm.initialState, prog := prog,
    maxDepth := maxDepth, maxDepth_pos := hDepth_pos,
    simulate_outputsInTime := fun hout ↦ by exact compileFinTM2_sim hout }

end Computability

end

end PLM48

section PLM49

section

namespace Computability

open Turing

def bitWidth : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => Nat.log2 (n + 1) + 1

lemma bitWidth_pos (N : ℕ) : 0 < bitWidth N := by
  cases N with
  | zero => decide
  | succ n => cases n with | zero => decide | succ _ => simp [bitWidth]

theorem lt_two_pow_bitWidth {N x : ℕ} (hx : x < N) : x < 2 ^ bitWidth N := by
  cases N with
  | zero => omega
  | succ n =>
    cases n with
    | zero =>
      obtain rfl : x = 0 := by omega
      decide
    | succ n =>
      dsimp only [bitWidth]
      have hlt : n + 1 < 2 ^ (Nat.log2 (n + 1) + 1) := Nat.lt_log2_self
      omega

def decodeNatBits : {w : ℕ} → (Fin w → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, f => (if f 0 then 1 else 0) + 2 * decodeNatBits (f ∘ Fin.succ)

@[simp] lemma decodeNatBits_zero (f : Fin 0 → Bool) : decodeNatBits f = 0 := rfl

@[simp] lemma decodeNatBits_succ {w : ℕ} (f : Fin (w + 1) → Bool) :
    decodeNatBits f = (if f 0 then 1 else 0) + 2 * decodeNatBits (f ∘ Fin.succ) := rfl

lemma decodeNatBits_encode {w x : ℕ} (hx : x < 2 ^ w) :
    decodeNatBits (fun i : Fin w ↦ qf x i.1) = x := by
  induction w generalizing x with
  | zero =>
    obtain rfl : x = 0 := by omega
    rfl
  | succ w ih =>
    rw [decodeNatBits_succ]
    have htl : ((fun i : Fin (w + 1) ↦ qf x i.1) ∘ Fin.succ) =
        (fun i : Fin w ↦ qf (x / 2) i.1) := by
      funext i; simp [z4, Nat.testBit_div_two]
    rw [htl, ih (by rw [pow_succ'] at hx; omega)]
    have h0 : qf x 0 = (x % 2 == 1) := by
      simp [qf, Nat.shiftRight_zero, Nat.one_and_eq_mod_two]
    change (if qf x 0 = true then 1 else 0) + 2 * (x / 2) = x
    rw [h0]
    cases hmod : x % 2 with
    | zero => simp; omega
    | succ r =>
      have : r = 0 := by omega
      subst this; simp; omega

def encodeOptFinBits (N : ℕ) (o : Option (Fin N)) (i : Fin (bitWidth (N + 1))) : Bool :=
  qf (match o with | none => 0 | some x => x.1 + 1) i.1

def decodeOptFinBits (N : ℕ) (f : Fin (bitWidth (N + 1)) → Bool) : Option (Fin N) :=
  match decodeNatBits f with
  | 0 => none
  | k + 1 => if hk : k < N then some ⟨k, hk⟩ else none

lemma decodeOptFinBits_def (N : ℕ) (f : Fin (bitWidth (N + 1)) → Bool) :
    decodeOptFinBits N f =
      match decodeNatBits f with
      | 0 => none
      | k + 1 => if hk : k < N then some ⟨k, hk⟩ else none := rfl

@[simp] theorem decodeOptFinBits_encodeOptFinBits (N : ℕ) (o : Option (Fin N)) :
    decodeOptFinBits N (encodeOptFinBits N o) = o := by
  cases o with
  | none =>
    have hd : decodeNatBits (encodeOptFinBits N none) = 0 :=
      decodeNatBits_encode (lt_two_pow_bitWidth (kg N))
    rw [decodeOptFinBits_def, hd]
  | some x =>
    have hd : decodeNatBits (encodeOptFinBits N (some x)) = x.1 + 1 :=
      decodeNatBits_encode (lt_two_pow_bitWidth (Nat.succ_lt_succ x.2))
    rw [decodeOptFinBits_def, hd]; simp [x.2]

def encodeCtrlBits (nPC nσ : ℕ) (opc : Option (Fin nPC)) (v : Fin nσ)
    (i : Fin (bitWidth (nPC + 1) + bitWidth nσ)) : Bool :=
  if h : i.1 < bitWidth (nPC + 1) then encodeOptFinBits nPC opc ⟨i.1, h⟩
  else qf v.1 (i.1 - bitWidth (nPC + 1))

def decodeCtrlBits (nPC nσ : ℕ) (f : Fin (bitWidth (nPC + 1) + bitWidth nσ) → Bool) :
    Option (Fin nPC) × Option (Fin nσ) :=
  let opc := decodeOptFinBits nPC (fun i ↦ f ⟨i.1, lt_of_lt_of_le i.2 (zp _ _)⟩)
  let vn := decodeNatBits (fun i : Fin (bitWidth nσ) ↦
    f ⟨bitWidth (nPC + 1) + i.1, zn i.2 _⟩)
  (opc, if hv : vn < nσ then some ⟨vn, hv⟩ else none)

lemma decodeCtrlBits_def (nPC nσ : ℕ) (f : Fin (bitWidth (nPC + 1) + bitWidth nσ) → Bool) :
    decodeCtrlBits nPC nσ f =
      let opc := decodeOptFinBits nPC (fun i ↦ f ⟨i.1, lt_of_lt_of_le i.2 (zp _ _)⟩)
      let vn := decodeNatBits (fun i : Fin (bitWidth nσ) ↦
        f ⟨bitWidth (nPC + 1) + i.1, zn i.2 _⟩)
      (opc, if hv : vn < nσ then some ⟨vn, hv⟩ else none) := rfl

@[simp] theorem decodeCtrlBits_encodeCtrlBits {nPC nσ : ℕ}
    (opc : Option (Fin nPC)) (v : Fin nσ) :
    decodeCtrlBits nPC nσ (encodeCtrlBits nPC nσ opc v) = (opc, some v) := by
  have h1 : (fun i : Fin (bitWidth (nPC + 1)) ↦
      encodeCtrlBits nPC nσ opc v ⟨i.1, lt_of_lt_of_le i.2 (zp _ _)⟩) =
      encodeOptFinBits nPC opc := by
    funext i; simp [encodeCtrlBits, i.2]
  have h2 : decodeNatBits (fun i : Fin (bitWidth nσ) ↦
      encodeCtrlBits nPC nσ opc v ⟨bitWidth (nPC + 1) + i.1, zn i.2 _⟩) = v.1 := by
    have hf : (fun i : Fin (bitWidth nσ) ↦
        encodeCtrlBits nPC nσ opc v ⟨bitWidth (nPC + 1) + i.1, zn i.2 _⟩) =
        (fun i : Fin (bitWidth nσ) ↦ qf v.1 i.1) := by
      funext i
      simp [encodeCtrlBits, show ¬ (bitWidth (nPC + 1) + i.1 < bitWidth (nPC + 1)) by omega]
    rw [hf]; exact decodeNatBits_encode (lt_two_pow_bitWidth v.2)
  rw [decodeCtrlBits_def]; dsimp only
  rw [h1, decodeOptFinBits_encodeOptFinBits, h2]
  simp [v.2]

abbrev microBCtrl {tm : FinTM2} (M : MicroCompiled tm) : ℕ :=
  bitWidth (M.nPC + 1) + bitWidth M.nσ

abbrev microBSym {tm : FinTM2} (M : MicroCompiled tm) : ℕ :=
  bitWidth (M.C + 1)

lemma microBSym_def {tm : FinTM2} (M : MicroCompiled tm) :
    microBSym M = bitWidth (M.C + 1) := rfl

def microRelInitCtrl {tm : FinTM2} (M : MicroCompiled tm) :
    (Fin (microBCtrl M) → Bool) → Bool := fun w ↦
  decide (decodeCtrlBits M.nPC M.nσ w = (some M.pcMain, some M.vInit))

lemma microRelInitCtrl_def {tm : FinTM2} (M : MicroCompiled tm) (w : Fin (microBCtrl M) → Bool) :
    microRelInitCtrl M w = decide (decodeCtrlBits M.nPC M.nσ w = (some M.pcMain, some M.vInit)) :=
  rfl

def microRelCtrl {tm : FinTM2} (M : MicroCompiled tm) :
    (Fin (2 * microBCtrl M + microBSym M) → Bool) → Bool := fun w ↦
  let c0 := decodeCtrlBits M.nPC M.nσ
    fun i ↦ w ⟨i.1, by dsimp only [microBCtrl] at i ⊢; omega⟩
  let hs := decodeOptFinBits M.C
    fun i ↦ w ⟨microBCtrl M + i.1, by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
  let c1 := decodeCtrlBits M.nPC M.nσ
    fun i ↦ w ⟨microBCtrl M + microBSym M + i.1,
      by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
  match c0.2, c1.2 with
  | some v0, some v1 =>
    let nxt := microStepCtrl M.prog c0.1 v0 hs
    decide (c1.1 = nxt.1 ∧ v1 = nxt.2)
  | _, _ => false

lemma microRelCtrl_def {tm : FinTM2} (M : MicroCompiled tm)
    (w : Fin (2 * microBCtrl M + microBSym M) → Bool) :
    microRelCtrl M w =
      let c0 := decodeCtrlBits M.nPC M.nσ
        fun i ↦ w ⟨i.1, by dsimp only [microBCtrl] at i ⊢; omega⟩
      let hs := decodeOptFinBits M.C
        fun i ↦ w ⟨microBCtrl M + i.1, by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
      let c1 := decodeCtrlBits M.nPC M.nσ
        fun i ↦ w ⟨microBCtrl M + microBSym M + i.1,
          by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
      match c0.2, c1.2 with
      | some v0, some v1 =>
        let nxt := microStepCtrl M.prog c0.1 v0 hs
        decide (c1.1 = nxt.1 ∧ v1 = nxt.2)
      | _, _ => false := rfl

def microRelHead {tm : FinTM2} (M : MicroCompiled tm) (k : Fin M.nK) :
    (Fin (microBCtrl M + 2 * microBSym M) → Bool) → Bool := fun w ↦
  let c0 := decodeCtrlBits M.nPC M.nσ
    fun i ↦ w ⟨i.1, by dsimp only [microBCtrl] at i ⊢; omega⟩
  let hs := decodeOptFinBits M.C
    fun i ↦ w ⟨microBCtrl M + i.1, by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
  let top := decodeOptFinBits M.C
    fun i ↦ w ⟨microBCtrl M + microBSym M + i.1,
      by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
  match c0.1, c0.2 with
  | none, some _ => true
  | some pc, some _ =>
    match M.prog pc with
    | .peek k' _ _ | .pop k' _ _ => if k' = k then decide (hs = top) else true
    | _ => true
  | _, _ => false

lemma microRelHead_def {tm : FinTM2} (M : MicroCompiled tm) (k : Fin M.nK)
    (w : Fin (microBCtrl M + 2 * microBSym M) → Bool) :
    microRelHead M k w =
      let c0 := decodeCtrlBits M.nPC M.nσ
        fun i ↦ w ⟨i.1, by dsimp only [microBCtrl] at i ⊢; omega⟩
      let hs := decodeOptFinBits M.C
        fun i ↦ w ⟨microBCtrl M + i.1, by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
      let top := decodeOptFinBits M.C
        fun i ↦ w ⟨microBCtrl M + microBSym M + i.1,
          by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
      match c0.1, c0.2 with
      | none, some _ => true
      | some pc, some _ =>
        match M.prog pc with
        | .peek k' _ _ | .pop k' _ _ => if k' = k then decide (hs = top) else true
        | _ => true
      | _, _ => false := rfl

def microRelCell {tm : FinTM2} (M : MicroCompiled tm) (k : Fin M.nK) (isZero isLast : Bool) :
    (Fin (microBCtrl M + 4 * microBSym M) → Bool) → Bool := fun w ↦
  let c0 := decodeCtrlBits M.nPC M.nσ
    fun i ↦ w ⟨i.1, by dsimp only [microBCtrl] at i ⊢; omega⟩
  let left := decodeOptFinBits M.C
    fun i ↦ w ⟨microBCtrl M + i.1, by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
  let cur := decodeOptFinBits M.C
    fun i ↦ w ⟨microBCtrl M + microBSym M + i.1,
      by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
  let right := decodeOptFinBits M.C
    fun i ↦ w ⟨microBCtrl M + 2 * microBSym M + i.1,
      by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
  let next := decodeOptFinBits M.C
    fun i ↦ w ⟨microBCtrl M + 3 * microBSym M + i.1,
      by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
  match c0.1, c0.2 with
  | none, some _ => decide (next = cur)
  | some pc, some v0 =>
    match M.prog pc with
    | .push k' f _ =>
      if k' = k then decide (next = if isZero then some (f v0) else left)
      else decide (next = cur)
    | .pop k' _ _ =>
      if k' = k then decide (next = if isLast then none else right)
      else decide (next = cur)
    | _ => decide (next = cur)
  | _, _ => false

lemma microRelCell_def {tm : FinTM2} (M : MicroCompiled tm) (k : Fin M.nK) (isZero isLast : Bool)
    (w : Fin (microBCtrl M + 4 * microBSym M) → Bool) :
    microRelCell M k isZero isLast w =
      let c0 := decodeCtrlBits M.nPC M.nσ
        fun i ↦ w ⟨i.1, by dsimp only [microBCtrl] at i ⊢; omega⟩
      let left := decodeOptFinBits M.C
        fun i ↦ w ⟨microBCtrl M + i.1, by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
      let cur := decodeOptFinBits M.C
        fun i ↦ w ⟨microBCtrl M + microBSym M + i.1,
          by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
      let right := decodeOptFinBits M.C
        fun i ↦ w ⟨microBCtrl M + 2 * microBSym M + i.1,
          by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
      let next := decodeOptFinBits M.C
        fun i ↦ w ⟨microBCtrl M + 3 * microBSym M + i.1,
          by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
      match c0.1, c0.2 with
      | none, some _ => decide (next = cur)
      | some pc, some v0 =>
        match M.prog pc with
        | .push k' f _ =>
          if k' = k then decide (next = if isZero then some (f v0) else left)
          else decide (next = cur)
        | .pop k' _ _ =>
          if k' = k then decide (next = if isLast then none else right)
          else decide (next = cur)
        | _ => decide (next = cur)
      | _, _ => false := rfl

def microRelFixSym {tm : FinTM2} (M : MicroCompiled tm) (o : Option (Fin M.C)) :
    (Fin (microBSym M) → Bool) → Bool := fun w ↦
  decide (decodeOptFinBits M.C w = o)

lemma microRelFixSym_def {tm : FinTM2} (M : MicroCompiled tm) (o : Option (Fin M.C))
    (w : Fin (microBSym M) → Bool) :
    microRelFixSym M o w = decide (decodeOptFinBits M.C w = o) := rfl

def microRelWitnessCell {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C) :
    (Fin (microBSym M) → Bool) → Bool := fun w ↦
  match decodeOptFinBits M.C w with
  | none => true
  | some c => decide (c = inR false ∨ c = inR true)

lemma microRelWitnessCell_def {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (w : Fin (microBSym M) → Bool) :
    microRelWitnessCell M inR w =
      match decodeOptFinBits M.C w with
      | none => true
      | some c => decide (c = inR false ∨ c = inR true) := rfl

def microRelWitnessBlank {tm : FinTM2} (M : MicroCompiled tm) :
    (Fin (microBSym M + microBSym M) → Bool) → Bool := fun w ↦
  let prev := decodeOptFinBits M.C
    fun i ↦ w ⟨i.1, lt_of_lt_of_le i.2 (zp _ _)⟩
  let cur := decodeOptFinBits M.C
    fun i ↦ w ⟨microBSym M + i.1, zn i.2 _⟩
  match prev with
  | none => decide (cur = none)
  | some _ => true

lemma microRelWitnessBlank_def {tm : FinTM2} (M : MicroCompiled tm)
    (w : Fin (microBSym M + microBSym M) → Bool) :
    microRelWitnessBlank M w =
      let prev := decodeOptFinBits M.C
        fun i ↦ w ⟨i.1, lt_of_lt_of_le i.2 (zp _ _)⟩
      let cur := decodeOptFinBits M.C
        fun i ↦ w ⟨microBSym M + i.1, zn i.2 _⟩
      match prev with
      | none => decide (cur = none)
      | some _ => true := rfl

def microRelAccept {tm : FinTM2} (M : MicroCompiled tm) (isAcceptSym : Fin M.C → Bool) :
    (Fin (microBCtrl M + microBSym M) → Bool) → Bool := fun w ↦
  let c := decodeCtrlBits M.nPC M.nσ
    fun i ↦ w ⟨i.1, by dsimp only [microBCtrl] at i ⊢; omega⟩
  let top := decodeOptFinBits M.C
    fun i ↦ w ⟨microBCtrl M + i.1, by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
  match c.1, c.2, top with
  | none, some _, some sym => isAcceptSym sym
  | _, _, _ => false

lemma microRelAccept_def {tm : FinTM2} (M : MicroCompiled tm) (isAcceptSym : Fin M.C → Bool)
    (w : Fin (microBCtrl M + microBSym M) → Bool) :
    microRelAccept M isAcceptSym w =
      let c := decodeCtrlBits M.nPC M.nσ
        fun i ↦ w ⟨i.1, by dsimp only [microBCtrl] at i ⊢; omega⟩
      let top := decodeOptFinBits M.C
        fun i ↦ w ⟨microBCtrl M + i.1, by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
      match c.1, c.2, top with
      | none, some _, some sym => isAcceptSym sym
      | _, _, _ => false := rfl

def microAuxBound {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (isAcceptSym : Fin M.C → Bool) : ℕ :=
  let b1 := max (compileBoolRel (microRelInitCtrl M)).2 (compileBoolRel (microRelCtrl M)).2
  let b2 := max (compileBoolRel (microRelFixSym M none)).2
    (max (compileBoolRel (microRelWitnessCell M inR)).2
      (max (compileBoolRel (microRelWitnessBlank M)).2
        (compileBoolRel (microRelAccept M isAcceptSym)).2))
  let b3 := q7.sup fun k : Fin M.nK ↦ (compileBoolRel (microRelHead M k)).2
  let b4 := q7.sup fun c : Fin M.C ↦ (compileBoolRel (microRelFixSym M (some c))).2
  let b5 := q7.sup fun p : Fin M.nK × Bool × Bool ↦
    (compileBoolRel (microRelCell M p.1 p.2.1 p.2.2)).2
  max 1 (max b1 (max b2 (max b3 (max b4 b5))))

lemma compile_initCtrl_le {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) :
    (compileBoolRel (microRelInitCtrl M)).2 ≤ microAuxBound M inR acc :=
  le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))

lemma compile_ctrl_le {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) :
    (compileBoolRel (microRelCtrl M)).2 ≤ microAuxBound M inR acc :=
  le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))

lemma compile_fixNone_le {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) :
    (compileBoolRel (microRelFixSym M none)).2 ≤ microAuxBound M inR acc :=
  le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))

lemma compile_witnessCell_le {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) :
    (compileBoolRel (microRelWitnessCell M inR)).2 ≤ microAuxBound M inR acc :=
  le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))

lemma compile_witnessBlank_le {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) :
    (compileBoolRel (microRelWitnessBlank M)).2 ≤ microAuxBound M inR acc :=
  le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))

lemma compile_accept_le {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) :
    (compileBoolRel (microRelAccept M acc)).2 ≤ microAuxBound M inR acc :=
  le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))

lemma compile_head_le {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) (k : Fin M.nK) :
    (compileBoolRel (microRelHead M k)).2 ≤ microAuxBound M inR acc :=
  le_trans (qu (f := fun k' ↦ (compileBoolRel (microRelHead M k')).2)
    (zf k))
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _))))

lemma compile_fixSome_le {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) (c : Fin M.C) :
    (compileBoolRel (microRelFixSym M (some c))).2 ≤ microAuxBound M inR acc :=
  le_trans (qu (f := fun c' ↦ (compileBoolRel (microRelFixSym M (some c'))).2)
    (zf c))
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))

lemma compile_cell_le {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) (k : Fin M.nK) (z l : Bool) :
    (compileBoolRel (microRelCell M k z l)).2 ≤ microAuxBound M inR acc :=
  le_trans (qu
    (f := fun p : Fin M.nK × Bool × Bool ↦ (compileBoolRel (microRelCell M p.1 p.2.1 p.2.2)).2)
    (zf (k, z, l)))
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))

structure TableauParams (tm : FinTM2) where

  M : MicroCompiled tm

  inR : Bool → Fin M.C

  inR_injective : zu inR

  isAcceptSym : Fin M.C → Bool

  inSyms : List (Fin M.C)

  Q : ℕ

  T : ℕ

  S : ℕ

  hS : inSyms.length + Q + T + 1 ≤ S

namespace TableauParams

variable {tm : FinTM2} (P : TableauParams tm)

lemma S_pos : 0 < P.S := by have := P.hS; omega

def rowStride : ℕ := microBCtrl P.M + microBSym P.M + P.M.nK * P.S * microBSym P.M

lemma rowStride_def : P.rowStride = microBCtrl P.M + microBSym P.M + P.M.nK * P.S * microBSym P.M :=
  rfl

def numBaseVars : ℕ := (P.T + 1) * P.rowStride

lemma numBaseVars_def : P.numBaseVars = (P.T + 1) * P.rowStride := rfl

def ctrlVar (t b : ℕ) : ℕ := t * P.rowStride + b

lemma ctrlVar_def (t b : ℕ) : P.ctrlVar t b = t * P.rowStride + b := rfl

def headVar (t b : ℕ) : ℕ := t * P.rowStride + microBCtrl P.M + b

lemma headVar_def (t b : ℕ) : P.headVar t b = t * P.rowStride + microBCtrl P.M + b := rfl

def cellVar (t k j b : ℕ) : ℕ :=
  t * P.rowStride + microBCtrl P.M + microBSym P.M + (k * P.S + j) * microBSym P.M + b

lemma cellVar_def (t k j b : ℕ) :
    P.cellVar t k j b =
      t * P.rowStride + microBCtrl P.M + microBSym P.M + (k * P.S + j) * microBSym P.M + b := rfl

lemma ctrlVar_lt {t b : ℕ} (ht : t ≤ P.T) (hb : b < microBCtrl P.M) :
    P.ctrlVar t b < P.numBaseVars := by
  have h1 : microBCtrl P.M ≤ P.rowStride := by dsimp only [rowStride]; omega
  have h2 : t * P.rowStride + b < (t + 1) * P.rowStride := by rw [xw]; omega
  exact lt_of_lt_of_le h2 (x1 _ (jn ht))

lemma headVar_lt {t b : ℕ} (ht : t ≤ P.T) (hb : b < microBSym P.M) :
    P.headVar t b < P.numBaseVars := by
  have h1 : microBCtrl P.M + microBSym P.M ≤ P.rowStride := by dsimp only [rowStride]; omega
  have h2 : t * P.rowStride + microBCtrl P.M + b < (t + 1) * P.rowStride := by
    rw [xw]; omega
  exact lt_of_lt_of_le h2 (x1 _ (jn ht))

lemma cellVar_lt {t k j b : ℕ} (ht : t ≤ P.T) (hk : k < P.M.nK) (hj : j < P.S)
    (hb : b < microBSym P.M) : P.cellVar t k j b < P.numBaseVars := by
  have hkj : k * P.S + j < P.M.nK * P.S := by
    calc k * P.S + j < k * P.S + P.S := zn hj _
      _ = (k + 1) * P.S := by rw [qg]
      _ ≤ P.M.nK * P.S := x1 _ hk
  have hkjb : (k * P.S + j) * microBSym P.M + b < P.M.nK * P.S * microBSym P.M := by
    calc (k * P.S + j) * microBSym P.M + b
        < (k * P.S + j) * microBSym P.M + microBSym P.M := zn hb _
      _ = (k * P.S + j + 1) * microBSym P.M := by rw [qg]
      _ ≤ P.M.nK * P.S * microBSym P.M := x1 _ hkj
  have hrow : microBCtrl P.M + microBSym P.M + ((k * P.S + j) * microBSym P.M + b) <
      P.rowStride := by
    dsimp only [rowStride]; omega
  have h2 : P.cellVar t k j b < (t + 1) * P.rowStride := by
    dsimp only [cellVar]; rw [xw]; omega
  exact lt_of_lt_of_le h2 (x1 _ (jn ht))

def wiresCtrl (t : ℕ) (ht : t ≤ P.T) (i : Fin (microBCtrl P.M)) : Fin P.numBaseVars :=
  ⟨P.ctrlVar t i.1, P.ctrlVar_lt ht i.2⟩

@[simp]
lemma wiresCtrl_val (t : ℕ) (ht : t ≤ P.T) (i : Fin (microBCtrl P.M)) :
    (P.wiresCtrl t ht i).1 = P.ctrlVar t i.1 := rfl

def wiresHead (t : ℕ) (ht : t ≤ P.T) (i : Fin (microBSym P.M)) : Fin P.numBaseVars :=
  ⟨P.headVar t i.1, P.headVar_lt ht i.2⟩

@[simp]
lemma wiresHead_val (t : ℕ) (ht : t ≤ P.T) (i : Fin (microBSym P.M)) :
    (P.wiresHead t ht i).1 = P.headVar t i.1 := rfl

def wiresCell (t : ℕ) (ht : t ≤ P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S)
    (i : Fin (microBSym P.M)) : Fin P.numBaseVars :=
  ⟨P.cellVar t k.1 j i.1, P.cellVar_lt ht k.2 hj i.2⟩

lemma wiresCell_def (t : ℕ) (ht : t ≤ P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S)
    (i : Fin (microBSym P.M)) :
    P.wiresCell t ht k j hj i = ⟨P.cellVar t k.1 j i.1, P.cellVar_lt ht k.2 hj i.2⟩ := rfl

@[simp]
lemma wiresCell_val (t : ℕ) (ht : t ≤ P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S)
    (i : Fin (microBSym P.M)) :
    (P.wiresCell t ht k j hj i).1 = P.cellVar t k.1 j i.1 := rfl

def appendWires {m₁ m₂ N : ℕ} (u : Fin m₁ → Fin N) (v : Fin m₂ → Fin N)
    (i : Fin (m₁ + m₂)) : Fin N :=
  if h : i.1 < m₁ then u ⟨i.1, h⟩ else v ⟨i.1 - m₁, by omega⟩

lemma appendWires_def {m₁ m₂ N : ℕ} (u : Fin m₁ → Fin N) (v : Fin m₂ → Fin N)
    (i : Fin (m₁ + m₂)) :
    appendWires u v i = if h : i.1 < m₁ then u ⟨i.1, h⟩ else v ⟨i.1 - m₁, by omega⟩ := rfl

@[simp]
lemma appendWires_val {m₁ m₂ N : ℕ} (u : Fin m₁ → Fin N) (v : Fin m₂ → Fin N)
    (i : Fin (m₁ + m₂)) :
    (appendWires u v i).1 =
      if h : i.1 < m₁ then (u ⟨i.1, h⟩).1 else (v ⟨i.1 - m₁, by omega⟩).1 := by
  dsimp only [appendWires]; split_ifs <;> rfl

lemma comp_appendWires_left {α : Type*} {m₁ m₂ N : ℕ} (base : Fin N → α)
    (u : Fin m₁ → Fin N) (v : Fin m₂ → Fin N) (i : Fin m₁) :
    (base ∘ appendWires u v) ⟨i.1, lt_of_lt_of_le i.2 (zp _ _)⟩ = base (u i) := by
  simp [z4, appendWires, i.2]

lemma comp_appendWires_right {α : Type*} {m₁ m₂ N : ℕ} (base : Fin N → α)
    (u : Fin m₁ → Fin N) (v : Fin m₂ → Fin N) (i : Fin m₂) :
    (base ∘ appendWires u v) ⟨m₁ + i.1, zn i.2 _⟩ = base (v i) := by
  simp [z4, appendWires, show ¬ (m₁ + i.1 < m₁) by omega]

def wiresCtrlStep (t : ℕ) (ht : t < P.T) :
    Fin (2 * microBCtrl P.M + microBSym P.M) → Fin P.numBaseVars := fun i ↦
  if h1 : i.1 < microBCtrl P.M then P.wiresCtrl t (zc ht) ⟨i.1, h1⟩
  else if h2 : i.1 < microBCtrl P.M + microBSym P.M then
    P.wiresHead t (zc ht) ⟨i.1 - microBCtrl P.M, by omega⟩
  else P.wiresCtrl (t + 1) ht ⟨i.1 - (microBCtrl P.M + microBSym P.M), by omega⟩

lemma wiresCtrlStep_def (t : ℕ) (ht : t < P.T) (i : Fin (2 * microBCtrl P.M + microBSym P.M)) :
    P.wiresCtrlStep t ht i =
      if h1 : i.1 < microBCtrl P.M then P.wiresCtrl t (zc ht) ⟨i.1, h1⟩
      else if h2 : i.1 < microBCtrl P.M + microBSym P.M then
        P.wiresHead t (zc ht) ⟨i.1 - microBCtrl P.M, by omega⟩
      else P.wiresCtrl (t + 1) ht ⟨i.1 - (microBCtrl P.M + microBSym P.M), by omega⟩ := rfl

@[simp]
lemma wiresCtrlStep_val (t : ℕ) (ht : t < P.T) (i : Fin (2 * microBCtrl P.M + microBSym P.M)) :
    (P.wiresCtrlStep t ht i).1 =
      if i.1 < microBCtrl P.M then P.ctrlVar t i.1
      else if i.1 < microBCtrl P.M + microBSym P.M then P.headVar t (i.1 - microBCtrl P.M)
      else P.ctrlVar (t + 1) (i.1 - (microBCtrl P.M + microBSym P.M)) := by
  dsimp only [wiresCtrlStep, wiresCtrl, wiresHead]; split_ifs <;> rfl

def wiresHeadCheck (t : ℕ) (ht : t ≤ P.T) (k : Fin P.M.nK) :
    Fin (microBCtrl P.M + 2 * microBSym P.M) → Fin P.numBaseVars := fun i ↦
  if h1 : i.1 < microBCtrl P.M then P.wiresCtrl t ht ⟨i.1, h1⟩
  else if h2 : i.1 < microBCtrl P.M + microBSym P.M then
    P.wiresHead t ht ⟨i.1 - microBCtrl P.M, by omega⟩
  else P.wiresCell t ht k 0 P.S_pos ⟨i.1 - (microBCtrl P.M + microBSym P.M), by omega⟩

lemma wiresHeadCheck_def (t : ℕ) (ht : t ≤ P.T) (k : Fin P.M.nK)
    (i : Fin (microBCtrl P.M + 2 * microBSym P.M)) :
    P.wiresHeadCheck t ht k i =
      if h1 : i.1 < microBCtrl P.M then P.wiresCtrl t ht ⟨i.1, h1⟩
      else if h2 : i.1 < microBCtrl P.M + microBSym P.M then
        P.wiresHead t ht ⟨i.1 - microBCtrl P.M, by omega⟩
      else P.wiresCell t ht k 0 P.S_pos ⟨i.1 - (microBCtrl P.M + microBSym P.M), by omega⟩ := rfl

@[simp]
lemma wiresHeadCheck_val (t : ℕ) (ht : t ≤ P.T) (k : Fin P.M.nK)
    (i : Fin (microBCtrl P.M + 2 * microBSym P.M)) :
    (P.wiresHeadCheck t ht k i).1 =
      if i.1 < microBCtrl P.M then P.ctrlVar t i.1
      else if i.1 < microBCtrl P.M + microBSym P.M then P.headVar t (i.1 - microBCtrl P.M)
      else P.cellVar t k.1 0 (i.1 - (microBCtrl P.M + microBSym P.M)) := by
  dsimp only [wiresHeadCheck, wiresCtrl, wiresHead, wiresCell]; split_ifs <;> rfl

def wiresCellStep (t : ℕ) (ht : t < P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S) :
    Fin (microBCtrl P.M + 4 * microBSym P.M) → Fin P.numBaseVars := fun i ↦
  let ht0 := zc ht
  let jLeft := j - 1
  let jRight := if j + 1 < P.S then j + 1 else j
  have hjL : jLeft < P.S := by omega
  have hjR : jRight < P.S := by dsimp only [jRight]; split_ifs <;> omega
  if h0 : i.1 < microBCtrl P.M then P.wiresCtrl t ht0 ⟨i.1, h0⟩
  else if h1 : i.1 < microBCtrl P.M + microBSym P.M then
    P.wiresCell t ht0 k jLeft hjL ⟨i.1 - microBCtrl P.M, by omega⟩
  else if h2 : i.1 < microBCtrl P.M + 2 * microBSym P.M then
    P.wiresCell t ht0 k j hj ⟨i.1 - (microBCtrl P.M + microBSym P.M), by omega⟩
  else if h3 : i.1 < microBCtrl P.M + 3 * microBSym P.M then
    P.wiresCell t ht0 k jRight hjR ⟨i.1 - (microBCtrl P.M + 2 * microBSym P.M), by omega⟩
  else P.wiresCell (t + 1) ht k j hj ⟨i.1 - (microBCtrl P.M + 3 * microBSym P.M), by omega⟩

lemma wiresCellStep_def (t : ℕ) (ht : t < P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S)
    (i : Fin (microBCtrl P.M + 4 * microBSym P.M)) :
    P.wiresCellStep t ht k j hj i =
      let ht0 := zc ht
      let jLeft := j - 1
      let jRight := if j + 1 < P.S then j + 1 else j
      have hjL : jLeft < P.S := by omega
      have hjR : jRight < P.S := by dsimp only [jRight]; split_ifs <;> omega
      if h0 : i.1 < microBCtrl P.M then P.wiresCtrl t ht0 ⟨i.1, h0⟩
      else if h1 : i.1 < microBCtrl P.M + microBSym P.M then
        P.wiresCell t ht0 k jLeft hjL ⟨i.1 - microBCtrl P.M, by omega⟩
      else if h2 : i.1 < microBCtrl P.M + 2 * microBSym P.M then
        P.wiresCell t ht0 k j hj ⟨i.1 - (microBCtrl P.M + microBSym P.M), by omega⟩
      else if h3 : i.1 < microBCtrl P.M + 3 * microBSym P.M then
        P.wiresCell t ht0 k jRight hjR ⟨i.1 - (microBCtrl P.M + 2 * microBSym P.M), by omega⟩
      else P.wiresCell (t + 1) ht k j hj ⟨i.1 - (microBCtrl P.M + 3 * microBSym P.M), by omega⟩ :=
  rfl

@[simp]
lemma wiresCellStep_val (t : ℕ) (ht : t < P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S)
    (i : Fin (microBCtrl P.M + 4 * microBSym P.M)) :
    (P.wiresCellStep t ht k j hj i).1 =
      if i.1 < microBCtrl P.M then P.ctrlVar t i.1
      else if i.1 < microBCtrl P.M + microBSym P.M then
        P.cellVar t k.1 (j - 1) (i.1 - microBCtrl P.M)
      else if i.1 < microBCtrl P.M + 2 * microBSym P.M then
        P.cellVar t k.1 j (i.1 - (microBCtrl P.M + microBSym P.M))
      else if i.1 < microBCtrl P.M + 3 * microBSym P.M then
        P.cellVar t k.1 (if j + 1 < P.S then j + 1 else j)
          (i.1 - (microBCtrl P.M + 2 * microBSym P.M))
      else P.cellVar (t + 1) k.1 j (i.1 - (microBCtrl P.M + 3 * microBSym P.M)) := by
  dsimp only [wiresCellStep, wiresCtrl, wiresCell]; split_ifs <;> rfl

def initCellGadget (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S) : GSpec P.numBaseVars :=
  let w := P.wiresCell 0 (z5 _) k j hj
  if k = P.M.eK tm.k₀ then
    if hj_in : j < P.inSyms.length then
      ⟨microBSym P.M, microRelFixSym P.M (some (P.inSyms[j]'hj_in)), w⟩
    else if j < P.inSyms.length + P.Q then
      ⟨microBSym P.M, microRelWitnessCell P.M P.inR, w⟩
    else
      ⟨microBSym P.M, microRelFixSym P.M none, w⟩
  else
    ⟨microBSym P.M, microRelFixSym P.M none, w⟩

lemma initCellGadget_def (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S) :
    P.initCellGadget k j hj =
      let w := P.wiresCell 0 (z5 _) k j hj
      if k = P.M.eK tm.k₀ then
        if hj_in : j < P.inSyms.length then
          ⟨microBSym P.M, microRelFixSym P.M (some (P.inSyms[j]'hj_in)), w⟩
        else if j < P.inSyms.length + P.Q then
          ⟨microBSym P.M, microRelWitnessCell P.M P.inR, w⟩
        else
          ⟨microBSym P.M, microRelFixSym P.M none, w⟩
      else
        ⟨microBSym P.M, microRelFixSym P.M none, w⟩ := rfl

def witnessBlankGadget (r : ℕ) (hr : r + 1 < P.Q) : GSpec P.numBaseVars :=
  have hj0 : P.inSyms.length + r < P.S := by have := P.hS; omega
  have hj1 : P.inSyms.length + (r + 1) < P.S := by have := P.hS; omega
  ⟨microBSym P.M + microBSym P.M, microRelWitnessBlank P.M,
    appendWires (P.wiresCell 0 (z5 _) (P.M.eK tm.k₀) (P.inSyms.length + r) hj0)
      (P.wiresCell 0 (z5 _) (P.M.eK tm.k₀) (P.inSyms.length + (r + 1)) hj1)⟩

lemma witnessBlankGadget_def (r : ℕ) (hr : r + 1 < P.Q) :
    P.witnessBlankGadget r hr =
      ⟨microBSym P.M + microBSym P.M, microRelWitnessBlank P.M,
        appendWires (P.wiresCell 0 (z5 _) (P.M.eK tm.k₀) (P.inSyms.length + r)
          (by have := P.hS; omega))
          (P.wiresCell 0 (z5 _) (P.M.eK tm.k₀) (P.inSyms.length + (r + 1))
            (by have := P.hS; omega))⟩ := rfl

def stepGadgets (t : ℕ) (ht : t < P.T) : List (GSpec P.numBaseVars) :=
  (⟨2 * microBCtrl P.M + microBSym P.M, microRelCtrl P.M,
      P.wiresCtrlStep t ht⟩ : GSpec P.numBaseVars) ::
    ((z2 P.M.nK).map fun k ↦
      (⟨microBCtrl P.M + 2 * microBSym P.M, microRelHead P.M k,
        P.wiresHeadCheck t (zc ht) k⟩ : GSpec P.numBaseVars)) ++
    ((z2 P.M.nK).flatMap fun k ↦
      (z2 P.S).map fun j ↦
        (⟨microBCtrl P.M + 4 * microBSym P.M, microRelCell P.M k (j.1 == 0) (j.1 + 1 == P.S),
          P.wiresCellStep t ht k j.1 j.2⟩ : GSpec P.numBaseVars))

lemma stepGadgets_def (t : ℕ) (ht : t < P.T) :
    P.stepGadgets t ht =
      (⟨2 * microBCtrl P.M + microBSym P.M, microRelCtrl P.M,
          P.wiresCtrlStep t ht⟩ : GSpec P.numBaseVars) ::
        ((z2 P.M.nK).map fun k ↦
          (⟨microBCtrl P.M + 2 * microBSym P.M, microRelHead P.M k,
            P.wiresHeadCheck t (zc ht) k⟩ : GSpec P.numBaseVars)) ++
        ((z2 P.M.nK).flatMap fun k ↦
          (z2 P.S).map fun j ↦
            (⟨microBCtrl P.M + 4 * microBSym P.M, microRelCell P.M k (j.1 == 0) (j.1 + 1 == P.S),
              P.wiresCellStep t ht k j.1 j.2⟩ : GSpec P.numBaseVars)) := rfl

def tableauGadgets : List (GSpec P.numBaseVars) :=
  [⟨microBCtrl P.M, microRelInitCtrl P.M, P.wiresCtrl 0 (z5 _)⟩] ++
  ((z2 P.M.nK).flatMap fun k ↦
    (z2 P.S).map fun j ↦ P.initCellGadget k j.1 j.2) ++
  ((z2 (P.Q - 1)).pmap (fun r hr ↦ P.witnessBlankGadget r.1 hr)
    fun r _ ↦ by have := r.2; omega) ++
  ((z2 P.T).flatMap fun t ↦ P.stepGadgets t.1 t.2) ++
  [⟨microBCtrl P.M + microBSym P.M, microRelAccept P.M P.isAcceptSym,
    appendWires (P.wiresCtrl P.T le_rfl) (P.wiresCell P.T le_rfl (P.M.eK tm.k₁) 0 P.S_pos)⟩]

lemma tableauGadgets_def :
    P.tableauGadgets =
      [⟨microBCtrl P.M, microRelInitCtrl P.M, P.wiresCtrl 0 (z5 _)⟩] ++
      ((z2 P.M.nK).flatMap fun k ↦
        (z2 P.S).map fun j ↦ P.initCellGadget k j.1 j.2) ++
      ((z2 (P.Q - 1)).pmap (fun r hr ↦ P.witnessBlankGadget r.1 hr)
        fun r _ ↦ by have := r.2; omega) ++
      ((z2 P.T).flatMap fun t ↦ P.stepGadgets t.1 t.2) ++
      [⟨microBCtrl P.M + microBSym P.M, microRelAccept P.M P.isAcceptSym,
        appendWires (P.wiresCtrl P.T le_rfl)
          (P.wiresCell P.T le_rfl (P.M.eK tm.k₁) 0 P.S_pos)⟩] := rfl

theorem tableauGadgets_aux_le :
    ∀ g ∈ P.tableauGadgets,
      (compileBoolRel g.2.1).2 ≤ microAuxBound P.M P.inR P.isAcceptSym := by
  intro g hg
  simp only [tableauGadgets, xg, xu, xl,
    zs, true_and, xh, qj] at hg
  rcases hg with (((rfl | ⟨k, j, rfl⟩) | ⟨r, hr, rfl⟩) | ⟨t, hg⟩) | rfl
  · exact compile_initCtrl_le P.M P.inR P.isAcceptSym
  · dsimp only [initCellGadget]
    by_cases hk : k = P.M.eK tm.k₀
    · rw [if_pos hk]
      by_cases h1 : j.1 < P.inSyms.length
      · rw [dif_pos h1]; exact compile_fixSome_le P.M P.inR P.isAcceptSym _
      · rw [dif_neg h1]
        by_cases h2 : j.1 < P.inSyms.length + P.Q
        · rw [if_pos h2]; exact compile_witnessCell_le P.M P.inR P.isAcceptSym
        · rw [if_neg h2]; exact compile_fixNone_le P.M P.inR P.isAcceptSym
    · rw [if_neg hk]; exact compile_fixNone_le P.M P.inR P.isAcceptSym
  · exact compile_witnessBlank_le P.M P.inR P.isAcceptSym
  · simp only [stepGadgets, qb, xe, xg, xh,
      zs, true_and, xl] at hg
    rcases hg with rfl | ⟨k, rfl⟩ | ⟨k, j, rfl⟩
    · exact compile_ctrl_le P.M P.inR P.isAcceptSym
    · exact compile_head_le P.M P.inR P.isAcceptSym k
    · exact compile_cell_le P.M P.inR P.isAcceptSym k _ _
  · exact compile_accept_le P.M P.inR P.isAcceptSym

def tableauInstance : ThreeSATInstance :=
  instGadgetList (microAuxBound P.M P.inR P.isAcceptSym) P.tableauGadgets P.tableauGadgets_aux_le

lemma tableauInstance_def :
    P.tableauInstance =
      instGadgetList (microAuxBound P.M P.inR P.isAcceptSym) P.tableauGadgets
        P.tableauGadgets_aux_le := rfl

end TableauParams

end Computability

end

end PLM49

section PLM50

section

namespace Computability

open Turing

namespace TableauParams

variable {tm : FinTM2} (P : TableauParams tm)

lemma getElem?_microStepStk {K PC σ Sym : Type} [DecidableEq K]
    (prog : PC → MicroOp K PC σ Sym) (k : K) (opc : Option PC) (v : σ) (L : List Sym)
    {S : ℕ} (hL : L.length < S) (j : ℕ) (hj : j < S) :
    (microStepStk prog k opc v L)[j]? =
      match opc with
      | none => L[j]?
      | some pc =>
        match prog pc with
        | .push k' f _ =>
          if k' = k then (if j = 0 then some (f v) else L[j - 1]?) else L[j]?
        | .pop k' _ _ =>
          if k' = k then (if j + 1 = S then none else L[j + 1]?) else L[j]?
        | .peek _ _ _ | .load _ _ | .branch _ _ _ | .goto _ | .halt => L[j]? := by
  rw [microStepStk_def]
  cases opc with
  | none => rfl
  | some pc =>
    dsimp only
    cases prog pc with
    | push k' f _ =>
      by_cases hk : k' = k
      · subst hk; simp only [↓reduceIte]
        cases j with | zero => rfl | succ _ => simp
      · simp [hk]
    | pop k' _ _ =>
      by_cases hk : k' = k
      · subst hk; simp only [↓reduceIte]
        have htail : L.tail[j]? = L[j + 1]? := by cases L <;> simp
        rw [htail]
        by_cases hjS : j + 1 = S
        · rw [if_pos hjS]; exact q3 (by omega)
        · rw [if_neg hjS]
      · simp [hk]
    | peek _ _ _ | load _ _ | branch _ _ _ | goto _ | halt => rfl

lemma microRelWitnessBlank_comp_appendWires (base : Fin P.numBaseVars → Bool)
    (u v : Fin (microBSym P.M) → Fin P.numBaseVars) :
    microRelWitnessBlank P.M (base ∘ appendWires u v) =
      match decodeOptFinBits P.M.C (base ∘ u) with
      | none => decide (decodeOptFinBits P.M.C (base ∘ v) = none)
      | some _ => true := by
  have h0 : (fun i : Fin (microBSym P.M) ↦
      (base ∘ appendWires u v) ⟨i.1, lt_of_lt_of_le i.2 (zp _ _)⟩) = base ∘ u :=
    funext fun i ↦ comp_appendWires_left base u v i
  have h1 : (fun i : Fin (microBSym P.M) ↦
      (base ∘ appendWires u v) ⟨microBSym P.M + i.1, zn i.2 _⟩) = base ∘ v :=
    funext fun i ↦ comp_appendWires_right base u v i
  rw [microRelWitnessBlank_def, h0, h1]; simp only
  cases decodeOptFinBits P.M.C (base ∘ u) <;> rfl

lemma microRelAccept_comp_appendWires (base : Fin P.numBaseVars → Bool)
    (u : Fin (microBCtrl P.M) → Fin P.numBaseVars)
    (v : Fin (microBSym P.M) → Fin P.numBaseVars) :
    microRelAccept P.M P.isAcceptSym (base ∘ appendWires u v) =
      match (decodeCtrlBits P.M.nPC P.M.nσ (base ∘ u)).1,
            (decodeCtrlBits P.M.nPC P.M.nσ (base ∘ u)).2,
            decodeOptFinBits P.M.C (base ∘ v) with
      | none, some _, some sym => P.isAcceptSym sym
      | _, _, _ => false := by
  have h0 : (fun i : Fin (microBCtrl P.M) ↦
      (base ∘ appendWires u v) ⟨i.1, lt_of_lt_of_le i.2 (zp _ _)⟩) = base ∘ u :=
    funext fun i ↦ comp_appendWires_left base u v i
  have h1 : (fun i : Fin (microBSym P.M) ↦
      (base ∘ appendWires u v) ⟨microBCtrl P.M + i.1, zn i.2 _⟩) = base ∘ v :=
    funext fun i ↦ comp_appendWires_right base u v i
  rw [microRelAccept_def, h0, h1]; simp only
  rcases decodeCtrlBits P.M.nPC P.M.nσ (base ∘ u) with ⟨_ | _, _ | _⟩ <;>
    cases decodeOptFinBits P.M.C (base ∘ v) <;> rfl

lemma microRelCtrl_comp_wiresCtrlStep (base : Fin P.numBaseVars → Bool)
    (t : ℕ) (ht : t < P.T) :
    microRelCtrl P.M (base ∘ P.wiresCtrlStep t ht) =
      let c0 := decodeCtrlBits P.M.nPC P.M.nσ (base ∘ P.wiresCtrl t (zc ht))
      let hs := decodeOptFinBits P.M.C (base ∘ P.wiresHead t (zc ht))
      let c1 := decodeCtrlBits P.M.nPC P.M.nσ (base ∘ P.wiresCtrl (t + 1) ht)
      match c0.2, c1.2 with
      | some v0, some v1 =>
        let nxt := microStepCtrl P.M.prog c0.1 v0 hs
        decide (c1.1 = nxt.1 ∧ v1 = nxt.2)
      | _, _ => false := by
  have h0 : (fun i : Fin (microBCtrl P.M) ↦
      (base ∘ P.wiresCtrlStep t ht) ⟨i.1, by have := i.2; omega⟩) =
      base ∘ P.wiresCtrl t (zc ht) := by
    funext i; simp only [z4, wiresCtrlStep_def]; rw [dif_pos i.2]
  have h1 : (fun i : Fin (microBSym P.M) ↦
      (base ∘ P.wiresCtrlStep t ht) ⟨microBCtrl P.M + i.1, by have := i.2; omega⟩) =
      base ∘ P.wiresHead t (zc ht) := by
    funext i; simp only [z4, wiresCtrlStep_def]
    rw [dif_neg (by omega), dif_pos (by omega)]
    exact congrArg (base ∘ P.wiresHead t _) (Fin.ext (by simp))
  have h2 : (fun i : Fin (microBCtrl P.M) ↦
      (base ∘ P.wiresCtrlStep t ht)
        ⟨microBCtrl P.M + microBSym P.M + i.1, by have := i.2; omega⟩) =
      base ∘ P.wiresCtrl (t + 1) ht := by
    funext i; simp only [z4, wiresCtrlStep_def]
    rw [dif_neg (by omega), dif_neg (by omega)]
    exact congrArg (base ∘ P.wiresCtrl (t + 1) ht) (Fin.ext (by dsimp only; omega))
  rw [microRelCtrl_def, h0, h1, h2]; simp only
  rcases decodeCtrlBits P.M.nPC P.M.nσ (base ∘ P.wiresCtrl t (zc ht)) with ⟨_, _ | _⟩ <;>
    rcases decodeCtrlBits P.M.nPC P.M.nσ (base ∘ P.wiresCtrl (t + 1) ht) with ⟨_, _ | _⟩ <;> rfl

lemma microRelHead_comp_wiresHeadCheck (base : Fin P.numBaseVars → Bool)
    (t : ℕ) (ht : t ≤ P.T) (k : Fin P.M.nK) :
    microRelHead P.M k (base ∘ P.wiresHeadCheck t ht k) =
      let c0 := decodeCtrlBits P.M.nPC P.M.nσ (base ∘ P.wiresCtrl t ht)
      let hs := decodeOptFinBits P.M.C (base ∘ P.wiresHead t ht)
      let top := decodeOptFinBits P.M.C (base ∘ P.wiresCell t ht k 0 P.S_pos)
      match c0.1, c0.2 with
      | none, some _ => true
      | some pc, some _ =>
        match P.M.prog pc with
        | .peek k' _ _ | .pop k' _ _ => if k' = k then decide (hs = top) else true
        | _ => true
      | _, _ => false := by
  have h0 : (fun i : Fin (microBCtrl P.M) ↦
      (base ∘ P.wiresHeadCheck t ht k) ⟨i.1, by have := i.2; omega⟩) =
      base ∘ P.wiresCtrl t ht := by
    funext i; simp only [z4, wiresHeadCheck_def]; rw [dif_pos i.2]
  have h1 : (fun i : Fin (microBSym P.M) ↦
      (base ∘ P.wiresHeadCheck t ht k) ⟨microBCtrl P.M + i.1, by have := i.2; omega⟩) =
      base ∘ P.wiresHead t ht := by
    funext i; simp only [z4, wiresHeadCheck_def]
    rw [dif_neg (by omega), dif_pos (by omega)]
    exact congrArg (base ∘ P.wiresHead t ht) (Fin.ext (by simp))
  have h2 : (fun i : Fin (microBSym P.M) ↦
      (base ∘ P.wiresHeadCheck t ht k)
        ⟨microBCtrl P.M + microBSym P.M + i.1, by have := i.2; omega⟩) =
      base ∘ P.wiresCell t ht k 0 P.S_pos := by
    funext i; simp only [z4, wiresHeadCheck_def]
    rw [dif_neg (by omega), dif_neg (by omega)]
    exact congrArg (base ∘ P.wiresCell t ht k 0 P.S_pos) (Fin.ext (by dsimp only; omega))
  rw [microRelHead_def, h0, h1, h2]; simp only
  rcases decodeCtrlBits P.M.nPC P.M.nσ (base ∘ P.wiresCtrl t ht) with ⟨_ | pc, _ | _⟩
  · rfl
  · rfl
  · rfl
  · dsimp only; cases P.M.prog pc <;> rfl

lemma microRelCell_comp_wiresCellStep (base : Fin P.numBaseVars → Bool)
    (t : ℕ) (ht : t < P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S) :
    microRelCell P.M k (j == 0) (j + 1 == P.S) (base ∘ P.wiresCellStep t ht k j hj) =
      let c0 := decodeCtrlBits P.M.nPC P.M.nσ (base ∘ P.wiresCtrl t (zc ht))
      let left := decodeOptFinBits P.M.C
        (base ∘ P.wiresCell t (zc ht) k (j - 1) (by omega))
      let cur := decodeOptFinBits P.M.C (base ∘ P.wiresCell t (zc ht) k j hj)
      let right := decodeOptFinBits P.M.C
        (base ∘ P.wiresCell t (zc ht) k
          (if j + 1 < P.S then j + 1 else j) (by split_ifs <;> omega))
      let next := decodeOptFinBits P.M.C (base ∘ P.wiresCell (t + 1) ht k j hj)
      match c0.1, c0.2 with
      | none, some _ => decide (next = cur)
      | some pc, some v0 =>
        match P.M.prog pc with
        | .push k' f _ =>
          if k' = k then decide (next = if j == 0 then some (f v0) else left)
          else decide (next = cur)
        | .pop k' _ _ =>
          if k' = k then decide (next = if j + 1 == P.S then none else right)
          else decide (next = cur)
        | _ => decide (next = cur)
      | _, _ => false := by
  have h0 : (fun i : Fin (microBCtrl P.M) ↦
      (base ∘ P.wiresCellStep t ht k j hj) ⟨i.1, by have := i.2; omega⟩) =
      base ∘ P.wiresCtrl t (zc ht) := by
    funext i; simp only [z4, wiresCellStep_def]; rw [dif_pos i.2]
  have h1 : (fun i : Fin (microBSym P.M) ↦
      (base ∘ P.wiresCellStep t ht k j hj) ⟨microBCtrl P.M + i.1, by have := i.2; omega⟩) =
      base ∘ P.wiresCell t (zc ht) k (j - 1) (by omega) := by
    funext i; simp only [z4, wiresCellStep_def]
    rw [dif_neg (by omega), dif_pos (by omega)]
    exact congrArg (base ∘ P.wiresCell t _ k (j - 1) _) (Fin.ext (by simp))
  have h2 : (fun i : Fin (microBSym P.M) ↦
      (base ∘ P.wiresCellStep t ht k j hj)
        ⟨microBCtrl P.M + microBSym P.M + i.1, by have := i.2; omega⟩) =
      base ∘ P.wiresCell t (zc ht) k j hj := by
    funext i; simp only [z4, wiresCellStep_def]
    rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
    exact congrArg (base ∘ P.wiresCell t _ k j hj) (Fin.ext (by dsimp only; omega))
  have h3 : (fun i : Fin (microBSym P.M) ↦
      (base ∘ P.wiresCellStep t ht k j hj)
        ⟨microBCtrl P.M + 2 * microBSym P.M + i.1, by have := i.2; omega⟩) =
      base ∘ P.wiresCell t (zc ht) k (if j + 1 < P.S then j + 1 else j)
        (by split_ifs <;> omega) := by
    funext i; simp only [z4, wiresCellStep_def]
    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
      dif_pos (by omega)]
    exact congrArg (base ∘ P.wiresCell t _ k _ _) (Fin.ext (by dsimp only; omega))
  have h4 : (fun i : Fin (microBSym P.M) ↦
      (base ∘ P.wiresCellStep t ht k j hj)
        ⟨microBCtrl P.M + 3 * microBSym P.M + i.1, by have := i.2; omega⟩) =
      base ∘ P.wiresCell (t + 1) ht k j hj := by
    funext i; simp only [z4, wiresCellStep_def]
    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
      dif_neg (by omega)]
    exact congrArg (base ∘ P.wiresCell (t + 1) ht k j hj) (Fin.ext (by simp))
  rw [microRelCell_def, h0, h1, h2, h3, h4]; simp only
  rcases decodeCtrlBits P.M.nPC P.M.nσ (base ∘ P.wiresCtrl t (zc ht)) with ⟨_ | pc, _ | _⟩
  · rfl
  · rfl
  · rfl
  · dsimp only; cases P.M.prog pc <;> rfl

lemma filterMap_range_getElem?_of_mono {Q : ℕ} (f : ℕ → Option Bool)
    (hmono : ∀ r, r + 1 < Q → f r = none → f (r + 1) = none) :
    ∀ r < Q, ((z6 Q).filterMap f)[r]? = f r := by
  have hall_none : ∀ a b, a ≤ b → b < Q → f a = none → f b = none := by
    intro a b hab hb ha
    obtain ⟨d, rfl⟩ := k1 hab; clear hab
    induction d with
    | zero => exact ha
    | succ d ih => exact hmono (a + d) (by omega) (ih (by omega))
  have hflt_len : ∀ m, (∀ i < m, (f i).isSome = true) →
      ((z6 m).filterMap f).length = m := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m' ihm =>
      intro hm'
      rw [zy, xi]
      have hs' := hm' m' (qt m')
      rcases hfm' : f m' with _ | bm'
      · rw [hfm'] at hs'; cases hs'
      · simp [hfm', ihm (fun i hi ↦ hm' i (by omega))]
  have hflt_prefix : ∀ m ≤ Q, (∀ i < m, (f i).isSome = true) →
      ∀ r < m, ((z6 m).filterMap f)[r]? = f r := by
    intro m _ hall; induction m with
    | zero => intro r hr; omega
    | succ m ih =>
      intro r hr; rw [zy, xi]
      rcases hfm : f m with _ | bm
      · have hs := hall m (qt m); rw [hfm] at hs; cases hs
      · have hlen_m := hflt_len m (fun i hi ↦ hall i (by omega))
        simp only [q8 hfm, j1]
        by_cases hrm : r < m
        · rw [x7 (by omega)]
          exact ih (by omega) (fun i hi ↦ hall i (by omega)) r hrm
        · obtain rfl : r = m := by omega
          rw [zv (by omega), hlen_m, Nat.sub_self, hfm]; rfl
  by_cases hall : ∀ i < Q, (f i).isSome = true
  · exact hflt_prefix Q le_rfl hall
  · push Not at hall
    let p : ℕ → Prop := fun i ↦ i < Q ∧ f i = none
    have hex : ∃ i, p i := by
      rcases hall with ⟨i, hi, hns⟩
      rcases hfi : f i with _ | b
      · exact ⟨i, hi, hfi⟩
      · rw [hfi] at hns; exact (hns rfl).elim
    classical
    let m := Nat.find hex
    have hm_spec : m < Q ∧ f m = none := Nat.find_spec hex
    have hm_min : ∀ i < m, (f i).isSome = true := fun i hi ↦ by
      rcases hfi : f i with _ | _
      · exact (Nat.find_min hex hi ⟨lt_trans hi hm_spec.1, hfi⟩).elim
      · rfl
    have hpost_nil : ((z6 Q).drop m).filterMap f = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro x hx
      have hlt : x < Q := q1.mp (List.mem_of_mem_drop hx)
      by_cases hxm : m ≤ x
      · exact hall_none m x hxm hlt hm_spec.2
      · exfalso
        have hdrop : List.drop m (z6 Q) = (z6 (Q - m)).map (m + ·) := by
          have hsplit : z6 Q = z6 m ++ (z6 (Q - m)).map (m + ·) := by
            have h1 : m + (Q - m) = Q := by omega
            conv_lhs => rw [← h1]
            clear h1
            induction (Q - m) with
            | zero => simp
            | succ d ih =>
              rw [Nat.add_succ, zy, ih, zy,
                x3, List.map_singleton, ze]
          rw [hsplit, List.drop_left' (qr (n := m))]
        rw [hdrop] at hx
        rcases xh.mp hx with ⟨_, _, rfl⟩; omega
    have hw_split : (z6 Q).filterMap f = (z6 m).filterMap f := by
      rw [← List.take_append_drop m (z6 Q), xi, hpost_nil,
        zr, List.take_range, min_eq_left (by omega)]
    intro r hr; rw [hw_split]
    by_cases hrm : r < m
    · exact hflt_prefix m (by omega) hm_min r hrm
    · rw [hall_none m r (by omega) hr hm_spec.2]
      exact q3 ((ql _ _).trans (by simp; omega))

lemma tableau_sound_step (base : Fin P.numBaseVars → Bool)
    (t : ℕ) (ht0 : t < P.T)
    (h_step : ∀ g ∈ P.stepGadgets t ht0, g.2.1 (base ∘ g.2.2) = true)
    (cfg : MicroCfg (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C))
    (hlen_t : ∀ k : Fin P.M.nK, (cfg.2.2 k).length < P.S)
    (hctrl_t : decodeCtrlBits P.M.nPC P.M.nσ (base ∘ P.wiresCtrl t (zc ht0)) =
      (cfg.1, some cfg.2.1))
    (hcell_t : ∀ (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S),
      decodeOptFinBits P.M.C (base ∘ P.wiresCell t (zc ht0) k j hj) =
        (cfg.2.2 k)[j]?) :
    let cfg' := microStep P.M.prog cfg
    decodeCtrlBits P.M.nPC P.M.nσ (base ∘ P.wiresCtrl (t + 1) ht0) = (cfg'.1, some cfg'.2.1) ∧
    ∀ (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S),
      decodeOptFinBits P.M.C (base ∘ P.wiresCell (t + 1) ht0 k j hj) = (cfg'.2.2 k)[j]? := by
  let hs_t := decodeOptFinBits P.M.C (base ∘ P.wiresHead t (zc ht0))
  have hctrl_sat : microRelCtrl P.M (base ∘ P.wiresCtrlStep t ht0) = true :=
    h_step ⟨2 * microBCtrl P.M + microBSym P.M, microRelCtrl P.M, P.wiresCtrlStep t ht0⟩
      (by simp [stepGadgets_def])
  rw [P.microRelCtrl_comp_wiresCtrlStep base t ht0, hctrl_t] at hctrl_sat
  dsimp only at hctrl_sat
  have hctrl_eq : microStepCtrl P.M.prog cfg.1 cfg.2.1 hs_t =
      microStepCtrl P.M.prog cfg.1 cfg.2.1 (microReadHead P.M.prog cfg.1 cfg.2.2) := by
    rcases hcfg1 : cfg.1 with _ | pc
    · rfl
    · have hhead_pc : ∀ k : Fin P.M.nK,
          (match P.M.prog pc with
           | .peek k' _ _ | .pop k' _ _ => if k' = k then decide (hs_t = (cfg.2.2 k)[0]?) else true
           | _ => true) = true := fun k ↦ by
        have hhd := h_step
          ⟨microBCtrl P.M + 2 * microBSym P.M, microRelHead P.M k,
            P.wiresHeadCheck t (zc ht0) k⟩
          (by simp only [stepGadgets_def, qb, xe, xg,
                xh, zs, true_and]; exact Or.inr (Or.inl ⟨k, rfl⟩))
        dsimp only at hhd
        rw [P.microRelHead_comp_wiresHeadCheck base t (zc ht0) k,
          hctrl_t, hcfg1, hcell_t k 0 P.S_pos] at hhd
        exact hhd
      rw [microStepCtrl_def, microStepCtrl_def, microReadHead_def]; dsimp only
      rcases hprog : P.M.prog pc with
        ⟨k, _, _⟩ | ⟨k, _, _⟩ | ⟨k, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_⟩ | _
      · rfl
      · have hhd := hhead_pc k; rw [hprog] at hhd; dsimp only at hhd ⊢
        rw [if_pos rfl] at hhd; rw [of_decide_eq_true hhd, xy]
      · have hhd := hhead_pc k; rw [hprog] at hhd; dsimp only at hhd ⊢
        rw [if_pos rfl] at hhd; rw [of_decide_eq_true hhd, xy]
      · rfl
      · rfl
      · rfl
      · rfl
  refine ⟨?_, fun k j hj ↦ ?_⟩
  · rcases hc1 : decodeCtrlBits P.M.nPC P.M.nσ (base ∘ P.wiresCtrl (t + 1) ht0) with ⟨opc1, _ | v1⟩
    · rw [hc1] at hctrl_sat; cases hctrl_sat
    · rw [hc1] at hctrl_sat; dsimp only at hctrl_sat
      rcases of_decide_eq_true hctrl_sat with ⟨hopc1, hv1⟩
      rw [hctrl_eq] at hopc1 hv1
      rw [microStep_def, hopc1, hv1]
  · have hcs := h_step
      ⟨microBCtrl P.M + 4 * microBSym P.M, microRelCell P.M k (j == 0) (j + 1 == P.S),
        P.wiresCellStep t ht0 k j hj⟩
      (by simp only [stepGadgets_def, qb, xe, xg,
            xl, zs, true_and, xh]
          exact Or.inr (Or.inr ⟨k, ⟨j, hj⟩, rfl⟩))
    dsimp only at hcs
    rw [P.microRelCell_comp_wiresCellStep base t ht0 k j hj, hctrl_t] at hcs
    dsimp only at hcs
    rw [microStep_def]; dsimp only
    rw [getElem?_microStepStk P.M.prog k cfg.1 cfg.2.1 (cfg.2.2 k) (hlen_t k) j hj]
    rcases hcfg1 : cfg.1 with _ | pc
    · rw [hcfg1] at hcs; dsimp only at hcs ⊢; exact (of_decide_eq_true hcs).trans (hcell_t k j hj)
    · rw [hcfg1] at hcs; dsimp only at hcs ⊢
      rcases hprog : P.M.prog pc with
        ⟨k', f, _⟩ | ⟨_, _, _⟩ | ⟨k', _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_⟩ | _
      · rw [hprog] at hcs; dsimp only at hcs ⊢
        by_cases hk' : k' = k
        · rw [if_pos hk'] at hcs ⊢
          have hnx := of_decide_eq_true hcs
          by_cases hj0 : j = 0
          · simpa [hj0] using hnx
          · have hnx' : decodeOptFinBits P.M.C (base ∘ P.wiresCell (t + 1) ht0 k j hj) =
                decodeOptFinBits P.M.C
                  (base ∘ P.wiresCell t (zc ht0) k (j - 1) (by omega)) := by
              simpa [hj0] using hnx
            simpa [hj0] using hnx'.trans (hcell_t k (j - 1) (by omega))
        · rw [if_neg hk'] at hcs ⊢; exact (of_decide_eq_true hcs).trans (hcell_t k j hj)
      · rw [hprog] at hcs; dsimp only at hcs ⊢; exact (of_decide_eq_true hcs).trans (hcell_t k j hj)
      · rw [hprog] at hcs; dsimp only at hcs ⊢
        by_cases hk' : k' = k
        · rw [if_pos hk'] at hcs ⊢
          have hnx := of_decide_eq_true hcs
          by_cases hjS : j + 1 = P.S
          · simpa [hjS] using hnx
          · have hjlt : j + 1 < P.S := by omega
            have hnx' : decodeOptFinBits P.M.C (base ∘ P.wiresCell (t + 1) ht0 k j hj) =
                decodeOptFinBits P.M.C (base ∘ P.wiresCell t (zc ht0) k
                  (if j + 1 < P.S then j + 1 else j) (by rw [if_pos hjlt]; exact hjlt)) := by
              simpa [hjS] using hnx
            simpa [hjS] using hnx'.trans ((hcell_t k (if j + 1 < P.S then j + 1 else j)
              (by rw [if_pos hjlt]; exact hjlt)).trans (by simp [hjlt]))
        · rw [if_neg hk'] at hcs ⊢; exact (of_decide_eq_true hcs).trans (hcell_t k j hj)
      · rw [hprog] at hcs; dsimp only at hcs ⊢; exact (of_decide_eq_true hcs).trans (hcell_t k j hj)
      · rw [hprog] at hcs; dsimp only at hcs ⊢; exact (of_decide_eq_true hcs).trans (hcell_t k j hj)
      · rw [hprog] at hcs; dsimp only at hcs ⊢; exact (of_decide_eq_true hcs).trans (hcell_t k j hj)
      · rw [hprog] at hcs; dsimp only at hcs ⊢; exact (of_decide_eq_true hcs).trans (hcell_t k j hj)

lemma tableau_sound_of_base (base : Fin P.numBaseVars → Bool)
    (hg_mem : ∀ g ∈ P.tableauGadgets, g.2.1 (base ∘ g.2.2) = true) :
    ∃ w : List Bool, w.length ≤ P.Q ∧
      let initCfg : MicroCfg (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C) :=
        (some P.M.pcMain, P.M.vInit,
          fun k ↦ if k = P.M.eK tm.k₀ then P.inSyms ++ w.map P.inR else [])
      let res := (microStep P.M.prog)^[P.T] initCfg
      res.1 = none ∧ ∃ sym, (res.2.2 (P.M.eK tm.k₁)).head? = some sym ∧
        P.isAcceptSym sym = true := by
  have h_initCtrl : microRelInitCtrl P.M (base ∘ P.wiresCtrl 0 (z5 _)) = true :=
    hg_mem ⟨microBCtrl P.M, microRelInitCtrl P.M, P.wiresCtrl 0 (z5 _)⟩
      (by simp [tableauGadgets_def])
  have h_initCell : ∀ (k : Fin P.M.nK) (j : Fin P.S),
      (P.initCellGadget k j.1 j.2).2.1 (base ∘ (P.initCellGadget k j.1 j.2).2.2) = true :=
    fun k j ↦ hg_mem _ (by
      simp only [tableauGadgets_def, xg, xl, zs,
        true_and, xh]
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨k, j, rfl⟩))))
  have h_wblank : ∀ (r : ℕ) (hr : r + 1 < P.Q),
      (P.witnessBlankGadget r hr).2.1 (base ∘ (P.witnessBlankGadget r hr).2.2) = true :=
    fun r hr ↦ hg_mem _ (by
      have hrm : (⟨r, by omega⟩ : Fin (P.Q - 1)) ∈ z2 (P.Q - 1) := zs _
      simp only [tableauGadgets_def, xg, qj]
      exact Or.inl (Or.inl (Or.inr ⟨⟨r, by omega⟩, hrm, rfl⟩)))
  have h_step : ∀ (t : Fin P.T) (g : GSpec P.numBaseVars), g ∈ P.stepGadgets t.1 t.2 →
      g.2.1 (base ∘ g.2.2) = true := fun t g hg ↦
    hg_mem _ (by
      simp only [tableauGadgets_def, xg, xl, zs, true_and]
      exact Or.inl (Or.inr ⟨t, hg⟩))
  have h_acc : microRelAccept P.M P.isAcceptSym
      (base ∘ appendWires (P.wiresCtrl P.T le_rfl)
        (P.wiresCell P.T le_rfl (P.M.eK tm.k₁) 0 P.S_pos)) = true :=
    hg_mem ⟨microBCtrl P.M + microBSym P.M, microRelAccept P.M P.isAcceptSym,
      appendWires (P.wiresCtrl P.T le_rfl) (P.wiresCell P.T le_rfl (P.M.eK tm.k₁) 0 P.S_pos)⟩
      (by simp [tableauGadgets_def])
  let witOpt (r : ℕ) : Option Bool :=
    if hr : r < P.Q then
      match decodeOptFinBits P.M.C
          (base ∘ P.wiresCell 0 (z5 _) (P.M.eK tm.k₀) (P.inSyms.length + r)
            (by have := P.hS; omega)) with
      | none => none
      | some c => some (decide (c = P.inR true))
    else none
  let w : List Bool := (z6 P.Q).filterMap witOpt
  have hw_len : w.length ≤ P.Q := (ql _ _).trans (by simp)
  have hwit_mono : ∀ r, r + 1 < P.Q → witOpt r = none → witOpt (r + 1) = none := by
    intro r hr h0
    have hwb := h_wblank r hr
    rw [witnessBlankGadget_def] at hwb; dsimp only at hwb
    rw [P.microRelWitnessBlank_comp_appendWires] at hwb
    dsimp only [witOpt] at h0 ⊢
    rw [dif_pos (by omega : r < P.Q)] at h0
    rw [dif_pos hr]
    rcases hcell0 : decodeOptFinBits P.M.C
        (base ∘ P.wiresCell 0 (z5 _) (P.M.eK tm.k₀) (P.inSyms.length + r)
          (by have := P.hS; omega)) with _ | _
    · rw [hcell0] at hwb
      rw [of_decide_eq_true hwb]
    · rw [hcell0] at h0; cases h0
  have hwit_cell : ∀ (r : ℕ) (hr : r < P.Q) (hj : P.inSyms.length + r < P.S),
      (w.map P.inR)[r]? =
        decodeOptFinBits P.M.C (base ∘ P.wiresCell 0 (z5 _) (P.M.eK tm.k₀)
          (P.inSyms.length + r) hj) := by
    intro r hr hj
    rw [jm, filterMap_range_getElem?_of_mono witOpt hwit_mono r hr]
    have hwc := h_initCell (P.M.eK tm.k₀) ⟨P.inSyms.length + r, hj⟩
    rw [initCellGadget_def] at hwc; dsimp only at hwc
    rw [if_pos rfl, dif_neg (by omega), if_pos (by omega)] at hwc
    dsimp only at hwc; rw [microRelWitnessCell_def] at hwc
    dsimp only [witOpt]; rw [dif_pos hr]
    rcases hcell : decodeOptFinBits P.M.C
        (base ∘ P.wiresCell 0 (z5 _) (P.M.eK tm.k₀) (P.inSyms.length + r) hj) with _ | c
    · rfl
    · rw [hcell] at hwc
      rcases of_decide_eq_true hwc with rfl | rfl
      · simp [P.inR_injective.ne Bool.false_ne_true]
      · simp
  let initCfg : MicroCfg (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C) :=
    (some P.M.pcMain, P.M.vInit,
      fun k ↦ if k = P.M.eK tm.k₀ then P.inSyms ++ w.map P.inR else [])
  have hsim : ∀ (t : ℕ) (ht : t ≤ P.T),
      let cfg := (microStep P.M.prog)^[t] initCfg
      decodeCtrlBits P.M.nPC P.M.nσ (base ∘ P.wiresCtrl t ht) = (cfg.1, some cfg.2.1) ∧
      ∀ (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S),
        decodeOptFinBits P.M.C (base ∘ P.wiresCell t ht k j hj) = (cfg.2.2 k)[j]? := by
    intro t; induction t with
    | zero =>
      intro ht0
      rw [microRelInitCtrl_def] at h_initCtrl
      refine ⟨of_decide_eq_true h_initCtrl, fun k j hj ↦ ?_⟩
      have hic := h_initCell k ⟨j, hj⟩
      rw [initCellGadget_def] at hic; dsimp only [initCfg, Function.iterate_zero_apply] at hic ⊢
      by_cases hk : k = P.M.eK tm.k₀
      · subst hk
        rw [if_pos rfl] at hic ⊢
        by_cases h1 : j < P.inSyms.length
        · rw [dif_pos h1] at hic; dsimp only at hic; rw [microRelFixSym_def] at hic
          rw [x7 h1, zj h1]
          exact of_decide_eq_true hic
        · rw [dif_neg h1] at hic
          by_cases h2 : j < P.inSyms.length + P.Q
          · rw [zv (by omega)]
            have hr : j - P.inSyms.length < P.Q := by omega
            have hjeq : P.inSyms.length + (j - P.inSyms.length) = j := by omega
            have hw' := hwit_cell (j - P.inSyms.length) hr (by omega)
            have hwires : P.wiresCell 0 (z5 P.T) (P.M.eK tm.k₀)
                (P.inSyms.length + (j - P.inSyms.length)) (by omega) =
                P.wiresCell 0 ht0 (P.M.eK tm.k₀) j hj := by
              funext i; exact Fin.ext (by simp [wiresCell_def, hjeq])
            rw [hwires] at hw'
            exact hw'.symm
          · rw [if_neg h2] at hic; dsimp only at hic; rw [microRelFixSym_def] at hic
            rw [q3 (by simp; omega)]
            exact of_decide_eq_true hic
      · rw [if_neg hk] at hic ⊢; dsimp only at hic; rw [microRelFixSym_def] at hic
        simp only [List.getElem?_nil]
        exact of_decide_eq_true hic
    | succ t ih =>
      intro ht
      obtain ⟨hctrl_t, hcell_t⟩ := ih (zc ht)
      have hlen_t : ∀ k : Fin P.M.nK, (((microStep P.M.prog)^[t] initCfg).2.2 k).length < P.S :=
        fun k ↦ by
          have h1 := length_iterate_microStep_le P.M.prog initCfg t k
          have h0 : (initCfg.2.2 k).length ≤ P.inSyms.length + P.Q := by
            dsimp only [initCfg]; split_ifs <;> simp; omega
          have := P.hS; omega
      simpa only [qd] using
        P.tableau_sound_step base t ht (h_step ⟨t, ht⟩)
          ((microStep P.M.prog)^[t] initCfg) hlen_t hctrl_t hcell_t
  obtain ⟨hctrl_T, hcell_T⟩ := hsim P.T le_rfl
  refine ⟨w, hw_len, ?_⟩
  rw [P.microRelAccept_comp_appendWires, hctrl_T, hcell_T (P.M.eK tm.k₁) 0 P.S_pos] at h_acc
  dsimp only at h_acc ⊢
  rcases hres1 : ((microStep P.M.prog)^[P.T] initCfg).1 with _ | _
  · rw [hres1] at h_acc
    rcases hhd : (((microStep P.M.prog)^[P.T] initCfg).2.2 (P.M.eK tm.k₁))[0]? with _ | sym
    · rw [hhd] at h_acc; cases h_acc
    · rw [hhd] at h_acc
      exact ⟨rfl, sym, by rwa [xy], h_acc⟩
  · rw [hres1] at h_acc; cases h_acc

def canonicalBaseNat
    (cfgAt : ℕ → MicroCfg (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C))
    (u : ℕ) : Bool :=
  let t := u / P.rowStride
  let r := u % P.rowStride
  let cfg := cfgAt t
  if hr1 : r < microBCtrl P.M then
    encodeCtrlBits P.M.nPC P.M.nσ cfg.1 cfg.2.1 ⟨r, hr1⟩
  else if hr2 : r < microBCtrl P.M + microBSym P.M then
    encodeOptFinBits P.M.C (microReadHead P.M.prog cfg.1 cfg.2.2)
      ⟨r - microBCtrl P.M, by rw [microBSym_def] at hr2; omega⟩
  else
    let rem := r - (microBCtrl P.M + microBSym P.M)
    let kj := rem / microBSym P.M
    let b := rem % microBSym P.M
    let k := kj / P.S
    let j := kj % P.S
    if hk : k < P.M.nK then
      encodeOptFinBits P.M.C ((cfg.2.2 ⟨k, hk⟩)[j]?) ⟨b, jw _ (bitWidth_pos _)⟩
    else false

def canonicalBase
    (cfgAt : ℕ → MicroCfg (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C))
    (u : Fin P.numBaseVars) : Bool :=
  P.canonicalBaseNat cfgAt u.1

lemma rowStride_pos : 0 < P.rowStride := by
  have := bitWidth_pos (P.M.C + 1)
  rw [rowStride_def, microBSym_def]
  omega

lemma canonicalBase_wiresCtrl
    (cfgAt : ℕ → MicroCfg (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C))
    (t : ℕ) (ht : t ≤ P.T) :
    P.canonicalBase cfgAt ∘ P.wiresCtrl t ht =
      encodeCtrlBits P.M.nPC P.M.nσ (cfgAt t).1 (cfgAt t).2.1 := by
  funext i
  have hi_rs : i.1 < P.rowStride := by have := i.2; rw [rowStride_def]; omega
  change P.canonicalBaseNat cfgAt (t * P.rowStride + i.1) = _
  dsimp only [canonicalBaseNat]
  have hdiv : (t * P.rowStride + i.1) / P.rowStride = t := by
    rw [xo, qn P.rowStride_pos, qa hi_rs, qc]
  have hmod : (t * P.rowStride + i.1) % P.rowStride = i.1 := by
    rw [xo, qm, xq hi_rs]
  simp only [hdiv, hmod, i.2, ↓reduceDIte]

lemma canonicalBase_wiresHead
    (cfgAt : ℕ → MicroCfg (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C))
    (t : ℕ) (ht : t ≤ P.T) :
    P.canonicalBase cfgAt ∘ P.wiresHead t ht =
      encodeOptFinBits P.M.C (microReadHead P.M.prog (cfgAt t).1 (cfgAt t).2.2) := by
  funext i
  have hi_rs : microBCtrl P.M + i.1 < P.rowStride := by have := i.2; rw [rowStride_def]; omega
  change P.canonicalBaseNat cfgAt (t * P.rowStride + microBCtrl P.M + i.1) = _
  dsimp only [canonicalBaseNat]
  have hdiv : (t * P.rowStride + microBCtrl P.M + i.1) / P.rowStride = t := by
    rw [Nat.add_assoc, xo, qn P.rowStride_pos, qa hi_rs,
      qc]
  have hmod : (t * P.rowStride + microBCtrl P.M + i.1) % P.rowStride = microBCtrl P.M + i.1 := by
    rw [Nat.add_assoc, xo, qm, xq hi_rs]
  simp only [hdiv, hmod, show ¬ (microBCtrl P.M + i.1 < microBCtrl P.M) by omega,
    zn i.2 (microBCtrl P.M), ↓reduceDIte]
  exact congrArg (encodeOptFinBits P.M.C _) (Fin.ext (by simp))

lemma canonicalBase_wiresCell
    (cfgAt : ℕ → MicroCfg (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C))
    (t : ℕ) (ht : t ≤ P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S) :
    P.canonicalBase cfgAt ∘ P.wiresCell t ht k j hj =
      encodeOptFinBits P.M.C (((cfgAt t).2.2 k)[j]?) := by
  funext i
  have hkj : k.1 * P.S + j < P.M.nK * P.S := by
    calc k.1 * P.S + j < k.1 * P.S + P.S := zn hj _
      _ = (k.1 + 1) * P.S := by rw [qg]
      _ ≤ P.M.nK * P.S := x1 _ k.2
  have hkjb : (k.1 * P.S + j) * microBSym P.M + i.1 < P.M.nK * P.S * microBSym P.M := by
    calc (k.1 * P.S + j) * microBSym P.M + i.1
        < (k.1 * P.S + j) * microBSym P.M + microBSym P.M := zn i.2 _
      _ = (k.1 * P.S + j + 1) * microBSym P.M := by rw [qg]
      _ ≤ P.M.nK * P.S * microBSym P.M := x1 _ hkj
  let off := microBCtrl P.M + microBSym P.M + ((k.1 * P.S + j) * microBSym P.M + i.1)
  have hoff_rs : off < P.rowStride := by dsimp only [off]; rw [rowStride_def]; omega
  change P.canonicalBaseNat cfgAt
    (t * P.rowStride + microBCtrl P.M + microBSym P.M + (k.1 * P.S + j) * microBSym P.M + i.1) = _
  have hval : t * P.rowStride + microBCtrl P.M + microBSym P.M +
      (k.1 * P.S + j) * microBSym P.M + i.1 = t * P.rowStride + off := by dsimp only [off]; omega
  rw [hval]
  dsimp only [canonicalBaseNat]
  have hdiv : (t * P.rowStride + off) / P.rowStride = t := by
    rw [xo, qn P.rowStride_pos, qa hoff_rs, qc]
  have hmod : (t * P.rowStride + off) % P.rowStride = off := by
    rw [xo, qm, xq hoff_rs]
  have hrem : off - (microBCtrl P.M + microBSym P.M) = (k.1 * P.S + j) * microBSym P.M + i.1 := by
    dsimp only [off]; omega
  have hbSym_pos : 0 < microBSym P.M := bitWidth_pos _
  have hdiv1 : ((k.1 * P.S + j) * microBSym P.M + i.1) / microBSym P.M = k.1 * P.S + j := by
    rw [xo _ (microBSym P.M), qn hbSym_pos, qa i.2,
      qc]
  have hmod1 : ((k.1 * P.S + j) * microBSym P.M + i.1) % microBSym P.M = i.1 := by
    rw [xo _ (microBSym P.M), qm, xq i.2]
  have hdiv2 : (k.1 * P.S + j) / P.S = k.1 := by
    rw [xo k.1 P.S, qn P.S_pos, qa hj, qc]
  have hmod2 : (k.1 * P.S + j) % P.S = j := by
    rw [xo k.1 P.S, qm, xq hj]
  have hk_eq : (⟨k.1, k.2⟩ : Fin P.M.nK) = k := Fin.ext rfl
  simp only [hdiv, hmod, show ¬ (off < microBCtrl P.M) by dsimp only [off]; omega,
    show ¬ (off < microBCtrl P.M + microBSym P.M) by dsimp only [off]; omega, ↓reduceDIte,
    hrem, hdiv1, hmod1, hdiv2, hmod2, k.2, hk_eq]

lemma tableau_complete_step (w : List Bool) (hw_len : w.length ≤ P.Q)
    (t : Fin P.T) (g : GSpec P.numBaseVars) (hg : g ∈ P.stepGadgets t.1 t.2) :
    let initCfg : MicroCfg (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C) :=
      (some P.M.pcMain, P.M.vInit,
        fun k ↦ if k = P.M.eK tm.k₀ then P.inSyms ++ w.map P.inR else [])
    let cfgAt := fun s ↦ (microStep P.M.prog)^[s] initCfg
    g.2.1 (P.canonicalBase cfgAt ∘ g.2.2) = true := by
  intro initCfg cfgAt
  simp only [stepGadgets_def, qb, xe, xg, xh,
    zs, true_and, xl] at hg
  rcases hg with rfl | ⟨k, rfl⟩ | ⟨k, j, rfl⟩
  · dsimp only
    rw [P.microRelCtrl_comp_wiresCtrlStep, P.canonicalBase_wiresCtrl, P.canonicalBase_wiresHead,
      P.canonicalBase_wiresCtrl, decodeCtrlBits_encodeCtrlBits, decodeOptFinBits_encodeOptFinBits,
      decodeCtrlBits_encodeCtrlBits]
    have hstep : cfgAt (t.1 + 1) = microStep P.M.prog (cfgAt t.1) :=
      qd _ t.1 initCfg
    rw [hstep, microStep_def]; simp
  · dsimp only
    rw [P.microRelHead_comp_wiresHeadCheck, P.canonicalBase_wiresCtrl, P.canonicalBase_wiresHead,
      P.canonicalBase_wiresCell, decodeCtrlBits_encodeCtrlBits, decodeOptFinBits_encodeOptFinBits,
      decodeOptFinBits_encodeOptFinBits, microReadHead_def]
    rcases hpc : (cfgAt t.1).1 with _ | pc
    · rfl
    · dsimp only
      rcases P.M.prog pc with ⟨k', _, _⟩ | ⟨k', _, _⟩ | ⟨k', _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_⟩ | _
      · rfl
      · by_cases hk' : k' = k <;> simp [hk', xy]
      · by_cases hk' : k' = k <;> simp [hk', xy]
      · rfl
      · rfl
      · rfl
      · rfl
  · dsimp only
    rw [P.microRelCell_comp_wiresCellStep, P.canonicalBase_wiresCtrl, P.canonicalBase_wiresCell,
      P.canonicalBase_wiresCell, P.canonicalBase_wiresCell, P.canonicalBase_wiresCell,
      decodeCtrlBits_encodeCtrlBits, decodeOptFinBits_encodeOptFinBits,
      decodeOptFinBits_encodeOptFinBits, decodeOptFinBits_encodeOptFinBits,
      decodeOptFinBits_encodeOptFinBits]
    have hlen_t : ((cfgAt t.1).2.2 k).length < P.S := by
      dsimp only [cfgAt]
      have h1 := length_iterate_microStep_le P.M.prog initCfg t.1 k
      have h0 : (initCfg.2.2 k).length ≤ P.inSyms.length + P.Q := by
        dsimp only [initCfg]; split_ifs <;> simp; omega
      have := P.hS; have := t.2; omega
    have hstep : (cfgAt (t.1 + 1)).2.2 k =
        microStepStk P.M.prog k (cfgAt t.1).1 (cfgAt t.1).2.1 ((cfgAt t.1).2.2 k) := by
      dsimp only [cfgAt]
      rw [qd, microStep_def]
    rw [hstep, getElem?_microStepStk P.M.prog k (cfgAt t.1).1 (cfgAt t.1).2.1
      ((cfgAt t.1).2.2 k) hlen_t j.1 j.2]
    rcases hpc : (cfgAt t.1).1 with _ | pc
    · simp
    · dsimp only
      rcases P.M.prog pc with ⟨k', _, _⟩ | ⟨_, _, _⟩ | ⟨k', _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_⟩ | _
      · by_cases hk' : k' = k <;> by_cases hj0 : j.1 = 0 <;> simp [hk', hj0]
      · simp
      · by_cases hk' : k' = k
        · by_cases hjS : j.1 + 1 = P.S
          · simp [hk', hjS]
          · have hjlt : j.1 + 1 < P.S := by omega
            simp [hk', hjS, hjlt]
        · simp [hk']
      · simp
      · simp
      · simp
      · simp

theorem tableauInstance_isSatisfiable_iff :
    P.tableauInstance.IsSatisfiable ↔
      ∃ w : List Bool, w.length ≤ P.Q ∧
        let initCfg : MicroCfg (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C) :=
          (some P.M.pcMain, P.M.vInit,
            fun k ↦ if k = P.M.eK tm.k₀ then P.inSyms ++ w.map P.inR else [])
        let res := (microStep P.M.prog)^[P.T] initCfg
        res.1 = none ∧ ∃ sym, (res.2.2 (P.M.eK tm.k₁)).head? = some sym ∧
          P.isAcceptSym sym = true := by
  rw [tableauInstance_def, instGadgetList_isSatisfiable_iff]
  refine ⟨fun ⟨base, hbase⟩ ↦ P.tableau_sound_of_base base hbase, ?_⟩
  rintro ⟨w, hw_len, hpc_T, sym, hhead_T, hacc_sym⟩
  let initCfg : MicroCfg (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C) :=
    (some P.M.pcMain, P.M.vInit,
      fun k ↦ if k = P.M.eK tm.k₀ then P.inSyms ++ w.map P.inR else [])
  let cfgAt (t : ℕ) := (microStep P.M.prog)^[t] initCfg
  refine ⟨P.canonicalBase cfgAt, fun g hg ↦ ?_⟩
  simp only [tableauGadgets_def, xg, xu, xl,
    zs, true_and, xh, qj] at hg
  rcases hg with (((rfl | ⟨k, j, rfl⟩) | ⟨r, hr, rfl⟩) | ⟨t, hg⟩) | rfl
  · dsimp only; rw [microRelInitCtrl_def]
    rw [P.canonicalBase_wiresCtrl cfgAt 0 (z5 _), decodeCtrlBits_encodeCtrlBits]
    simp [cfgAt, initCfg]
  · rw [initCellGadget_def]; dsimp only
    by_cases hk : k = P.M.eK tm.k₀
    · rw [if_pos hk]
      have hstk0 : (cfgAt 0).2.2 k = P.inSyms ++ w.map P.inR := by simp [cfgAt, initCfg, hk]
      by_cases hj_in : j.1 < P.inSyms.length
      · rw [dif_pos hj_in]; dsimp only; rw [microRelFixSym_def]
        rw [P.canonicalBase_wiresCell cfgAt 0 (z5 _) k j.1 j.2,
          decodeOptFinBits_encodeOptFinBits, hstk0,
          x7 hj_in, zj hj_in]
        simp
      · rw [dif_neg hj_in]
        by_cases hj_w : j.1 < P.inSyms.length + P.Q
        · rw [if_pos hj_w]; dsimp only; rw [microRelWitnessCell_def]
          rw [P.canonicalBase_wiresCell cfgAt 0 (z5 _) k j.1 j.2,
            decodeOptFinBits_encodeOptFinBits, hstk0,
            zv (by omega), jm]
          rcases w[j.1 - P.inSyms.length]? with _ | (_ | _) <;> simp
        · rw [if_neg hj_w]; dsimp only; rw [microRelFixSym_def]
          rw [P.canonicalBase_wiresCell cfgAt 0 (z5 _) k j.1 j.2,
            decodeOptFinBits_encodeOptFinBits, hstk0, q3 (by simp; omega)]
          simp
    · rw [if_neg hk]; dsimp only; rw [microRelFixSym_def]
      rw [P.canonicalBase_wiresCell cfgAt 0 (z5 _) k j.1 j.2,
        decodeOptFinBits_encodeOptFinBits]
      simp [cfgAt, initCfg, hk]
  · rw [witnessBlankGadget_def]; dsimp only
    rw [P.microRelWitnessBlank_comp_appendWires, P.canonicalBase_wiresCell,
      P.canonicalBase_wiresCell, decodeOptFinBits_encodeOptFinBits,
      decodeOptFinBits_encodeOptFinBits]
    have hstk0 : (cfgAt 0).2.2 (P.M.eK tm.k₀) = P.inSyms ++ w.map P.inR := by
      simp [cfgAt, initCfg]
    rw [hstk0]
    rcases hprev : (P.inSyms ++ w.map P.inR)[P.inSyms.length + r.1]? with _ | _
    · have hlen_le := List.getElem?_eq_none_iff.mp hprev
      have hnext : (P.inSyms ++ w.map P.inR)[P.inSyms.length + (r.1 + 1)]? = none :=
        q3 (by omega)
      rw [hnext]; rfl
    · rfl
  · exact P.tableau_complete_step w hw_len t g hg
  · dsimp only
    rw [P.microRelAccept_comp_appendWires, P.canonicalBase_wiresCtrl, P.canonicalBase_wiresCell,
      decodeCtrlBits_encodeCtrlBits, decodeOptFinBits_encodeOptFinBits]
    rw [xy] at hhead_T
    dsimp only [cfgAt]
    rw [hpc_T, hhead_T]; exact hacc_sym

end TableauParams

end Computability

end

end PLM50

section PLM51

section

namespace Computability

open Turing

lemma zipIdx_append_flatMap {α β : Type*} (L₁ L₂ : List α) (k : ℕ)
    (f : α × ℕ → List β) :
    ((L₁ ++ L₂).zipIdx k).flatMap f =
      (L₁.zipIdx k).flatMap f ++ (L₂.zipIdx (k + L₁.length)).flatMap f := by
  rw [List.zipIdx_append, jg]

lemma map_range_zipIdx {α : Type*} (g : ℕ → α) (m s k : ℕ) :
    (((z6 m).map (fun i ↦ g (s + i))).zipIdx k) =
      (z6 m).map (fun i ↦ (g (s + i), k + i)) := by
  refine xz (by simp) fun i h1 _ ↦ ?_
  simp

lemma pmap_range_zipIdx_flatMap {α β : Type*} {n : ℕ} (f : (i : ℕ) → i < n → α)
    (hmem : ∀ i ∈ z6 n, i < n) (k : ℕ) (F : α × ℕ → List β)
    (G : ℕ → List β) (hFG : ∀ (i : ℕ) (hi : i < n), F (f i hi, k + i) = G i) :
    (((z6 n).pmap f hmem).zipIdx k).flatMap F = (z6 n).flatMap G := by
  cases n with
  | zero => rfl
  | succ m =>
    let fTot (i : ℕ) : α :=
      if hi : i < m + 1 then f i hi else f 0 (kg m)
    have hpmap : (z6 (m + 1)).pmap f hmem =
        (z6 (m + 1)).map (fun i ↦ fTot (0 + i)) := by
      refine xz (by simp) fun i h1 _ ↦ ?_
      have hi : i < m + 1 := by simpa using h1
      simp only [List.getElem_pmap, jr, jk, x8,
        fTot, dif_pos hi]
    rw [hpmap, map_range_zipIdx fTot (m + 1) 0 k, j7]
    refine jl fun i hi ↦ ?_
    have hi' : i < m + 1 := q1.mp hi
    simp only [x8, fTot, dif_pos hi']
    exact hFG i hi'

lemma map_finRange_zipIdx_flatMap {α β : Type*} {n : ℕ} (f : Fin n → α)
    (k : ℕ) (F : α × ℕ → List β) (G : ℕ → List β)
    (hFG : ∀ (i : ℕ) (hi : i < n), F (f ⟨i, hi⟩, k + i) = G i) :
    (((z2 n).map f).zipIdx k).flatMap F = (z6 n).flatMap G := by
  have heq : (z2 n).map f =
      (z6 n).pmap (fun i hi ↦ f ⟨i, hi⟩) (fun _ h ↦ q1.mp h) :=
    xz (by simp) fun i _ _ ↦ by simp
  rw [heq]
  exact pmap_range_zipIdx_flatMap (fun i hi ↦ f ⟨i, hi⟩) _ k F G hFG

lemma pmap_finRange_zipIdx_flatMap {α β : Type*} {n : ℕ} {P : Fin n → Prop}
    (f : (r : Fin n) → P r → α) (hmem : ∀ r ∈ z2 n, P r)
    (k : ℕ) (F : α × ℕ → List β) (G : ℕ → List β)
    (hFG : ∀ (i : ℕ) (hi : i < n), F (f ⟨i, hi⟩ (hmem ⟨i, hi⟩ (zs _)), k + i) =
      G i) :
    (((z2 n).pmap f hmem).zipIdx k).flatMap F = (z6 n).flatMap G := by
  have heq : (z2 n).pmap f hmem =
      (z6 n).pmap (fun i hi ↦ f ⟨i, hi⟩ (hmem ⟨i, hi⟩ (zs _)))
        (fun _ h ↦ q1.mp h) :=
    xz (by simp) fun i _ _ ↦ by simp
  rw [heq]
  exact pmap_range_zipIdx_flatMap _ _ k F G hFG

lemma flatMap_const_length_zipIdx_flatMap {α β : Type*} {n c : ℕ}
    (f : Fin n → List α) (hlen : ∀ t : Fin n, (f t).length = c)
    (k : ℕ) (F : α × ℕ → List β) :
    (((z2 n).flatMap f).zipIdx k).flatMap F =
      (z2 n).flatMap fun t ↦ ((f t).zipIdx (k + t.1 * c)).flatMap F := by
  have hgen : ∀ (L : List (Fin n)) (k₀ : ℕ),
      ((L.flatMap f).zipIdx k₀).flatMap F =
        (L.zipIdx 0).flatMap fun p ↦ ((f p.1).zipIdx (k₀ + p.2 * c)).flatMap F := by
    intro L; induction L with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro k₀
      rw [zt, zipIdx_append_flatMap, hlen x, ih (k₀ + c),
        kh, zt, k3, qc]
      congr 1
      have hshift : ∀ (xs' : List (Fin n)) (m : ℕ),
          ((xs'.zipIdx (m + 1)).flatMap fun p ↦
            ((f p.1).zipIdx (k₀ + p.2 * c)).flatMap F) =
          ((xs'.zipIdx m).flatMap fun p ↦
            ((f p.1).zipIdx (k₀ + c + p.2 * c)).flatMap F) := by
        intro xs'; induction xs' with
        | nil => intro _; rfl
        | cons _ ys ihy =>
          intro m
          simp only [kh, zt, ihy (m + 1)]
          have : k₀ + (m + 1) * c = k₀ + c + m * c := by rw [xw]; omega
          rw [this]
      exact (hshift xs 0).symm
  rw [hgen (z2 n) k]
  have hfin : (z2 n).zipIdx 0 = (z2 n).map fun t ↦ (t, t.1) :=
    xz (by simp) fun i _ _ ↦ by simp
  rw [hfin, j7]

lemma flatMap_const_length_zipIdx_range {α β : Type*} {n c : ℕ}
    (f : Fin n → List α) (hlen : ∀ t : Fin n, (f t).length = c)
    (k : ℕ) (F : α × ℕ → List β) (G : ℕ → List β)
    (hG : ∀ (t : ℕ) (ht : t < n), ((f ⟨t, ht⟩).zipIdx (k + t * c)).flatMap F = G t) :
    (((z2 n).flatMap f).zipIdx k).flatMap F = (z6 n).flatMap G := by
  rw [flatMap_const_length_zipIdx_flatMap f hlen k F, List.flatMap_def, List.flatMap_def]
  congr 1
  exact xz (by simp) fun t h1 _ ↦ by
    have ht : t < n := by simpa using h1
    simp only [jr, k6, jk]
    exact hG t ht

lemma length_flatMap_const {α β : Type*} (L : List α) (f : α → List β) (c : ℕ)
    (hf : ∀ a ∈ L, (f a).length = c) : (L.flatMap f).length = L.length * c := by
  induction L with
  | nil => simp
  | cons a as ih =>
    rw [zt, zi, hf a (xk ..),
      ih (fun x hx ↦ hf x (x2 _ hx)), z9, qg]
    omega

def verifierTableauParams {α αΓ : Type} (ea : α → List αΓ) {tm : FinTM2}
    (M : MicroCompiled tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
    (hinR : zu inR) (isAcceptSym : Fin M.C → Bool)
    (q pTime : Polynomial ℕ) (x : α) : TableauParams tm where
  M := M
  inR := inR
  inR_injective := hinR
  isAcceptSym := isAcceptSym
  inSyms := (ea x).map inL
  Q := q.eval (ea x).length
  T := M.maxDepth * pTime.eval ((ea x).length + q.eval (ea x).length)
  S := (ea x).length + q.eval (ea x).length +
    M.maxDepth * pTime.eval ((ea x).length + q.eval (ea x).length) + 1
  hS := by simp only [zm]; exact le_rfl

@[simp] lemma verifierTableauParams_M {α αΓ : Type} (ea : α → List αΓ) {tm : FinTM2}
    (M : MicroCompiled tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
    (hinR : zu inR) (isAcceptSym : Fin M.C → Bool)
    (q pTime : Polynomial ℕ) (x : α) :
    (verifierTableauParams ea M inL inR hinR isAcceptSym q pTime x).M = M := rfl

@[simp] lemma verifierTableauParams_inR {α αΓ : Type} (ea : α → List αΓ) {tm : FinTM2}
    (M : MicroCompiled tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
    (hinR : zu inR) (isAcceptSym : Fin M.C → Bool)
    (q pTime : Polynomial ℕ) (x : α) :
    (verifierTableauParams ea M inL inR hinR isAcceptSym q pTime x).inR = inR := rfl

@[simp] lemma verifierTableauParams_isAcceptSym {α αΓ : Type} (ea : α → List αΓ) {tm : FinTM2}
    (M : MicroCompiled tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
    (hinR : zu inR) (isAcceptSym : Fin M.C → Bool)
    (q pTime : Polynomial ℕ) (x : α) :
    (verifierTableauParams ea M inL inR hinR isAcceptSym q pTime x).isAcceptSym = isAcceptSym := rfl

@[simp] lemma verifierTableauParams_inSyms {α αΓ : Type} (ea : α → List αΓ) {tm : FinTM2}
    (M : MicroCompiled tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
    (hinR : zu inR) (isAcceptSym : Fin M.C → Bool)
    (q pTime : Polynomial ℕ) (x : α) :
    (verifierTableauParams ea M inL inR hinR isAcceptSym q pTime x).inSyms = (ea x).map inL := rfl

@[simp] lemma verifierTableauParams_Q {α αΓ : Type} (ea : α → List αΓ) {tm : FinTM2}
    (M : MicroCompiled tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
    (hinR : zu inR) (isAcceptSym : Fin M.C → Bool)
    (q pTime : Polynomial ℕ) (x : α) :
    (verifierTableauParams ea M inL inR hinR isAcceptSym q pTime x).Q = q.eval (ea x).length := rfl

@[simp] lemma verifierTableauParams_T {α αΓ : Type} (ea : α → List αΓ) {tm : FinTM2}
    (M : MicroCompiled tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
    (hinR : zu inR) (isAcceptSym : Fin M.C → Bool)
    (q pTime : Polynomial ℕ) (x : α) :
    (verifierTableauParams ea M inL inR hinR isAcceptSym q pTime x).T =
      M.maxDepth * pTime.eval ((ea x).length + q.eval (ea x).length) := rfl

@[simp] lemma verifierTableauParams_S {α αΓ : Type} (ea : α → List αΓ) {tm : FinTM2}
    (M : MicroCompiled tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
    (hinR : zu inR) (isAcceptSym : Fin M.C → Bool)
    (q pTime : Polynomial ℕ) (x : α) :
    (verifierTableauParams ea M inL inR hinR isAcceptSym q pTime x).S =
      (ea x).length + q.eval (ea x).length +
        M.maxDepth * pTime.eval ((ea x).length + q.eval (ea x).length) + 1 := rfl

section LocalCombinators

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

lemma pfst' [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

lemma psnd' [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

lemma pconst' [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

lemma padd' {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

lemma pmul' {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

lemma psub' {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

lemma plt' {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

lemma peq' {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

lemma papp' {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

noncomputable def compiledClauses {arity : ℕ} (R : (Fin arity → Bool) → Bool) :
    List (GadgetClause arity) :=
  (compileBoolRel R).1

lemma compiledClauses_eq {arity : ℕ} (R : (Fin arity → Bool) → Bool) :
    compiledClauses R = (compileBoolRel R).1 := rfl

lemma pencodeRel [Finite αΓ] {arity : ℕ} (R : (Fin arity → Bool) → Bool)
    (wires : Fin arity → α → ℕ) (auxBase : α → ℕ)
    (hw : ∀ i, ComputableInPolyTime ea unaryUnit (wires i))
    (ha : ComputableInPolyTime ea unaryUnit auxBase) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeGadget (compiledClauses R) (fun i ↦ wires i x) (auxBase x)) :=
  computableInPolyTime_encodeGadget (compiledClauses R) wires auxBase hw ha

lemma pfinFlatMap [Finite αΓ] :
    ∀ {m : ℕ} (f : Fin m → α → List Bool),
      (∀ k, ComputableInPolyTime ea (id : List Bool → List Bool) (f k)) →
      ComputableInPolyTime ea (id : List Bool → List Bool)
        (fun x ↦ (z2 m).flatMap fun k ↦ f k x)
  | 0, _, _ => pconst' []
  | _ + 1, f, hf =>
    (papp' (hf 0) (pfinFlatMap (fun k ↦ f k.succ) (fun k ↦ hf k.succ))).of_eq fun _ ↦ by
      rw [List.finRange_succ, zt, j7]

def finCascade {C : ℕ} (pred : Fin C → α → Bool) (branch : Fin C → α → List Bool) :
    (r : ℕ) → r ≤ C → α → List Bool
  | 0, _, _ => []
  | r + 1, hr, x =>
    if pred ⟨r, hr⟩ x then branch ⟨r, hr⟩ x else finCascade pred branch r (zc hr) x

lemma finCascade_eq {C : ℕ} (pred : Fin C → α → Bool) (branch : Fin C → α → List Bool) :
    ∀ (r : ℕ) (hr : r ≤ C) (x : α) (c : Fin C),
      c.1 < r → (∀ c' : Fin C, pred c' x = decide (c = c')) →
      finCascade pred branch r hr x = branch c x
  | 0, _, _, _, hc, _ => absurd hc (Nat.not_lt_zero _)
  | r + 1, hr, x, c, hc, hpred => by
    dsimp only [finCascade]; rw [hpred ⟨r, hr⟩]
    by_cases hcr : c = ⟨r, hr⟩
    · subst hcr; simp
    · have hne : c.1 ≠ r := fun hv ↦ hcr (Fin.ext hv)
      rw [if_neg (by simp [hcr])]
      exact finCascade_eq pred branch r (zc hr) x c (by omega) hpred

lemma pfinCascade [Finite αΓ] {C : ℕ} (pred : Fin C → α → Bool)
    (branch : Fin C → α → List Bool)
    (hpred : ∀ c, ComputableInPolyTime ea encodeBool (pred c))
    (hbr : ∀ c, ComputableInPolyTime ea (id : List Bool → List Bool) (branch c)) :
    ∀ (r : ℕ) (hr : r ≤ C),
      ComputableInPolyTime ea (id : List Bool → List Bool) (finCascade pred branch r hr)
  | 0, _ => pconst' []
  | r + 1, hr =>
    ComputableInPolyTime.ite (hpred ⟨r, hr⟩) (hbr ⟨r, hr⟩)
      (pfinCascade pred branch hpred hbr r (zc hr))

end LocalCombinators

section TableauPolyTime

lemma tableauGadgets_length_eq {tm : FinTM2} (P : TableauParams tm) :
    P.tableauGadgets.length =
      1 + P.M.nK * P.S + (P.Q - 1) + P.T * (1 + P.M.nK + P.M.nK * P.S) + 1 := by
  have hcell : ∀ k : Fin P.M.nK,
      ((z2 P.S).map fun j ↦ P.initCellGadget k j.1 j.2).length = P.S := by simp
  have hstep : ∀ t : Fin P.T, (P.stepGadgets t.1 t.2).length = 1 + P.M.nK + P.M.nK * P.S := by
    intro t
    rw [TableauParams.stepGadgets_def, qb, z9, zi,
      zm, zg,
      length_flatMap_const _ _ P.S (fun _ _ ↦ by simp), zg]
    omega
  rw [TableauParams.tableauGadgets_def, zi, zi,
    zi, zi, qs, qs,
    length_flatMap_const _ _ P.S (fun k _ ↦ hcell k), zg,
    km, zg,
    length_flatMap_const _ _ (1 + P.M.nK + P.M.nK * P.S) (fun t _ ↦ hstep t),
    zg]

noncomputable def encSlot {N₀ : ℕ} (B : ℕ) (p : GSpec N₀ × ℕ) : List Bool :=
  encodeGadget (compiledClauses p.1.2.1) (fun i ↦ (p.1.2.2 i).1) (N₀ + p.2 * B)

variable {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) {tm : FinTM2}
  (M : MicroCompiled tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
  (hinR : zu inR) (isAcceptSym : Fin M.C → Bool)
  (q pTime : Polynomial ℕ)

abbrev vP (x : α) : TableauParams tm :=
  verifierTableauParams ea M inL inR hinR isAcceptSym q pTime x

lemma polyTime_vP_Q :
    ComputableInPolyTime ea unaryUnit (fun x ↦ (vP ea M inL inR hinR isAcceptSym q pTime x).Q) :=
  computableInPolyTime_evalPoly_unary ea q

lemma polyTime_vP_T :
    ComputableInPolyTime ea unaryUnit (fun x ↦ (vP ea M inL inR hinR isAcceptSym q pTime x).T) :=
  (pmul' (pconst' M.maxDepth)
    (computableInPolyTime_evalPoly_unary ea (pTime.comp (zo + q)))).of_eq fun x ↦ by
      simp [vP, qv]

lemma polyTime_vP_S :
    ComputableInPolyTime ea unaryUnit (fun x ↦ (vP ea M inL inR hinR isAcceptSym q pTime x).S) :=
  padd' (padd' (padd' (computableInPolyTime_length ea)
    (polyTime_vP_Q ea M inL inR hinR isAcceptSym q pTime))
    (polyTime_vP_T ea M inL inR hinR isAcceptSym q pTime)) (pconst' 1)

lemma polyTime_vP_rowStride :
    ComputableInPolyTime ea unaryUnit
      (fun x ↦ (vP ea M inL inR hinR isAcceptSym q pTime x).rowStride) :=
  (padd' (pconst' (microBCtrl M + microBSym M))
    (pmul' (pmul' (pconst' M.nK) (polyTime_vP_S ea M inL inR hinR isAcceptSym q pTime))
      (pconst' (microBSym M)))).of_eq fun x ↦ by
        rw [TableauParams.rowStride_def]; simp [vP]

lemma polyTime_vP_numBaseVars :
    ComputableInPolyTime ea unaryUnit
      (fun x ↦ (vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars) :=
  (pmul' (padd' (polyTime_vP_T ea M inL inR hinR isAcceptSym q pTime) (pconst' 1))
    (polyTime_vP_rowStride ea M inL inR hinR isAcceptSym q pTime)).of_eq fun x ↦ by
      rw [TableauParams.numBaseVars_def]

lemma initCellGadget_eq_in {tm : FinTM2} (P : TableauParams tm)
    (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S)
    (hk : k = P.M.eK tm.k₀) (hj1 : j < P.inSyms.length) :
    P.initCellGadget k j hj =
      ⟨microBSym P.M, microRelFixSym P.M (some (P.inSyms[j]'hj1)),
        P.wiresCell 0 (z5 _) k j hj⟩ := by
  rw [TableauParams.initCellGadget_def]; dsimp only
  rw [if_pos hk, dif_pos hj1]

lemma initCellGadget_eq_wit {tm : FinTM2} (P : TableauParams tm)
    (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S)
    (hk : k = P.M.eK tm.k₀) (hj1 : ¬ j < P.inSyms.length)
    (hj2 : j < P.inSyms.length + P.Q) :
    P.initCellGadget k j hj =
      ⟨microBSym P.M, microRelWitnessCell P.M P.inR,
        P.wiresCell 0 (z5 _) k j hj⟩ := by
  rw [TableauParams.initCellGadget_def]; dsimp only
  rw [if_pos hk, dif_neg hj1, if_pos hj2]

lemma initCellGadget_eq_none_ge {tm : FinTM2} (P : TableauParams tm)
    (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S)
    (hk : k = P.M.eK tm.k₀) (hj1 : ¬ j < P.inSyms.length)
    (hj2 : ¬ j < P.inSyms.length + P.Q) :
    P.initCellGadget k j hj =
      ⟨microBSym P.M, microRelFixSym P.M none,
        P.wiresCell 0 (z5 _) k j hj⟩ := by
  rw [TableauParams.initCellGadget_def]; dsimp only
  rw [if_pos hk, dif_neg hj1, if_neg hj2]

lemma initCellGadget_eq_none_ne {tm : FinTM2} (P : TableauParams tm)
    (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S) (hk : k ≠ P.M.eK tm.k₀) :
    P.initCellGadget k j hj =
      ⟨microBSym P.M, microRelFixSym P.M none,
        P.wiresCell 0 (z5 _) k j hj⟩ := by
  rw [TableauParams.initCellGadget_def]; dsimp only
  rw [if_neg hk]

lemma polyTime_block1 :
    ComputableInPolyTime ea (id : List Bool → List Bool) fun x ↦
      ((((z2 M.nK).flatMap fun k ↦
        (z2 (vP ea M inL inR hinR isAcceptSym q pTime x).S).map fun j ↦
          (vP ea M inL inR hinR isAcceptSym q pTime x).initCellGadget k j.1 j.2).zipIdx 1).flatMap
        (encSlot (microAuxBound M inR isAcceptSym))) := by
  let B := microAuxBound M inR isAcceptSym
  have hn : ComputableInPolyTime ea unaryUnit (fun x ↦ (ea x).length) :=
    computableInPolyTime_length ea
  have hQ := polyTime_vP_Q ea M inL inR hinR isAcceptSym q pTime
  have hS := polyTime_vP_S ea M inL inR hinR isAcceptSym q pTime
  have hN0 := polyTime_vP_numBaseVars ea M inL inR hinR isAcceptSym q pTime
  refine (pfinFlatMap (m := M.nK)
    (fun k x ↦ (((z2 (vP ea M inL inR hinR isAcceptSym q pTime x).S).map fun j ↦
      (vP ea M inL inR hinR isAcceptSym q pTime x).initCellGadget k j.1 j.2).zipIdx
      (1 + k.1 * (vP ea M inL inR hinR isAcceptSym q pTime x).S)).flatMap (encSlot B))
    fun k ↦ ?_).of_eq fun x ↦
    (flatMap_const_length_zipIdx_flatMap (n := M.nK)
      (c := (vP ea M inL inR hinR isAcceptSym q pTime x).S)
      (fun k : Fin M.nK ↦ (z2 (vP ea M inL inR hinR isAcceptSym q pTime x).S).map fun j ↦
        (vP ea M inL inR hinR isAcceptSym q pTime x).initCellGadget k j.1 j.2)
      (fun _ ↦ by rw [zm, zg]) 1 (encSlot B)).symm
  let eaJ := encodeProdList ea unaryUnit
  have hx : ComputableInPolyTime eaJ ea Prod.fst := pfst'
  have hj : ComputableInPolyTime eaJ unaryUnit Prod.snd := psnd'
  let cellWire (p : α × ℕ) (i : Fin (microBSym M)) : ℕ :=
    (vP ea M inL inR hinR isAcceptSym q pTime p.1).cellVar 0 k.1 p.2 i.1
  have hwCell (i : Fin (microBSym M)) :
      ComputableInPolyTime eaJ unaryUnit (fun p : α × ℕ ↦ cellWire p i) :=
    (padd' (pconst' (microBCtrl M + microBSym M))
      (padd' (pmul' (padd' (pmul' (pconst' k.1) (hx.comp hS)) hj)
        (pconst' (microBSym M))) (pconst' i.1))).of_eq fun ⟨x, j⟩ ↦ by
          dsimp only [cellWire]
          rw [TableauParams.cellVar_def]; simp [vP]; omega
  let auxSlot (p : α × ℕ) : ℕ :=
    (vP ea M inL inR hinR isAcceptSym q pTime p.1).numBaseVars +
      (1 + k.1 * (vP ea M inL inR hinR isAcceptSym q pTime p.1).S + p.2) * B
  have haux : ComputableInPolyTime eaJ unaryUnit auxSlot :=
    padd' (hx.comp hN0)
      (pmul' (padd' (padd' (pconst' 1) (pmul' (pconst' k.1) (hx.comp hS))) hj) (pconst' B))
  have hNone := pencodeRel (microRelFixSym M none) (fun i p ↦ cellWire p i) auxSlot hwCell haux
  have hWit := pencodeRel (microRelWitnessCell M inR) (fun i p ↦ cellWire p i) auxSlot hwCell haux
  have hInputSym : ComputableInPolyTime eaJ (id : List Bool → List Bool)
      (fun p : α × ℕ ↦
        finCascade (fun c q0 ↦ ((ea q0.1).map (fun a ↦ decide (inL a = c))).getD q0.2 false)
          (fun c q0 ↦ encodeGadget (compiledClauses (microRelFixSym M (some c)))
            (fun i ↦ cellWire q0 i) (auxSlot q0))
          M.C le_rfl p) := by
    refine pfinCascade _ _ (fun c ↦ ?_)
      (fun c ↦ pencodeRel (microRelFixSym M (some c)) (fun i p ↦ cellWire p i) auxSlot hwCell
        haux) M.C le_rfl
    have hmap : ComputableInPolyTime ea (id : List Bool → List Bool)
        (fun x ↦ (ea x).map (fun a ↦ decide (inL a = c))) :=
      ((computableInPolyTime_id (id : List αΓ → List αΓ)).comp
        (computableInPolyTime_map (fun a : αΓ ↦ decide (inL a = c)))).reencode fun _ ↦ rfl
    exact ((hx.comp hmap).prodMk hj).comp computableInPolyTime_list_getD
  have hBody := ComputableInPolyTime.ite (pconst' (decide (k = M.eK tm.k₀)))
    (ComputableInPolyTime.ite (plt' hj (hx.comp hn)) hInputSym
      (ComputableInPolyTime.ite (plt' hj (padd' (hx.comp hn) (hx.comp hQ))) hWit hNone))
    hNone
  refine (hS.build_flatMap_bool hBody).of_eq fun x ↦ ?_
  symm
  refine map_finRange_zipIdx_flatMap
    (fun j : Fin (vP ea M inL inR hinR isAcceptSym q pTime x).S ↦
      (vP ea M inL inR hinR isAcceptSym q pTime x).initCellGadget k j.1 j.2)
    (1 + k.1 * (vP ea M inL inR hinR isAcceptSym q pTime x).S) (encSlot B) _ fun j hj_lt ↦ ?_
  let P := vP ea M inL inR hinR isAcceptSym q pTime x
  let kP : Fin P.M.nK := ⟨k.1, k.2⟩
  change encSlot B (P.initCellGadget kP j hj_lt, _) = _
  by_cases hk : k = M.eK tm.k₀
  · have hk' : kP = P.M.eK tm.k₀ := hk
    by_cases hj1 : j < (ea x).length
    · have hj1' : j < P.inSyms.length := by simp [P, vP, hj1]
      rw [initCellGadget_eq_in P kP j hj_lt hk' hj1']
      dsimp only [encSlot, cellWire, auxSlot, z4]
      rw [if_pos (decide_eq_true hk), if_pos (decide_eq_true hj1)]
      symm
      refine (finCascade_eq _ _ M.C le_rfl (x, j) (inL ((ea x)[j]'hj1)) (inL ((ea x)[j]'hj1)).2
        fun c' ↦ ?_).trans ?_
      · simp [zw, zj hj1, eq_comm]
      · have hsym : P.inSyms[j]'hj1' = inL ((ea x)[j]'hj1) := by simp [P, vP]
        rw [hsym]
        exact congrArg (fun w ↦ encodeGadget _ w _)
          (funext fun i ↦ (TableauParams.wiresCell_val P 0 (z5 _) kP j hj_lt i).symm)
    · have hj1' : ¬ (j < P.inSyms.length) := by simp [P, vP, hj1]
      by_cases hj2 : j < (ea x).length + q.eval (ea x).length
      · have hj2' : j < P.inSyms.length + P.Q := by simp [P, vP, hj2]
        rw [initCellGadget_eq_wit P kP j hj_lt hk' hj1' hj2']
        dsimp only [encSlot, cellWire, auxSlot, z4]
        have hnd1 : ¬ (decide (j < (ea x).length) = true) := by simp [hj1]
        have hd2 : decide (j < (ea x).length + P.Q) = true := by simp [P, vP, hj2]
        rw [if_pos (decide_eq_true hk), if_neg hnd1, if_pos hd2]
        exact congrArg (fun w ↦ encodeGadget _ w _)
          (funext fun i ↦ TableauParams.wiresCell_val P 0 (z5 _) kP j hj_lt i)
      · have hj2' : ¬ (j < P.inSyms.length + P.Q) := by simp [P, vP, hj2]
        rw [initCellGadget_eq_none_ge P kP j hj_lt hk' hj1' hj2']
        dsimp only [encSlot, cellWire, auxSlot, z4]
        have hnd1 : ¬ (decide (j < (ea x).length) = true) := by simp [hj1]
        have hnd2 : ¬ (decide (j < (ea x).length + P.Q) = true) := by simp [P, vP, hj2]
        rw [if_pos (decide_eq_true hk), if_neg hnd1, if_neg hnd2]
        exact congrArg (fun w ↦ encodeGadget _ w _)
          (funext fun i ↦ TableauParams.wiresCell_val P 0 (z5 _) kP j hj_lt i)
  · have hk' : kP ≠ P.M.eK tm.k₀ := hk
    rw [initCellGadget_eq_none_ne P kP j hj_lt hk']
    dsimp only [encSlot, cellWire, auxSlot, z4]
    have hnd : ¬ (decide (k = M.eK tm.k₀) = true) := by simp [hk]
    rw [if_neg hnd]
    exact congrArg (fun w ↦ encodeGadget _ w _)
      (funext fun i ↦ TableauParams.wiresCell_val P 0 (z5 _) kP j hj_lt i)

def stepStartIdx (x : α) : ℕ :=
  1 + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S +
    ((vP ea M inL inR hinR isAcceptSym q pTime x).Q - 1)

def stepCellWireVal (k : Fin M.nK) (q0 : (α × ℕ) × ℕ)
    (i : Fin (microBCtrl M + 4 * microBSym M)) : ℕ :=
  let P := vP ea M inL inR hinR isAcceptSym q pTime q0.1.1
  let t := q0.1.2; let j := q0.2
  let jRight := if decide (j + 1 < P.S) then j + 1 else j
  if i.1 < microBCtrl M then P.ctrlVar t i.1
  else if i.1 < microBCtrl M + microBSym M then P.cellVar t k.1 (j - 1) (i.1 - microBCtrl M)
  else if i.1 < microBCtrl M + 2 * microBSym M then
    P.cellVar t k.1 j (i.1 - (microBCtrl M + microBSym M))
  else if i.1 < microBCtrl M + 3 * microBSym M then
    P.cellVar t k.1 jRight (i.1 - (microBCtrl M + 2 * microBSym M))
  else P.cellVar (t + 1) k.1 j (i.1 - (microBCtrl M + 3 * microBSym M))

noncomputable def stepCellEncItem (k : Fin M.nK) (p : α × ℕ) (j : ℕ) : List Bool :=
  let P := vP ea M inL inR hinR isAcceptSym q pTime p.1
  let aux := P.numBaseVars +
    (stepStartIdx ea M inL inR hinR isAcceptSym q pTime p.1 +
      p.2 * (1 + M.nK + M.nK * P.S) + 1 + M.nK + k.1 * P.S + j) *
      microAuxBound M inR isAcceptSym
  let w := fun i ↦ stepCellWireVal ea M inL inR hinR isAcceptSym q pTime k (p, j) i
  if decide (j = 0) then
    if decide (j + 1 = P.S) then
      encodeGadget (compiledClauses (microRelCell M k true true)) w aux
    else encodeGadget (compiledClauses (microRelCell M k true false)) w aux
  else
    if decide (j + 1 = P.S) then
      encodeGadget (compiledClauses (microRelCell M k false true)) w aux
    else encodeGadget (compiledClauses (microRelCell M k false false)) w aux

lemma polyTime_stepCellPart :
    ComputableInPolyTime (encodeProdList ea unaryUnit) (id : List Bool → List Bool)
      (fun p : α × ℕ ↦ (z2 M.nK).flatMap fun k ↦
        (z6 (vP ea M inL inR hinR isAcceptSym q pTime p.1).S).flatMap fun j ↦
          stepCellEncItem ea M inL inR hinR isAcceptSym q pTime k p j) := by
  let B := microAuxBound M inR isAcceptSym
  have hQ := polyTime_vP_Q ea M inL inR hinR isAcceptSym q pTime
  have hS := polyTime_vP_S ea M inL inR hinR isAcceptSym q pTime
  have hRS := polyTime_vP_rowStride ea M inL inR hinR isAcceptSym q pTime
  have hN0 := polyTime_vP_numBaseVars ea M inL inR hinR isAcceptSym q pTime
  have hs3 : ComputableInPolyTime ea unaryUnit
      (stepStartIdx ea M inL inR hinR isAcceptSym q pTime) :=
    padd' (padd' (pconst' 1) (pmul' (pconst' M.nK) hS)) (psub' hQ (pconst' 1))
  have hStepLen : ComputableInPolyTime ea unaryUnit
      (fun x ↦ 1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S) :=
    padd' (pconst' (1 + M.nK)) (pmul' (pconst' M.nK) hS)
  let eaT := encodeProdList ea unaryUnit
  have hxT : ComputableInPolyTime eaT ea Prod.fst := pfst'
  have htT : ComputableInPolyTime eaT unaryUnit Prod.snd := psnd'
  have hSP : ComputableInPolyTime eaT unaryUnit
      (fun p : α × ℕ ↦ (vP ea M inL inR hinR isAcceptSym q pTime p.1).S) :=
    (hxT.comp hS).of_eq fun _ ↦ rfl
  have hSlotT : ComputableInPolyTime eaT unaryUnit
      (fun p : α × ℕ ↦ stepStartIdx ea M inL inR hinR isAcceptSym q pTime p.1 +
        p.2 * (1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime p.1).S)) :=
    padd' (hxT.comp hs3) (pmul' htT (hxT.comp hStepLen))
  let eaTJ := encodeProdList eaT unaryUnit
  refine pfinFlatMap _ fun k ↦ ?_
  have hCellBody : ComputableInPolyTime eaTJ (id : List Bool → List Bool)
      (fun q0 : (α × ℕ) × ℕ ↦
        stepCellEncItem ea M inL inR hinR isAcceptSym q pTime k q0.1 q0.2) := by
    have hp : ComputableInPolyTime eaTJ eaT Prod.fst := pfst'
    have hj : ComputableInPolyTime eaTJ unaryUnit Prod.snd := psnd'
    have hx' : ComputableInPolyTime eaTJ ea (fun q0 ↦ q0.1.1) := hp.comp hxT
    have ht' : ComputableInPolyTime eaTJ unaryUnit (fun q0 ↦ q0.1.2) := hp.comp htT
    have hS' : ComputableInPolyTime eaTJ unaryUnit
        (fun q0 ↦ (vP ea M inL inR hinR isAcceptSym q pTime q0.1.1).S) := hx'.comp hS
    have hRS' : ComputableInPolyTime eaTJ unaryUnit
        (fun q0 ↦ (vP ea M inL inR hinR isAcceptSym q pTime q0.1.1).rowStride) := hx'.comp hRS
    have hjR : ComputableInPolyTime eaTJ unaryUnit
        (fun q0 : (α × ℕ) × ℕ ↦
          if decide (q0.2 + 1 < (vP ea M inL inR hinR isAcceptSym q pTime q0.1.1).S) then q0.2 + 1
          else q0.2) :=
      ComputableInPolyTime.ite (plt' (padd' hj (pconst' 1)) hS') (padd' hj (pconst' 1)) hj
    have hw (i : Fin (microBCtrl M + 4 * microBSym M)) :
        ComputableInPolyTime eaTJ unaryUnit
          (fun q0 ↦ stepCellWireVal ea M inL inR hinR isAcceptSym q pTime k q0 i) := by
      dsimp only [stepCellWireVal]
      have mkCell (tF jF : (α × ℕ) × ℕ → ℕ)
          (htF : ComputableInPolyTime eaTJ unaryUnit tF)
          (hjF : ComputableInPolyTime eaTJ unaryUnit jF) (b : ℕ) :
          ComputableInPolyTime eaTJ unaryUnit
            (fun q0 ↦
              (vP ea M inL inR hinR isAcceptSym q pTime q0.1.1).cellVar (tF q0) k.1 (jF q0) b) :=
        (padd' (padd' (pmul' htF hRS') (pconst' (microBCtrl M + microBSym M)))
          (padd' (pmul' (padd' (pmul' (pconst' k.1) hS') hjF) (pconst' (microBSym M)))
            (pconst' b))).of_eq fun _ ↦ by
              rw [TableauParams.cellVar_def]
              dsimp only [vP, verifierTableauParams]
              omega
      split_ifs
      · exact (padd' (pmul' ht' hRS') (pconst' i.1)).of_eq fun _ ↦ by
          rw [TableauParams.ctrlVar_def]
      · exact mkCell _ _ ht' (psub' hj (pconst' 1)) _
      · exact mkCell _ _ ht' hj _
      · exact mkCell _ _ ht' hjR _
      · exact mkCell _ _ (padd' ht' (pconst' 1)) hj _
    have haux : ComputableInPolyTime eaTJ unaryUnit
        (fun q0 : (α × ℕ) × ℕ ↦
          (vP ea M inL inR hinR isAcceptSym q pTime q0.1.1).numBaseVars +
            (stepStartIdx ea M inL inR hinR isAcceptSym q pTime q0.1.1 +
              q0.1.2 * (1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime q0.1.1).S) +
              1 + M.nK + k.1 * (vP ea M inL inR hinR isAcceptSym q pTime q0.1.1).S + q0.2) * B) :=
      padd' (hx'.comp hN0)
        (pmul' (padd' (padd' (padd' (padd' (hp.comp hSlotT) (pconst' 1)) (pconst' M.nK))
          (pmul' (pconst' k.1) hS')) hj) (pconst' B))
    let encG (z l : Bool) :=
      pencodeRel (microRelCell M k z l)
        (fun i q0 ↦ stepCellWireVal ea M inL inR hinR isAcceptSym q pTime k q0 i) _ hw haux
    exact (ComputableInPolyTime.ite (peq' hj (pconst' 0))
      (ComputableInPolyTime.ite (peq' (padd' hj (pconst' 1)) hS')
        (encG true true) (encG true false))
      (ComputableInPolyTime.ite (peq' (padd' hj (pconst' 1)) hS')
        (encG false true) (encG false false))).of_eq fun ⟨p, j⟩ ↦ by
          simp [stepCellEncItem, B]
  exact hSP.build_flatMap_bool hCellBody

lemma polyTime_block3 :
    ComputableInPolyTime ea (id : List Bool → List Bool) fun x ↦
      ((((z2 (vP ea M inL inR hinR isAcceptSym q pTime x).T).flatMap fun t ↦
        (vP ea M inL inR hinR isAcceptSym q pTime x).stepGadgets t.1 t.2).zipIdx
        (stepStartIdx ea M inL inR hinR isAcceptSym q pTime x)).flatMap
        (encSlot (microAuxBound M inR isAcceptSym))) := by
  let B := microAuxBound M inR isAcceptSym
  have hQ := polyTime_vP_Q ea M inL inR hinR isAcceptSym q pTime
  have hT := polyTime_vP_T ea M inL inR hinR isAcceptSym q pTime
  have hS := polyTime_vP_S ea M inL inR hinR isAcceptSym q pTime
  have hRS := polyTime_vP_rowStride ea M inL inR hinR isAcceptSym q pTime
  have hN0 := polyTime_vP_numBaseVars ea M inL inR hinR isAcceptSym q pTime
  have hs3 : ComputableInPolyTime ea unaryUnit
      (stepStartIdx ea M inL inR hinR isAcceptSym q pTime) :=
    padd' (padd' (pconst' 1) (pmul' (pconst' M.nK) hS)) (psub' hQ (pconst' 1))
  have hStepLen : ComputableInPolyTime ea unaryUnit
      (fun x ↦ 1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S) :=
    padd' (pconst' (1 + M.nK)) (pmul' (pconst' M.nK) hS)
  let eaT := encodeProdList ea unaryUnit
  have hxT : ComputableInPolyTime eaT ea Prod.fst := pfst'
  have htT : ComputableInPolyTime eaT unaryUnit Prod.snd := psnd'
  have hSlotT : ComputableInPolyTime eaT unaryUnit
      (fun p : α × ℕ ↦ stepStartIdx ea M inL inR hinR isAcceptSym q pTime p.1 +
        p.2 * (1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime p.1).S)) :=
    padd' (hxT.comp hs3) (pmul' htT (hxT.comp hStepLen))
  let wCtrlStepVal (p : α × ℕ) (i : Fin (2 * microBCtrl M + microBSym M)) : ℕ :=
    let P := vP ea M inL inR hinR isAcceptSym q pTime p.1
    if i.1 < microBCtrl M then P.ctrlVar p.2 i.1
    else if i.1 < microBCtrl M + microBSym M then P.headVar p.2 (i.1 - microBCtrl M)
    else P.ctrlVar (p.2 + 1) (i.1 - (microBCtrl M + microBSym M))
  have hwCtrlStep (i : Fin (2 * microBCtrl M + microBSym M)) :
      ComputableInPolyTime eaT unaryUnit (fun p ↦ wCtrlStepVal p i) := by
    dsimp only [wCtrlStepVal]
    split_ifs
    · exact (padd' (pmul' htT (hxT.comp hRS)) (pconst' i.1)).of_eq fun _ ↦ by
        rw [TableauParams.ctrlVar_def]; rfl
    · exact (padd' (padd' (pmul' htT (hxT.comp hRS)) (pconst' (microBCtrl M)))
        (pconst' (i.1 - microBCtrl M))).of_eq fun _ ↦ by
        rw [TableauParams.headVar_def]; rfl
    · exact (padd' (pmul' (padd' htT (pconst' 1)) (hxT.comp hRS))
        (pconst' (i.1 - (microBCtrl M + microBSym M)))).of_eq fun _ ↦ by
        rw [TableauParams.ctrlVar_def]; rfl
  have hCtrlPart := pencodeRel (microRelCtrl M) (fun i p ↦ wCtrlStepVal p i)
    (fun p ↦ (vP ea M inL inR hinR isAcceptSym q pTime p.1).numBaseVars +
      (stepStartIdx ea M inL inR hinR isAcceptSym q pTime p.1 +
        p.2 * (1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime p.1).S)) * B)
    hwCtrlStep (padd' (hxT.comp hN0) (pmul' hSlotT (pconst' B)))
  let wHeadVal (k : Fin M.nK) (p : α × ℕ) (i : Fin (microBCtrl M + 2 * microBSym M)) : ℕ :=
    let P := vP ea M inL inR hinR isAcceptSym q pTime p.1
    if i.1 < microBCtrl M then P.ctrlVar p.2 i.1
    else if i.1 < microBCtrl M + microBSym M then P.headVar p.2 (i.1 - microBCtrl M)
    else P.cellVar p.2 k.1 0 (i.1 - (microBCtrl M + microBSym M))
  have hHeadPart : ComputableInPolyTime eaT (id : List Bool → List Bool)
      (fun p : α × ℕ ↦ (z2 M.nK).flatMap fun k ↦
        encodeGadget (compiledClauses (microRelHead M k)) (fun i ↦ wHeadVal k p i)
          ((vP ea M inL inR hinR isAcceptSym q pTime p.1).numBaseVars +
            (stepStartIdx ea M inL inR hinR isAcceptSym q pTime p.1 +
              p.2 * (1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime p.1).S) +
              1 + k.1) * B)) := by
    refine pfinFlatMap _ fun k ↦ pencodeRel (microRelHead M k)
      (fun i p ↦ wHeadVal k p i) _ (fun i ↦ ?_)
      (padd' (hxT.comp hN0) (pmul' (padd' (padd' hSlotT (pconst' 1)) (pconst' k.1)) (pconst' B)))
    dsimp only [wHeadVal]
    split_ifs
    · exact (padd' (pmul' htT (hxT.comp hRS)) (pconst' i.1)).of_eq fun _ ↦ by
        rw [TableauParams.ctrlVar_def]; rfl
    · exact (padd' (padd' (pmul' htT (hxT.comp hRS)) (pconst' (microBCtrl M)))
        (pconst' (i.1 - microBCtrl M))).of_eq fun _ ↦ by
        rw [TableauParams.headVar_def]; rfl
    · exact (padd' (padd' (pmul' htT (hxT.comp hRS))
        (pconst' (microBCtrl M + microBSym M)))
        (padd' (pmul' (pmul' (pconst' k.1) (hxT.comp hS)) (pconst' (microBSym M)))
          (pconst' (i.1 - (microBCtrl M + microBSym M))))).of_eq fun _ ↦ by
        rw [TableauParams.cellVar_def]; simp [vP]; omega
  have hCellPart := polyTime_stepCellPart ea M inL inR hinR isAcceptSym q pTime
  refine (hT.build_flatMap_bool (papp' (papp' hCtrlPart hHeadPart) hCellPart)).of_eq fun x ↦ ?_
  symm
  have hstep_len : ∀ t : Fin (vP ea M inL inR hinR isAcceptSym q pTime x).T,
      ((vP ea M inL inR hinR isAcceptSym q pTime x).stepGadgets t.1 t.2).length =
        1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S := by
    intro t
    rw [TableauParams.stepGadgets_def, qb, z9, zi,
      zm, zg,
      length_flatMap_const _ _ (vP ea M inL inR hinR isAcceptSym q pTime x).S (fun _ _ ↦ by simp),
      zg]
    simp only [vP, verifierTableauParams_M]
    omega
  refine flatMap_const_length_zipIdx_range
    (fun t : Fin (vP ea M inL inR hinR isAcceptSym q pTime x).T ↦
      (vP ea M inL inR hinR isAcceptSym q pTime x).stepGadgets t.1 t.2) hstep_len
    (stepStartIdx ea M inL inR hinR isAcceptSym q pTime x) (encSlot B) _ fun t ht ↦ ?_
  have hsplit : (vP ea M inL inR hinR isAcceptSym q pTime x).stepGadgets t ht =
      [⟨2 * microBCtrl M + microBSym M, microRelCtrl M,
        (vP ea M inL inR hinR isAcceptSym q pTime x).wiresCtrlStep t ht⟩] ++
      ((z2 M.nK).map fun k ↦
        (⟨microBCtrl M + 2 * microBSym M, microRelHead M k,
          (vP ea M inL inR hinR isAcceptSym q pTime x).wiresHeadCheck t (zc ht) k⟩ :
            GSpec (vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars)) ++
      ((z2 M.nK).flatMap fun k ↦
        (z2 (vP ea M inL inR hinR isAcceptSym q pTime x).S).map fun j ↦
          (⟨microBCtrl M + 4 * microBSym M, microRelCell M k (j.1 == 0)
            (j.1 + 1 == (vP ea M inL inR hinR isAcceptSym q pTime x).S),
            (vP ea M inL inR hinR isAcceptSym q pTime x).wiresCellStep t ht k j.1 j.2⟩ :
              GSpec (vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars)) := by
    rw [TableauParams.stepGadgets_def]; rfl
  rw [hsplit, zipIdx_append_flatMap, zipIdx_append_flatMap]
  simp only [zi, qs, zm, zg]
  congr 1
  · congr 1
    · simp only [jd, ja, encSlot]
      congr 2; funext i
      refine (TableauParams.wiresCtrlStep_val (vP ea M inL inR hinR isAcceptSym q pTime x)
        t ht i).trans ?_
      dsimp only [wCtrlStepVal, vP, verifierTableauParams]
      by_cases h1 : i.1 < microBCtrl M
      · simp only [h1, ↓reduceIte]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : i.1 < microBCtrl M + microBSym M <;> simp only [h2, ↓reduceIte]
    · have hhd := map_finRange_zipIdx_flatMap
        (fun k : Fin M.nK ↦ (⟨microBCtrl M + 2 * microBSym M, microRelHead M k,
          (vP ea M inL inR hinR isAcceptSym q pTime x).wiresHeadCheck t (zc ht) k⟩ :
            GSpec (vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars))
        (stepStartIdx ea M inL inR hinR isAcceptSym q pTime x +
          t * (1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S) + 1) (encSlot B)
        (fun k ↦ if hk : k < M.nK then
          encodeGadget (compiledClauses (microRelHead M ⟨k, hk⟩))
            (fun i ↦ wHeadVal ⟨k, hk⟩ (x, t) i)
            ((vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars +
              (stepStartIdx ea M inL inR hinR isAcceptSym q pTime x +
                t * (1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S) +
                1 + k) * B) else [])
        fun k hk ↦ by
          simp only [hk, ↓reduceDIte, encSlot]
          congr 2; funext i
          refine (TableauParams.wiresHeadCheck_val (vP ea M inL inR hinR isAcceptSym q pTime x)
            t (zc ht) ⟨k, hk⟩ i).trans ?_
          dsimp only [wHeadVal, vP, verifierTableauParams]
          by_cases h1 : i.1 < microBCtrl M
          · simp only [h1, ↓reduceIte]
          · simp only [h1, ↓reduceIte]
            by_cases h2 : i.1 < microBCtrl M + microBSym M <;> simp only [h2, ↓reduceIte]
      rw [hhd]
      have hz : (z2 M.nK).zipIdx 0 = (z2 M.nK).map fun k ↦ (k, k.1) :=
        xz (by simp) fun i _ _ ↦ by simp
      have hfin : (z2 M.nK).flatMap (fun k ↦
          encodeGadget (compiledClauses (microRelHead M k)) (fun i ↦ wHeadVal k (x, t) i)
            ((vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars +
              (stepStartIdx ea M inL inR hinR isAcceptSym q pTime x +
                t * (1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S) +
                1 + k.1) * B)) =
          (((z2 M.nK).map id).zipIdx 0).flatMap fun q0 ↦
            encodeGadget (compiledClauses (microRelHead M q0.1)) (fun i ↦ wHeadVal q0.1 (x, t) i)
              ((vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars +
                (stepStartIdx ea M inL inR hinR isAcceptSym q pTime x +
                  t * (1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S) +
                  1 + q0.1.1) * B) := by
        rw [x6, hz, j7]
      rw [hfin]
      symm
      exact map_finRange_zipIdx_flatMap id 0 _ _ fun k hk ↦ by simp [hk]
  · rw [flatMap_const_length_zipIdx_flatMap (n := M.nK)
      (c := (vP ea M inL inR hinR isAcceptSym q pTime x).S)
      (fun k : Fin M.nK ↦
        (z2 (vP ea M inL inR hinR isAcceptSym q pTime x).S).map fun j ↦
          (⟨microBCtrl M + 4 * microBSym M, microRelCell M k (j.1 == 0)
            (j.1 + 1 == (vP ea M inL inR hinR isAcceptSym q pTime x).S),
            (vP ea M inL inR hinR isAcceptSym q pTime x).wiresCellStep t ht k j.1 j.2⟩ :
              GSpec (vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars))
      (fun _ ↦ by rw [zm, zg])
      (stepStartIdx ea M inL inR hinR isAcceptSym q pTime x +
        t * (1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S) + (1 + M.nK))
      (encSlot B)]
    refine jl fun k _ ↦ ?_
    refine map_finRange_zipIdx_flatMap
      (fun j : Fin (vP ea M inL inR hinR isAcceptSym q pTime x).S ↦
        (⟨microBCtrl M + 4 * microBSym M, microRelCell M k (j.1 == 0)
          (j.1 + 1 == (vP ea M inL inR hinR isAcceptSym q pTime x).S),
          (vP ea M inL inR hinR isAcceptSym q pTime x).wiresCellStep t ht k j.1 j.2⟩ :
            GSpec (vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars))
      (stepStartIdx ea M inL inR hinR isAcceptSym q pTime x +
        t * (1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S) +
        (1 + M.nK) + k.1 * (vP ea M inL inR hinR isAcceptSym q pTime x).S)
      (encSlot B) _ fun j hj ↦ ?_
    dsimp only [encSlot, stepCellEncItem]
    have haux_eq :
        (vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars +
          (stepStartIdx ea M inL inR hinR isAcceptSym q pTime x +
              t * (1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S) +
              (1 + M.nK) + k.1 * (vP ea M inL inR hinR isAcceptSym q pTime x).S + j) * B =
        (vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars +
          (stepStartIdx ea M inL inR hinR isAcceptSym q pTime x +
              t * (1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S) +
              1 + M.nK + k.1 * (vP ea M inL inR hinR isAcceptSym q pTime x).S + j) *
            microAuxBound M inR isAcceptSym := by
      dsimp only [B]; congr 2; omega
    have hw_eq :
        (fun i ↦ (((vP ea M inL inR hinR isAcceptSym q pTime x).wiresCellStep t ht k j hj) i).1) =
        fun i ↦ stepCellWireVal ea M inL inR hinR isAcceptSym q pTime k ((x, t), j) i := by
      funext i
      refine (TableauParams.wiresCellStep_val (vP ea M inL inR hinR isAcceptSym q pTime x)
        t ht k j hj i).trans ?_
      dsimp only [stepCellWireVal, vP, verifierTableauParams]
      by_cases hjr : j + 1 < (ea x).length + q.eval (ea x).length +
          M.maxDepth * pTime.eval ((ea x).length + q.eval (ea x).length) + 1
      · simp only [hjr, ↓reduceIte, decide_true]
      · simp only [hjr, ↓reduceIte, decide_false, q2]
    have hc1 : ∀ (z l : Bool) (w1 w2 : Fin (microBCtrl M + 4 * microBSym M) → ℕ) (a1 a2 : ℕ),
        w1 = w2 → a1 = a2 →
        encodeGadget (compiledClauses (microRelCell M k z l)) w1 a1 =
        encodeGadget (compiledClauses (microRelCell M k z l)) w2 a2 := by
      rintro z l w1 w2 a1 a2 rfl rfl; rfl
    by_cases hj0 : j = 0 <;>
      by_cases hjS : j + 1 = (vP ea M inL inR hinR isAcceptSym q pTime x).S
    · have hb0 : (j == 0) = true := beq_iff_eq.mpr hj0
      have hbS : (j + 1 == (vP ea M inL inR hinR isAcceptSym q pTime x).S) = true :=
        beq_iff_eq.mpr hjS
      rw [hb0, hbS, if_pos (decide_eq_true hj0), if_pos (decide_eq_true hjS)]
      exact hc1 true true _ _ _ _ hw_eq haux_eq
    · have hb0 : (j == 0) = true := beq_iff_eq.mpr hj0
      have hbS : (j + 1 == (vP ea M inL inR hinR isAcceptSym q pTime x).S) = false :=
        beq_false_of_ne hjS
      have hnd : ¬ (decide (j + 1 = (vP ea M inL inR hinR isAcceptSym q pTime x).S) = true) :=
        fun h ↦ hjS (of_decide_eq_true h)
      rw [hb0, hbS, if_pos (decide_eq_true hj0), if_neg hnd]
      exact hc1 true false _ _ _ _ hw_eq haux_eq
    · have hb0 : (j == 0) = false := beq_false_of_ne hj0
      have hbS : (j + 1 == (vP ea M inL inR hinR isAcceptSym q pTime x).S) = true :=
        beq_iff_eq.mpr hjS
      have hnd0 : ¬ (decide (j = 0) = true) := fun h ↦ hj0 (of_decide_eq_true h)
      rw [hb0, hbS, if_neg hnd0, if_pos (decide_eq_true hjS)]
      exact hc1 false true _ _ _ _ hw_eq haux_eq
    · have hb0 : (j == 0) = false := beq_false_of_ne hj0
      have hbS : (j + 1 == (vP ea M inL inR hinR isAcceptSym q pTime x).S) = false :=
        beq_false_of_ne hjS
      have hnd0 : ¬ (decide (j = 0) = true) := fun h ↦ hj0 (of_decide_eq_true h)
      have hndS : ¬ (decide (j + 1 = (vP ea M inL inR hinR isAcceptSym q pTime x).S) = true) :=
        fun h ↦ hjS (of_decide_eq_true h)
      rw [hb0, hbS, if_neg hnd0, if_neg hndS]
      exact hc1 false false _ _ _ _ hw_eq haux_eq

theorem computableInPolyTime_verifierTableauInstance :
    ComputableInPolyTime ea encodeThreeSAT
      (fun x ↦
        (verifierTableauParams ea M inL inR hinR isAcceptSym q pTime x).tableauInstance) := by
  let B := microAuxBound M inR isAcceptSym
  have hn : ComputableInPolyTime ea unaryUnit (fun x ↦ (ea x).length) :=
    computableInPolyTime_length ea
  have hQ := polyTime_vP_Q ea M inL inR hinR isAcceptSym q pTime
  have hT := polyTime_vP_T ea M inL inR hinR isAcceptSym q pTime
  have hS := polyTime_vP_S ea M inL inR hinR isAcceptSym q pTime
  have hRS := polyTime_vP_rowStride ea M inL inR hinR isAcceptSym q pTime
  have hN0 := polyTime_vP_numBaseVars ea M inL inR hinR isAcceptSym q pTime
  have hLenGs : ComputableInPolyTime ea unaryUnit
      (fun x ↦ (vP ea M inL inR hinR isAcceptSym q pTime x).tableauGadgets.length) :=
    (padd' (padd' (padd' (padd' (pconst' 1) (pmul' (pconst' M.nK) hS))
      (psub' hQ (pconst' 1)))
      (pmul' hT (padd' (pconst' (1 + M.nK)) (pmul' (pconst' M.nK) hS)))) (pconst' 1)).of_eq
      fun x ↦ (tableauGadgets_length_eq (vP ea M inL inR hinR isAcceptSym q pTime x)).symm
  have hHeader : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeUnaryNat ((vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars +
        (vP ea M inL inR hinR isAcceptSym q pTime x).tableauGadgets.length * B)) :=
    (padd' hN0 (pmul' hLenGs (pconst' B))).comp computableInPolyTime_encodeUnaryNat
  have hBlk0 : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeGadget (compiledClauses (microRelInitCtrl M))
        (fun i ↦ (vP ea M inL inR hinR isAcceptSym q pTime x).ctrlVar 0 i.1)
        ((vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars + 0 * B)) :=
    pencodeRel (microRelInitCtrl M)
      (fun i x ↦ (vP ea M inL inR hinR isAcceptSym q pTime x).ctrlVar 0 i.1) _
      (fun i ↦ (pconst' i.1).of_eq fun _ ↦ by simp [TableauParams.ctrlVar_def])
      (hN0.of_eq fun _ ↦ by simp)
  have hBlk1 := polyTime_block1 ea M inL inR hinR isAcceptSym q pTime
  have hBlk2 : ComputableInPolyTime ea (id : List Bool → List Bool) fun x ↦
      ((((z2 ((vP ea M inL inR hinR isAcceptSym q pTime x).Q - 1)).pmap
        (fun r hr ↦ (vP ea M inL inR hinR isAcceptSym q pTime x).witnessBlankGadget r.1 hr)
        fun r _ ↦ by have := r.2; omega).zipIdx
        (1 + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S)).flatMap (encSlot B)) := by
    let eaR := encodeProdList ea unaryUnit
    have hxR : ComputableInPolyTime eaR ea Prod.fst := pfst'
    have hrR : ComputableInPolyTime eaR unaryUnit Prod.snd := psnd'
    let wWB (p : α × ℕ) (i : Fin (microBSym M + microBSym M)) : ℕ :=
      let P := vP ea M inL inR hinR isAcceptSym q pTime p.1
      if i.1 < microBSym M then P.cellVar 0 (M.eK tm.k₀).1 ((ea p.1).length + p.2) i.1
      else P.cellVar 0 (M.eK tm.k₀).1 ((ea p.1).length + (p.2 + 1)) (i.1 - microBSym M)
    have hwWB (i : Fin (microBSym M + microBSym M)) :
        ComputableInPolyTime eaR unaryUnit (fun p ↦ wWB p i) := by
      dsimp only [wWB]
      have mkC (jF : α × ℕ → ℕ) (hjF : ComputableInPolyTime eaR unaryUnit jF) (b : ℕ) :
          ComputableInPolyTime eaR unaryUnit
            (fun p ↦ (vP ea M inL inR hinR isAcceptSym q pTime p.1).cellVar 0 (M.eK tm.k₀).1
              (jF p) b) :=
        (padd' (pconst' (microBCtrl M + microBSym M))
          (padd' (pmul' (padd' (pmul' (pconst' (M.eK tm.k₀).1) (hxR.comp hS)) hjF)
            (pconst' (microBSym M))) (pconst' b))).of_eq fun _ ↦ by
          rw [TableauParams.cellVar_def]; simp [vP]; omega
      split_ifs
      · exact mkC _ (padd' (hxR.comp hn) hrR) i.1
      · exact mkC _ (padd' (hxR.comp hn) (padd' hrR (pconst' 1))) (i.1 - microBSym M)
    have hauxWB : ComputableInPolyTime eaR unaryUnit
        (fun p : α × ℕ ↦ (vP ea M inL inR hinR isAcceptSym q pTime p.1).numBaseVars +
          (1 + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime p.1).S + p.2) * B) :=
      padd' (hxR.comp hN0)
        (pmul' (padd' (padd' (pconst' 1) (pmul' (pconst' M.nK) (hxR.comp hS))) hrR) (pconst' B))
    refine ((psub' hQ (pconst' 1)).build_flatMap_bool
      (pencodeRel (microRelWitnessBlank M) (fun i p ↦ wWB p i) _ hwWB hauxWB)).of_eq fun x ↦ ?_
    symm
    refine pmap_finRange_zipIdx_flatMap
      (fun r hr ↦ (vP ea M inL inR hinR isAcceptSym q pTime x).witnessBlankGadget r.1 hr)
      (fun r _ ↦ by have := r.2; omega)
      (1 + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S) (encSlot B) _ fun r hr ↦ ?_
    dsimp only [encSlot]; rw [TableauParams.witnessBlankGadget_def]; dsimp only
    congr 2; funext i
    rw [TableauParams.appendWires_def]
    dsimp only [wWB]
    by_cases hi : i.1 < microBSym M
    · have hi' : i.1 < microBSym (vP ea M inL inR hinR isAcceptSym q pTime x).M := hi
      rw [dif_pos hi', if_pos hi]
      refine (TableauParams.wiresCell_val (vP ea M inL inR hinR isAcceptSym q pTime x)
        0 (z5 _) _ _ _ _).trans ?_
      simp only [vP, verifierTableauParams_M, verifierTableauParams_inSyms, zm]; rfl
    · have hi' : ¬ (i.1 < microBSym (vP ea M inL inR hinR isAcceptSym q pTime x).M) := hi
      rw [dif_neg hi', if_neg hi]
      refine (TableauParams.wiresCell_val (vP ea M inL inR hinR isAcceptSym q pTime x)
        0 (z5 _) _ _ _ _).trans ?_
      simp only [vP, verifierTableauParams_M, verifierTableauParams_inSyms, zm]; rfl
  have hBlk3 := polyTime_block3 ea M inL inR hinR isAcceptSym q pTime
  let s4 (x : α) :=
    let P := vP ea M inL inR hinR isAcceptSym q pTime x
    1 + M.nK * P.S + (P.Q - 1) + P.T * (1 + M.nK + M.nK * P.S)
  have hs4 : ComputableInPolyTime ea unaryUnit s4 :=
    padd' (padd' (padd' (pconst' 1) (pmul' (pconst' M.nK) hS)) (psub' hQ (pconst' 1)))
      (pmul' hT (padd' (pconst' (1 + M.nK)) (pmul' (pconst' M.nK) hS)))
  let wAcc (x : α) (i : Fin (microBCtrl M + microBSym M)) : ℕ :=
    let P := vP ea M inL inR hinR isAcceptSym q pTime x
    if i.1 < microBCtrl M then P.ctrlVar P.T i.1
    else P.cellVar P.T (M.eK tm.k₁).1 0 (i.1 - microBCtrl M)
  have hBlk4 : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeGadget (compiledClauses (microRelAccept M isAcceptSym))
        (wAcc x) ((vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars + s4 x * B)) := by
    refine pencodeRel (microRelAccept M isAcceptSym)
      (fun i x ↦ wAcc x i) _ (fun i ↦ ?_) (padd' hN0 (pmul' hs4 (pconst' B)))
    dsimp only [wAcc]
    split_ifs
    · exact (padd' (pmul' hT hRS) (pconst' i.1)).of_eq fun _ ↦ by
        rw [TableauParams.ctrlVar_def]
    · exact (padd' (padd' (pmul' hT hRS) (pconst' (microBCtrl M + microBSym M)))
        (padd' (pmul' (pmul' (pconst' (M.eK tm.k₁).1) hS) (pconst' (microBSym M)))
          (pconst' (i.1 - microBCtrl M)))).of_eq fun _ ↦ by
        rw [TableauParams.cellVar_def]; simp [vP]; omega
  have hAll := papp' hHeader (papp' (papp' (papp' (papp' hBlk0 hBlk1) hBlk2) hBlk3) hBlk4)
  refine hAll.of_encode_eq fun x ↦ ?_
  change encodeThreeSAT (vP ea M inL inR hinR isAcceptSym q pTime x).tableauInstance = _
  rw [TableauParams.tableauInstance_def, encode_instGadgetList]
  congr 1
  have hslot_fn : (fun p : GSpec (vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars × ℕ ↦
      encodeGadget (compileBoolRel p.1.2.1).1 (fun i ↦ (p.1.2.2 i).1)
        ((vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars +
          p.2 * microAuxBound (vP ea M inL inR hinR isAcceptSym q pTime x).M
            (vP ea M inL inR hinR isAcceptSym q pTime x).inR
            (vP ea M inL inR hinR isAcceptSym q pTime x).isAcceptSym)) = encSlot B := by
    funext p; dsimp only [encSlot]; rw [compiledClauses_eq]; rfl
  rw [hslot_fn, TableauParams.tableauGadgets_def, zipIdx_append_flatMap, zipIdx_append_flatMap,
    zipIdx_append_flatMap, zipIdx_append_flatMap]
  have hcell_len : ((z2 (vP ea M inL inR hinR isAcceptSym q pTime x).M.nK).flatMap
      fun k ↦ (z2 (vP ea M inL inR hinR isAcceptSym q pTime x).S).map fun j ↦
        (vP ea M inL inR hinR isAcceptSym q pTime x).initCellGadget k j.1 j.2).length =
      M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S := by
    rw [length_flatMap_const _ _ (vP ea M inL inR hinR isAcceptSym q pTime x).S (fun _ _ ↦ by simp),
      zg]; rfl
  have hstep_len : ((z2 (vP ea M inL inR hinR isAcceptSym q pTime x).T).flatMap fun t ↦
      (vP ea M inL inR hinR isAcceptSym q pTime x).stepGadgets t.1 t.2).length =
      (vP ea M inL inR hinR isAcceptSym q pTime x).T *
        (1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S) := by
    refine (length_flatMap_const _ _
      (1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S) fun t _ ↦ ?_).trans
      (by rw [zg])
    rw [TableauParams.stepGadgets_def, qb, z9, zi,
      zm, zg,
      length_flatMap_const _ _ (vP ea M inL inR hinR isAcceptSym q pTime x).S (fun _ _ ↦ by simp),
      zg]
    simp only [vP, verifierTableauParams_M]
    omega
  simp only [zi, qs, hcell_len, km,
    zg, hstep_len, x8]
  congr 1
  · congr 1
    · congr 1
      simp only [jd, ja, encSlot]
      congr 2
  · simp only [jd, ja, encSlot]
    congr 2
    funext i
    rw [TableauParams.appendWires_def]
    dsimp only [wAcc]
    by_cases hi : i.1 < microBCtrl M
    · have hi' : i.1 < microBCtrl (vP ea M inL inR hinR isAcceptSym q pTime x).M := hi
      rw [dif_pos hi', if_pos hi]
      exact TableauParams.wiresCtrl_val (vP ea M inL inR hinR isAcceptSym q pTime x)
        (vP ea M inL inR hinR isAcceptSym q pTime x).T le_rfl ⟨i.1, hi'⟩
    · have hi' : ¬ (i.1 < microBCtrl (vP ea M inL inR hinR isAcceptSym q pTime x).M) := hi
      rw [dif_neg hi', if_neg hi]
      exact TableauParams.wiresCell_val (vP ea M inL inR hinR isAcceptSym q pTime x)
        (vP ea M inL inR hinR isAcceptSym q pTime x).T le_rfl _ 0 _ _

end TableauPolyTime

end Computability

end

end PLM51

section PLM54

section

namespace Computability

open Turing StateTransition

theorem polyTimeManyOneReducible_of_inNP_threeSAT {α αΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {L : Set α} (hL : InNP ea L) :
    PolyTimeManyOneReducible ea encodeThreeSAT L threeSATLanguage := by
  rcases inNP_iff.mp hL with ⟨q, V, hVP, hVL⟩
  rcases computableInPolyTime_iff.mp hVP with ⟨MV⟩
  let M : MicroCompiled MV.tm := compileFinTM2 MV.tm
  let inL : αΓ → Fin M.C := fun a ↦ M.inSym (MV.inputAlphabet.symm (.inl a))
  let inR : Bool → Fin M.C := fun b ↦ M.inSym (MV.inputAlphabet.symm (.inr b))
  have hinR : zu inR :=
    M.inSym_injective.comp (MV.inputAlphabet.symm.injective.comp Sum.inr_injective)
  let isAcceptSym : Fin M.C → Bool := fun c ↦
    match M.ev MV.tm.k₁ c with
    | some s => MV.outputAlphabet s
    | none => false
  let f : α → ThreeSATInstance := fun x ↦
    (verifierTableauParams ea M inL inR hinR isAcceptSym q MV.time x).tableauInstance
  refine polyTimeManyOneReducible_iff.mpr
    ⟨f, computableInPolyTime_verifierTableauInstance ea M inL inR hinR isAcceptSym q MV.time, ?_⟩
  have hrun : ∀ (x : α) (w : List Bool), w.length ≤ q.eval (ea x).length →
      let initCfg : MicroCfg (Fin M.nK) (Fin M.nPC) (Fin M.nσ) (Fin M.C) :=
        (some M.pcMain, M.vInit,
          fun k ↦ if k = M.eK MV.tm.k₀ then (ea x).map inL ++ w.map inR else [])
      let res :=
        (microStep M.prog)^[M.maxDepth * MV.time.eval ((ea x).length + q.eval (ea x).length)]
          initCfg
      res.1 = none ∧ ∃ sym, (res.2.2 (M.eK MV.tm.k₁)).head? = some sym ∧
        (isAcceptSym sym = true ↔ V (x, w) = true) := by
    intro x w hw initCfg res
    have hlen_le :
        (encodeProdList ea id (x, w)).length ≤ (ea x).length + q.eval (ea x).length := by
      simp only [encodeProdList_apply, id_eq, zi, zm]
      omega
    have hout_t : TM2OutputsInTime MV.tm
        ((encodeProdList ea id (x, w)).map MV.inputAlphabet.invFun)
        (some ((encodeBool (V (x, w))).map MV.outputAlphabet.invFun))
        (MV.time.eval ((ea x).length + q.eval (ea x).length)) :=
      (MV.outputsFun (x, w)).mono (MV.time.monotone_eval_nat hlen_le)
    have hmap : ((encodeProdList ea id (x, w)).map MV.inputAlphabet.invFun).map M.inSym =
        (ea x).map inL ++ w.map inR := by
      rw [encodeProdList_apply, id_eq, x3, x3, xx,
        xx, xx, xx]
      simp [inL, inR, x0]
    let initCfg0 : MicroCfg (Fin M.nK) (Fin M.nPC) (Fin M.nσ) (Fin M.C) :=
      (some M.pcMain, M.vInit, fun k ↦ if k = M.eK MV.tm.k₀ then
        ((encodeProdList ea id (x, w)).map MV.inputAlphabet.invFun).map M.inSym else [])
    let res0 :=
      (microStep M.prog)^[M.maxDepth * MV.time.eval ((ea x).length + q.eval (ea x).length)]
        initCfg0
    have hsim : res0.1 = none ∧ (res0.2.2 (M.eK MV.tm.k₁)).head?.bind (M.ev MV.tm.k₁) =
        ((encodeBool (V (x, w))).map MV.outputAlphabet.invFun).head? :=
      M.simulate_outputsInTime hout_t
    have hout_head : ((encodeBool (V (x, w))).map MV.outputAlphabet.invFun).head? =
        some (MV.outputAlphabet.invFun (V (x, w))) := by
      simp [encodeBool]
    rw [hout_head] at hsim
    have hres_eq : res0 = res := by
      have hm1 : initCfg0 = initCfg := by
        dsimp only [initCfg0, initCfg]; rw [hmap]
      dsimp only [res0, res]; rw [hm1]
    rw [hres_eq] at hsim
    rcases hhead : (res.2.2 (M.eK MV.tm.k₁)).head? with _ | sym
    · have hs := hsim.2; rw [hhead] at hs; cases hs
    · have hs : M.ev MV.tm.k₁ sym = some (MV.outputAlphabet.invFun (V (x, w))) := by
        have hs0 := hsim.2; rw [hhead] at hs0; exact hs0
      refine ⟨hsim.1, sym, rfl, ?_⟩
      dsimp only [isAcceptSym]
      rw [hs]
      simp [Equiv.apply_symm_apply]
  intro x
  rw [hVL x, mem_threeSATLanguage_iff]
  dsimp only [f]
  rw [TableauParams.tableauInstance_isSatisfiable_iff]
  constructor
  · rintro ⟨w, hw, hV⟩
    obtain ⟨hpc, sym, hhd, hacc⟩ := hrun x w hw
    exact ⟨w, hw, hpc, sym, hhd, hacc.mpr hV⟩
  · rintro ⟨w, hw, hpc, sym, hhd, hacc⟩
    obtain ⟨_, sym', hhd', hacc'⟩ := hrun x w hw
    have hsym : sym = sym' := q4 (hhd.symm.trans hhd')
    exact ⟨w, hw, hacc'.mp (hsym ▸ hacc)⟩

end Computability

end

end PLM54

namespace TM2Fin

open Turing Computability

section Restrict

variable {K : Type} {Γ : K → Type} {Λ σ : Type}

def pushSig : TM2.Stmt Γ Λ σ → Set (Σ k, Γ k)
  | .push k f q => Set.range (fun v => (⟨k, f v⟩ : Σ k, Γ k)) ∪ pushSig q
  | .peek _ _ q => pushSig q
  | .pop _ _ q => pushSig q
  | .load _ q => pushSig q
  | .branch _ q₁ q₂ => pushSig q₁ ∪ pushSig q₂
  | .goto _ => ∅
  | .halt => ∅

theorem pushSig_finite [Finite σ] (q : TM2.Stmt Γ Λ σ) : (pushSig q).Finite := by
  induction q with
  | push k f q ih => exact (Set.finite_range _).union ih
  | peek _ _ q ih => exact ih
  | pop _ _ q ih => exact ih
  | load _ q ih => exact ih
  | branch _ q₁ q₂ ih₁ ih₂ => exact ih₁.union ih₂
  | goto _ => exact Set.finite_empty
  | halt => exact Set.finite_empty

abbrev RΓ (P : ∀ k, Γ k → Prop) : K → Type := fun k => {x : Γ k // P k x}

def trStmt (P : ∀ k, Γ k → Prop) :
    (q : TM2.Stmt Γ Λ σ) → (∀ s ∈ pushSig q, P s.1 s.2) → TM2.Stmt (RΓ P) Λ σ
  | .push k f q, h => .push k (fun v => ⟨f v, h ⟨k, f v⟩ (Or.inl ⟨v, rfl⟩)⟩)
      (trStmt P q (fun s hs => h s (Or.inr hs)))
  | .peek k f q, h => .peek k (fun v o => f v (o.map Subtype.val)) (trStmt P q h)
  | .pop k f q, h => .pop k (fun v o => f v (o.map Subtype.val)) (trStmt P q h)
  | .load a q, h => .load a (trStmt P q h)
  | .branch c q₁ q₂, h => .branch c (trStmt P q₁ (fun s hs => h s (Or.inl hs)))
      (trStmt P q₂ (fun s hs => h s (Or.inr hs)))
  | .goto l, _ => .goto l
  | .halt, _ => .halt

def projCfg (P : ∀ k, Γ k → Prop) (c : TM2.Cfg (RΓ P) Λ σ) : TM2.Cfg Γ Λ σ :=
  ⟨c.l, c.var, fun k => (c.stk k).map Subtype.val⟩

theorem projCfg_injective (P : ∀ k, Γ k → Prop) : zu (projCfg (Λ := Λ) (σ := σ) P) := by
  intro c d h
  rcases c with ⟨l, v, S⟩
  rcases d with ⟨l', v', S'⟩
  simp only [projCfg, TM2.Cfg.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  subst h1; subst h2
  have : S = S' := funext fun k =>
    List.map_injective_iff.mpr Subtype.val_injective (congrFun h3 k)
  subst this; rfl

theorem stepAux_tr [DecidableEq K] (P : ∀ k, Γ k → Prop) (q : TM2.Stmt Γ Λ σ)
    (h : ∀ s ∈ pushSig q, P s.1 s.2) (v : σ) (S : ∀ k, List (RΓ P k)) :
    TM2.stepAux q v (fun k => (S k).map Subtype.val) =
      projCfg P (TM2.stepAux (trStmt P q h) v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [TM2.stepAux, trStmt]
    rw [← ih]
    congr 1
    funext j
    rw [k7 (fun i (x : List (RΓ P i)) => x.map Subtype.val)]
    rfl
  | peek k f q ih =>
    simp only [TM2.stepAux, trStmt]
    rw [List.head?_map]
    exact ih h _ S
  | pop k f q ih =>
    simp only [TM2.stepAux, trStmt]
    rw [List.head?_map, ← ih h _ (z0 S k (S k).tail)]
    congr 1
    funext j
    rw [k7 (fun i (x : List (RΓ P i)) => x.map Subtype.val)]
    simp [List.map_tail]
  | load a q ih =>
    simp only [TM2.stepAux, trStmt]
    exact ih h _ S
  | branch c q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, trStmt]
    cases c v
    · exact ih₂ _ _ _
    · exact ih₁ _ _ _
  | goto l => rfl
  | halt => rfl

theorem step_tr [DecidableEq K] (P : ∀ k, Γ k → Prop) (m : Λ → TM2.Stmt Γ Λ σ)
    (hm : ∀ l, ∀ s ∈ pushSig (m l), P s.1 s.2) (c : TM2.Cfg (RΓ P) Λ σ) :
    TM2.step m (projCfg P c) = (TM2.step (fun l => trStmt P (m l) (hm l)) c).map (projCfg P) := by
  rcases c with ⟨_ | l, v, S⟩
  · rfl
  · simp only [TM2.step, projCfg, jc]
    exact congrArg some (stepAux_tr P (m l) (hm l) v S)

theorem iterate_tr [DecidableEq K] (P : ∀ k, Γ k → Prop) (m : Λ → TM2.Stmt Γ Λ σ)
    (hm : ∀ l, ∀ s ∈ pushSig (m l), P s.1 s.2) (n : ℕ) (c : TM2.Cfg (RΓ P) Λ σ) :
    (flip bind (TM2.step m))^[n] (some (projCfg P c)) =
      ((flip bind (TM2.step (fun l => trStmt P (m l) (hm l))))^[n] (some c)).map (projCfg P) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [za, za]
    change (flip bind (TM2.step m))^[n] (TM2.step m (projCfg P c)) =
      ((flip bind (TM2.step (fun l => trStmt P (m l) (hm l))))^[n]
        (TM2.step (fun l => trStmt P (m l) (hm l)) c)).map (projCfg P)
    rw [step_tr P m hm c]
    rcases TM2.step (fun l => trStmt P (m l) (hm l)) c with _ | c'
    · simp only [Option.map_none]
      clear ih
      induction n with
      | zero => rfl
      | succ n ihn =>
        rw [za, za]
        exact ihn
    · exact ih c'

end Restrict

def reach (tm : FinTM2) : ∀ k, tm.Γ k → Prop :=
  fun k x => k = tm.k₀ ∨ k = tm.k₁ ∨ (⟨k, x⟩ : Σ k, tm.Γ k) ∈ ⋃ l, pushSig (tm.m l)

theorem reach_push (tm : FinTM2) (l : tm.Λ) : ∀ s ∈ pushSig (tm.m l), reach tm s.1 s.2 :=
  fun s hs => Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨l, hs⟩))

noncomputable abbrev restrictTM (tm : FinTM2) : FinTM2 :=
  letI := tm.kDecidableEq
  letI := tm.kFin
  letI := tm.ΛFin
  letI := tm.σFin
  letI : Fintype (RΓ (reach tm) tm.k₀) := by letI := tm.Γk₀Fin; exact zz _
  { K := tm.K, k₀ := tm.k₀, k₁ := tm.k₁, Γ := RΓ (reach tm), Λ := tm.Λ, main := tm.main,
    σ := tm.σ, initialState := tm.initialState,
    m := fun l => trStmt (reach tm) (tm.m l) (reach_push tm l) }

theorem restrictTM_finite (tm : FinTM2) [Finite (tm.Γ tm.k₁)] (k : tm.K) :
    Finite ((restrictTM tm).Γ k) := by
  letI := tm.σFin
  letI := tm.ΛFin
  change Finite {x : tm.Γ k // reach tm k x}
  by_cases h0 : k = tm.k₀
  · subst h0
    letI := tm.Γk₀Fin
    exact Subtype.finite
  by_cases h1 : k = tm.k₁
  · subst h1
    exact Subtype.finite
  have hfin : (⋃ l, pushSig (tm.m l)).Finite := Set.finite_iUnion fun l => pushSig_finite _
  have : Finite (⋃ l, pushSig (tm.m l)) := hfin.to_subtype
  refine Finite.of_injective
    (fun x : {x : tm.Γ k // reach tm k x} =>
      (⟨⟨k, x.1⟩, (x.2.resolve_left h0).resolve_left h1⟩ : (⋃ l, pushSig (tm.m l)))) ?_
  intro x y hxy
  have := congrArg (fun z : (⋃ l, pushSig (tm.m l)) => z.1) hxy
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at this
  exact Subtype.ext this

theorem projCfg_initList (tm : FinTM2) (L : List ((restrictTM tm).Γ (restrictTM tm).k₀)) :
    projCfg (reach tm) (initList (restrictTM tm) L) = initList tm (L.map Subtype.val) := by
  letI := tm.kDecidableEq
  change (⟨some tm.main, tm.initialState, fun k => ((initList (restrictTM tm) L).stk k).map Subtype.val⟩ :
    TM2.Cfg tm.Γ tm.Λ tm.σ) = ⟨some tm.main, tm.initialState, (initList tm (L.map Subtype.val)).stk⟩
  congr 1
  funext k
  change x9 Subtype.val (dite (k = tm.k₀) _ _) = dite (k = tm.k₀) _ _
  by_cases hk : k = tm.k₀
  · subst hk
    rw [dif_pos rfl, dif_pos rfl]
    rfl
  · rw [dif_neg hk, dif_neg hk]
    rfl

theorem projCfg_haltList (tm : FinTM2) (L : List ((restrictTM tm).Γ (restrictTM tm).k₁)) :
    projCfg (reach tm) (haltList (restrictTM tm) L) = haltList tm (L.map Subtype.val) := by
  letI := tm.kDecidableEq
  change (⟨none, tm.initialState, fun k => ((haltList (restrictTM tm) L).stk k).map Subtype.val⟩ :
    TM2.Cfg tm.Γ tm.Λ tm.σ) = ⟨none, tm.initialState, (haltList tm (L.map Subtype.val)).stk⟩
  congr 1
  funext k
  change x9 Subtype.val (dite (k = tm.k₁) _ _) = dite (k = tm.k₁) _ _
  by_cases hk : k = tm.k₁
  · subst hk
    rw [dif_pos rfl, dif_pos rfl]
    rfl
  · rw [dif_neg hk, dif_neg hk]
    rfl

theorem finitize {α β αΓ βΓ : Type} [Finite βΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} (M : TM2ComputableInPolyTime ea eb f) :
    ∃ M' : TM2ComputableInPolyTime ea eb f, ∀ k, Finite (M'.tm.Γ k) := by
  let tm := M.tm
  haveI : Finite (tm.Γ tm.k₁) := Finite.of_equiv _ M.outputAlphabet.symm
  let inA : (restrictTM tm).Γ (restrictTM tm).k₀ ≃ αΓ :=
    (Equiv.subtypeUnivEquiv (fun _ => Or.inl rfl)).trans M.inputAlphabet
  let outA : (restrictTM tm).Γ (restrictTM tm).k₁ ≃ βΓ :=
    (Equiv.subtypeUnivEquiv (fun _ => Or.inr (Or.inl rfl))).trans M.outputAlphabet
  refine ⟨⟨⟨restrictTM tm, inA, outA⟩, M.time, fun a => ?_⟩, restrictTM_finite tm⟩
  have hM := M.outputsFun a
  have hin : (x9 inA.invFun (ea a)).map Subtype.val = x9 M.inputAlphabet.invFun (ea a) := by
    simp only [xx]; rfl
  have hout : (x9 outA.invFun (eb (f a))).map Subtype.val =
      x9 M.outputAlphabet.invFun (eb (f a)) := by
    simp only [xx]; rfl
  letI := tm.kDecidableEq
  have hiter := iterate_tr (reach tm) tm.m (reach_push tm) hM.steps (initList (restrictTM tm) (x9 inA.invFun (ea a)))
  rw [projCfg_initList, hin] at hiter
  have hev := hM.evals_in_steps
  change (flip bind (TM2.step tm.m))^[hM.steps] (some (initList tm _)) = _ at hev
  rw [hiter] at hev
  refine ⟨⟨hM.steps, ?_⟩, hM.steps_le_m⟩
  change (flip bind (TM2.step (fun l => trStmt (reach tm) (tm.m l) (reach_push tm l))))^[hM.steps]
    (some (initList (restrictTM tm) (x9 inA.invFun (ea a)))) =
    some (haltList (restrictTM tm) (x9 outA.invFun (eb (f a))))
  have hh : jv (haltList tm) (some (x9 M.outputAlphabet.invFun (eb (f a)))) =
      jv (projCfg (reach tm)) (some (haltList (restrictTM tm) (x9 outA.invFun (eb (f a))))) := by
    change some (haltList tm _) = some (projCfg (reach tm) (haltList (restrictTM tm) _))
    rw [projCfg_haltList, hout]
    rfl
  exact Option.map_injective (projCfg_injective (reach tm)) (hev.trans hh)

end TM2Fin

namespace P156

open Computability Turing

section Comb

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

theorem qfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

theorem qsnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

theorem qconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ => b) := computableInPolyTime_const ea eb b

theorem qadd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x => f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

theorem qmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x => f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

theorem qsub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x => f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

theorem qdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x => f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

theorem qmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x => f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

theorem qle {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x => decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

theorem qlt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x => decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

theorem qeq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x => decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

end Comb

section Leq

variable {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}

end Leq

end P156

namespace P156

open Computability Turing

theorem polyTime_of_cpt {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    (h : ComputableInPolyTime ea eb f) : OMA.S_mo_156324.PolyTime ea eb f := by
  obtain ⟨M⟩ := h
  exact TM2Fin.finitize M

theorem cpt_of_polyTime {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    (h : OMA.S_mo_156324.PolyTime ea eb f) : ComputableInPolyTime ea eb f :=
  let ⟨M, _⟩ := h; ⟨M⟩

end P156

namespace P156

open Computability Turing

theorem cpt_encodePair :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      OMA.S_mo_156324.encodePair id := by
  have h1 : ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      (id : List Bool → List Bool) Prod.fst := computableInPolyTime_fst _ _
  have h2 : ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      (id : List Bool → List Bool) Prod.snd := computableInPolyTime_snd _ _
  have hlen : ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      unaryUnit (fun p : List Bool × List Bool => p.1.length) :=
    h1.comp (computableInPolyTime_length (id : List Bool → List Bool))
  have hrep := PaperLib.Computability.polyTime_list_replicate hlen
    (computableInPolyTime_const _ encodeBool true)
  have hf := PaperLib.Computability.polyTime_list_append
    (PaperLib.Computability.polyTime_list_append
      (PaperLib.Computability.polyTime_list_append hrep
        (computableInPolyTime_const _ (id : List Bool → List Bool) [false])) h1) h2
  exact hf.of_encode_eq fun p => rfl

theorem inNP_paper_of_stmt {P : List Bool → Prop} (h : OMA.S_mo_156324.InNP P) :
    Computability.InNP (id : List Bool → List Bool) {x | P x} := by
  obtain ⟨bound, verify, hV, hiff⟩ := h
  refine ⟨bound, verify, ?_, fun x => hiff x⟩
  have hV' : ComputableInPolyTime OMA.S_mo_156324.encodePair encodeBool verify := cpt_of_polyTime hV
  exact (cpt_encodePair.comp hV').of_eq fun p => rfl

theorem npHard_of_threeSAT {L : List Bool → Prop}
    (h : PolyTimeManyOneReducible encodeThreeSAT (id : List Bool → List Bool) threeSATLanguage
      {x | L x}) : OMA.S_mo_156324.NPHard L := by
  intro P hP
  obtain ⟨f, hf, hfL⟩ := (polyTimeManyOneReducible_of_inNP_threeSAT (inNP_paper_of_stmt hP)).trans h
  exact ⟨f, polyTime_of_cpt hf, fun x => hfL x⟩

end P156

namespace P156

open Computability Turing

section L

variable {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {S : α → List Bool} {n : α → ℕ}

abbrev E1 (ea : α → List αΓ) := encodeProdList ea unaryUnit

section Lift

variable (hS : ComputableInPolyTime ea id S) (hn : ComputableInPolyTime ea unaryUnit n)

include hS hn

end Lift

end L

end P156

namespace P156

open OMA.S_mo_156324

theorem dm {n i j : ℕ} (hj : j < n) : (i * n + j) / n = i ∧ (i * n + j) % n = j := by
  refine ⟨?_, ?_⟩
  · rw [j9, Nat.add_mul_div_right _ _ (by omega), qa hj, x8]
  · rw [j9, Nat.add_mul_mod_self_right, xq hj]

section Fr

variable (x w : List Bool)

end Fr

theorem list_ext_getD {L L' : List Bool} (hl : L.length = L'.length)
    (h : ∀ k < L.length, L.getD k false = L'.getD k false) : L = L' := by
  apply xz hl
  intro k h1 h2
  have := h k h1
  rwa [jf _ _ h1, jf _ _ h2] at this

theorem mat_ext {n : ℕ} {L L' : List Bool} (hl : L.length = n * n) (hl' : L'.length = n * n)
    (h : ∀ i j, i < n → j < n → L.getD (i * n + j) false = L'.getD (i * n + j) false) : L = L' := by
  apply list_ext_getD (hl.trans hl'.symm)
  intro k hk
  rw [hl] at hk
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp at hk
    · exact h0
  have hi : k / n < n := Nat.div_lt_of_lt_mul hk
  have hj : k % n < n := jw _ hn
  have hk' : k / n * n + k % n = k := Nat.div_add_mod' k n
  have := h (k / n) (k % n) hi hj
  rwa [hk'] at this

end P156

namespace P156

open Computability Turing

section L

variable {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {X : α → List Bool}

end L

end P156

open private OMA.R_mo_156324_R1.Wire OMA.R_mo_156324_R1.Ports OMA.R_mo_156324_R1.Vertices
  OMA.R_mo_156324_R1.Loopless OMA.R_mo_156324_R1.encodeWire OMA.R_mo_156324_R1.expandedGraph
  OMA.R_mo_156324_R1.expansion OMA.R_mo_156324_R1.vertexIndex from OMAReductions.R_mo_156324_R1

namespace P156

open OMA.S_mo_156324

abbrev RWire (n : ℕ) := OMA.R_mo_156324_R1.Wire n

theorem flatMap_getElem? {α β : Type} (f : α → List β) (c : ℕ) (hc : ∀ a, (f a).length = c) (L : List α) :
    ∀ (k j : ℕ), j < c → (L.flatMap f)[k * c + j]? = L[k]?.bind (fun a => (f a)[j]?) := by
  induction L with
  | nil => intro k j _; simp
  | cons a L ih =>
    intro k j hj
    cases k with
    | zero =>
      simp only [zt, zero_mul, zero_add, List.getElem?_cons_zero, qh]
      rw [x7 (by rw [hc]; exact hj)]
    | succ k =>
      simp only [zt, k2]
      rw [zv (by rw [hc, xw]; omega), hc,
        show (k + 1) * c + j - c = k * c + j by rw [xw]; omega]
      exact ih k j hj

def ptE (n : ℕ) : Fin (2 * n) ≃ Fin n × Bool where
  toFun p := (⟨p.val / 2, by omega⟩, decide (p.val % 2 = 1))
  invFun q := ⟨q.1.val * 2 + q.2.toNat, by have := q.1.2; have := Bool.toNat_le q.2; omega⟩
  left_inv p := by
    apply Fin.ext
    rcases Nat.mod_two_eq_zero_or_one p.val with h | h <;> simp [h] <;> omega
  right_inv q := by
    rcases q with ⟨i, b⟩
    cases b <;> simp <;> apply Fin.ext <;> simp <;> omega

theorem ptE_val (n : ℕ) (p : Fin (2 * n)) : ((ptE n p).1.val * 2 + (ptE n p).2.toNat) = p.val := by
  have := congrArg Fin.val ((ptE n).symm_apply_apply p)
  exact this

theorem ports_getElem? (n : ℕ) (p : Fin (2 * n)) :
    ((z2 n).flatMap (fun i => [(i, false), (i, true)]))[p.val]? = some (ptE n p) := by
  have hp := ptE_val n p
  rw [← hp, flatMap_getElem? _ 2 (fun _ => rfl) _ _ _ (by have := Bool.toNat_le (ptE n p).2; omega)]
  rw [zj (by rw [zg]; exact (ptE n p).1.2), qh]
  simp only [k6, Fin.cast_mk, Fin.eta]
  cases h : (ptE n p).2 <;> simp [h]
  · exact (Prod.ext rfl h.symm)
  · exact (Prod.ext rfl h.symm)

theorem length_ports (n : ℕ) :
    ((z2 n).flatMap (fun i => [(i, false), (i, true)])).length = 2 * n := by
  simp [qz]
  omega

theorem encodeWire_getD {n : ℕ} (w : RWire n) (p q : Fin (2 * n)) :
    (OMA.R_mo_156324_R1.encodeWire w).getD (p.val * (2 * n) + q.val) false =
      decide (w (ptE n p) = ptE n q) := by
  unfold OMA.R_mo_156324_R1.encodeWire
  simp only
  rw [zw, flatMap_getElem? _ (2 * n) (fun _ => by rw [zm, length_ports]) _ _ _
    q.2, ports_getElem? n p, qh, jm, ports_getElem? n q]
  rfl

theorem length_encodeWire {n : ℕ} (w : RWire n) :
    (OMA.R_mo_156324_R1.encodeWire w).length = 2 * n * (2 * n) := by
  unfold OMA.R_mo_156324_R1.encodeWire
  simp only [qz, zm, length_ports]
  simp
  ring

end P156

namespace P156

structure Inst where
  numVars : ℕ
  clauses : List (Fin numVars × Fin numVars × Fin numVars)

def Inst.Feasible (Φ : Inst) : Prop :=
  ∃ τ : Fin Φ.numVars → Bool, ∀ c ∈ Φ.clauses, ¬ (τ c.1 = τ c.2.1 ∧ τ c.2.1 = τ c.2.2)

section Ring

variable (Φ : Inst)

abbrev nc : ℕ := Φ.clauses.length

def var (o : Fin (nc Φ * 3)) : Fin Φ.numVars :=
  let p := finProdFinEquiv.symm o
  let c := Φ.clauses.get p.1
  ![c.1, c.2.1, c.2.2] p.2

def aft (x : Fin Φ.numVars) (o : Fin (nc Φ * 3)) : Finset (Fin (nc Φ * 3)) :=
  q7.filter (fun o' => o < o' ∧ var Φ o' = x)

def bef (x : Fin Φ.numVars) (o : Fin (nc Φ * 3)) : Finset (Fin (nc Φ * 3)) :=
  q7.filter (fun o' => o' < o ∧ var Φ o' = x)

def occ (x : Fin Φ.numVars) : Finset (Fin (nc Φ * 3)) := q7.filter (fun o' => var Φ o' = x)

def succx (x : Fin Φ.numVars) (o : Fin (nc Φ * 3)) : Fin (nc Φ * 3) :=
  if h : (aft Φ x o).Nonempty then (aft Φ x o).min' h
  else if h' : (occ Φ x).Nonempty then (occ Φ x).min' h' else o

def predx (x : Fin Φ.numVars) (o : Fin (nc Φ * 3)) : Fin (nc Φ * 3) :=
  if h : (bef Φ x o).Nonempty then (bef Φ x o).max' h
  else if h' : (occ Φ x).Nonempty then (occ Φ x).max' h' else o

def succ (o : Fin (nc Φ * 3)) : Fin (nc Φ * 3) := succx Φ (var Φ o) o

def pred (o : Fin (nc Φ * 3)) : Fin (nc Φ * 3) := predx Φ (var Φ o) o

theorem mem_occ (o : Fin (nc Φ * 3)) : o ∈ occ Φ (var Φ o) := by simp [occ]

theorem var_succx (x) (o : Fin (nc Φ * 3)) (hx : var Φ o = x) : var Φ (succx Φ x o) = x := by
  unfold succx
  split_ifs with h h'
  · exact (z3.mp (q5 (aft Φ x o) h)).2.2
  · exact (z3.mp (q5 (occ Φ x) h')).2
  · exact hx

theorem var_predx (x) (o : Fin (nc Φ * 3)) (hx : var Φ o = x) : var Φ (predx Φ x o) = x := by
  unfold predx
  split_ifs with h h'
  · exact (z3.mp (qw (bef Φ x o) h)).2.2
  · exact (z3.mp (qw (occ Φ x) h')).2
  · exact hx

theorem var_succ (o : Fin (nc Φ * 3)) : var Φ (succ Φ o) = var Φ o := var_succx Φ _ o rfl

theorem var_pred (o : Fin (nc Φ * 3)) : var Φ (pred Φ o) = var Φ o := var_predx Φ _ o rfl

theorem predx_succx (x) (o : Fin (nc Φ * 3)) (hx : var Φ o = x) : predx Φ x (succx Φ x o) = o := by
  have ho : o ∈ occ Φ x := by simp [occ, hx]
  have hne : (occ Φ x).Nonempty := ⟨o, ho⟩
  by_cases h1 : (aft Φ x o).Nonempty
  · have hs : succx Φ x o = (aft Φ x o).min' h1 := by simp [succx, h1]
    have hm := z3.mp ((q5 (aft Φ x o) h1))
    have hb : (bef Φ x (succx Φ x o)).Nonempty := ⟨o, by
      simp only [bef, z3, zf, true_and]; rw [hs]; exact ⟨hm.2.1, hx⟩⟩
    simp only [predx, hb, dif_pos]
    apply le_antisymm
    · apply jx
      intro y hy
      simp only [bef, z3, zf, true_and] at hy
      by_contra hc
      push Not at hc
      have := xb (aft Φ x o) y (by simp [aft, hc, hy.2])
      rw [← hs] at this
      exact absurd (lt_of_lt_of_le hy.1 this) (lt_irrefl _)
    · apply qq
      simp only [bef, z3, zf, true_and]; rw [hs]; exact ⟨hm.2.1, hx⟩
  · have hs : succx Φ x o = (occ Φ x).min' hne := by simp [succx, h1, hne]
    have hb : ¬ (bef Φ x (succx Φ x o)).Nonempty := by
      rintro ⟨y, hy⟩
      simp only [bef, z3, zf, true_and] at hy
      have := xb (occ Φ x) y (by simp [occ, hy.2])
      rw [← hs] at this
      exact absurd (lt_of_lt_of_le hy.1 this) (lt_irrefl _)
    simp only [predx, hb, hne, dif_neg, dif_pos, not_false_eq_true]
    apply le_antisymm
    · apply jx
      intro y hy
      by_contra hc
      push Not at hc
      exact h1 ⟨y, by simp only [aft, z3, zf, true_and]; exact ⟨hc, by simpa [occ] using hy⟩⟩
    · exact qq _ _ ho

theorem succx_predx (x) (o : Fin (nc Φ * 3)) (hx : var Φ o = x) : succx Φ x (predx Φ x o) = o := by
  have ho : o ∈ occ Φ x := by simp [occ, hx]
  have hne : (occ Φ x).Nonempty := ⟨o, ho⟩
  by_cases h1 : (bef Φ x o).Nonempty
  · have hs : predx Φ x o = (bef Φ x o).max' h1 := by simp [predx, h1]
    have hm := z3.mp ((qw (bef Φ x o) h1))
    have hb : (aft Φ x (predx Φ x o)).Nonempty := ⟨o, by
      simp only [aft, z3, zf, true_and]; rw [hs]; exact ⟨hm.2.1, hx⟩⟩
    simp only [succx, hb, dif_pos]
    apply le_antisymm
    · apply xb
      simp only [aft, z3, zf, true_and]; rw [hs]; exact ⟨hm.2.1, hx⟩
    · apply jy
      intro y hy
      simp only [aft, z3, zf, true_and] at hy
      by_contra hc
      push Not at hc
      have := qq (bef Φ x o) y (by simp [bef, hc, hy.2])
      rw [← hs] at this
      exact absurd (lt_of_le_of_lt this hy.1) (lt_irrefl _)
  · have hs : predx Φ x o = (occ Φ x).max' hne := by simp [predx, h1, hne]
    have hb : ¬ (aft Φ x (predx Φ x o)).Nonempty := by
      rintro ⟨y, hy⟩
      simp only [aft, z3, zf, true_and] at hy
      have := qq (occ Φ x) y (by simp [occ, hy.2])
      rw [← hs] at this
      exact absurd (lt_of_le_of_lt this hy.1) (lt_irrefl _)
    simp only [succx, hb, hne, dif_neg, dif_pos, not_false_eq_true]
    apply le_antisymm
    · exact xb _ _ ho
    · apply jy
      intro y hy
      by_contra hc
      push Not at hc
      exact h1 ⟨y, by simp only [bef, z3, zf, true_and]; exact ⟨hc, by simpa [occ] using hy⟩⟩

theorem pred_succ (o : Fin (nc Φ * 3)) : pred Φ (succ Φ o) = o := by
  unfold pred
  rw [var_succ]
  exact predx_succx Φ _ o rfl

theorem succ_pred (o : Fin (nc Φ * 3)) : succ Φ (pred Φ o) = o := by
  unfold succ
  rw [var_pred]
  exact succx_predx Φ _ o rfl

theorem pred_lt (o : Fin (nc Φ * 3)) (h : ∃ o', o' < o ∧ var Φ o' = var Φ o) : pred Φ o < o := by
  have hn : (bef Φ (var Φ o) o).Nonempty := by
    obtain ⟨y, hy⟩ := h
    exact ⟨y, by simp [bef, hy]⟩
  simp only [pred, predx, hn, dif_pos]
  exact (z3.mp (qw _ hn)).2.1

end Ring

end P156

namespace P156

structure S3 where
  numVars : ℕ
  clauses : List ((Fin numVars × Bool) × (Fin numVars × Bool) × (Fin numVars × Bool))

def S3.Sat (F : S3) : Prop :=
  ∃ τ : Fin F.numVars → Bool, ∀ c ∈ F.clauses, τ c.1.1 = c.1.2 ∨ τ c.2.1.1 = c.2.1.2 ∨ τ c.2.2.1 = c.2.2.2

section

variable (F : S3)

abbrev nv : ℕ := 2 * F.numVars + 2 * F.clauses.length + 1

def mP (x : Fin F.numVars) : Fin (nv F) := ⟨x.val, by unfold nv; omega⟩

def vN (x : Fin F.numVars) : Fin (nv F) := ⟨F.numVars + x.val, by unfold nv; omega⟩

def vY (j : Fin F.clauses.length) : Fin (nv F) := ⟨2 * F.numVars + j.val, by unfold nv; omega⟩

def vY' (j : Fin F.clauses.length) : Fin (nv F) := ⟨2 * F.numVars + F.clauses.length + j.val, by unfold nv; omega⟩

def vZ : Fin (nv F) := ⟨2 * F.numVars + 2 * F.clauses.length, by unfold nv; omega⟩

def vL (l : Fin F.numVars × Bool) : Fin (nv F) := if l.2 then mP F l.1 else vN F l.1

def cl3 (j : Fin F.clauses.length) : List (Fin (nv F) × Fin (nv F) × Fin (nv F)) :=
  [(vL F (F.clauses.get j).1, vL F (F.clauses.get j).2.1, vY F j),
   (vY' F j, vL F (F.clauses.get j).2.2, vZ F), (vY F j, vY' F j, vY' F j)]

def toM : Inst where
  numVars := nv F
  clauses := (z2 F.numVars).map (fun x => (mP F x, vN F x, vN F x)) ++
    (z2 F.clauses.length).flatMap (cl3 F)

end

theorem nae_not {a b c : Bool} : ¬ ((!a) = (!b) ∧ (!b) = (!c)) ↔ ¬ (a = b ∧ b = c) := by
  cases a <;> cases b <;> cases c <;> decide

theorem mem_cl3 (F : S3) (j : Fin F.clauses.length) {c} (hc : c ∈ cl3 F j) : c ∈ (toM F).clauses :=
  k5 _ (xl.mpr ⟨j, zs j, hc⟩)

theorem mem_cons (F : S3) (x : Fin F.numVars) : (mP F x, vN F x, vN F x) ∈ (toM F).clauses :=
  ka _ (xh.mpr ⟨x, zs x, rfl⟩)

theorem toM_sound (F : S3) (h : (toM F).Feasible) : F.Sat := by
  obtain ⟨σ0, hσ0⟩ := h

  obtain ⟨σ, hσ, hz⟩ : ∃ σ : Fin (nv F) → Bool,
      (∀ c ∈ (toM F).clauses, ¬ (σ c.1 = σ c.2.1 ∧ σ c.2.1 = σ c.2.2)) ∧ σ (vZ F) = false := by
    by_cases hz : σ0 (vZ F) = false
    · exact ⟨σ0, hσ0, hz⟩
    · exact ⟨fun v => !σ0 v, fun c hc => nae_not.mpr (hσ0 c hc), by simpa using hz⟩
  have hN : ∀ x, σ (vN F x) = !σ (mP F x) := by
    intro x
    have := hσ _ (mem_cons F x)
    revert this; cases σ (mP F x) <;> cases σ (vN F x) <;> simp
  have hL : ∀ l : Fin F.numVars × Bool, σ (vL F l) = (σ (mP F l.1) == l.2) := by
    rintro ⟨x, s⟩
    cases s <;> simp [vL, hN]
  refine ⟨fun x => σ (mP F x), fun c hc => ?_⟩
  obtain ⟨j, rfl⟩ := ki.mp hc
  have h1 := hσ _ (mem_cl3 F j
    (c := (vL F (F.clauses.get j).1, vL F (F.clauses.get j).2.1, vY F j)) (by simp [cl3]))
  have h2 := hσ _ (mem_cl3 F j (c := (vY' F j, vL F (F.clauses.get j).2.2, vZ F)) (by simp [cl3]))
  have h3 := hσ _ (mem_cl3 F j (c := (vY F j, vY' F j, vY' F j)) (by simp [cl3]))
  simp only [hL, hz] at h1 h2 h3
  show σ (mP F _) = _ ∨ σ (mP F _) = _ ∨ σ (mP F _) = _
  revert h1 h2 h3
  cases σ (mP F (F.clauses.get j).1.1) <;> cases (F.clauses.get j).1.2 <;>
    cases σ (mP F (F.clauses.get j).2.1.1) <;> cases (F.clauses.get j).2.1.2 <;>
    cases σ (mP F (F.clauses.get j).2.2.1) <;> cases (F.clauses.get j).2.2.2 <;>
    cases σ (vY F j) <;> cases σ (vY' F j) <;> simp

def sigN (F : S3) (τ : Fin F.numVars → Bool) (v : ℕ) : Bool :=
  if h : v < F.numVars then τ ⟨v, h⟩
  else if h2 : v < 2 * F.numVars then !τ ⟨v - F.numVars, by omega⟩
  else if h3 : v < 2 * F.numVars + F.clauses.length then
    !((τ (F.clauses.get ⟨v - 2 * F.numVars, by omega⟩).1.1 == (F.clauses.get ⟨v - 2 * F.numVars, by omega⟩).1.2) ||
      (τ (F.clauses.get ⟨v - 2 * F.numVars, by omega⟩).2.1.1 == (F.clauses.get ⟨v - 2 * F.numVars, by omega⟩).2.1.2))
  else if h4 : v < 2 * F.numVars + 2 * F.clauses.length then
    ((τ (F.clauses.get ⟨v - 2 * F.numVars - F.clauses.length, by omega⟩).1.1 ==
        (F.clauses.get ⟨v - 2 * F.numVars - F.clauses.length, by omega⟩).1.2) ||
      (τ (F.clauses.get ⟨v - 2 * F.numVars - F.clauses.length, by omega⟩).2.1.1 ==
        (F.clauses.get ⟨v - 2 * F.numVars - F.clauses.length, by omega⟩).2.1.2))
  else false

def sig (F : S3) (τ : Fin F.numVars → Bool) (v : Fin (nv F)) : Bool := sigN F τ v.val

theorem toM_complete (F : S3) (h : F.Sat) : (toM F).Feasible := by
  obtain ⟨τ, hτ⟩ := h
  have sP : ∀ x, sig F τ (mP F x) = τ x := by
    intro x
    show sigN F τ x.val = _
    rw [sigN, dif_pos x.isLt]
  have sN : ∀ x, sig F τ (vN F x) = !τ x := by
    intro x
    have hx := x.isLt
    show sigN F τ (F.numVars + x.val) = _
    rw [sigN, dif_neg (by omega), dif_pos (by omega)]
    congr 2
    ext; simp
  have sL : ∀ l : Fin F.numVars × Bool, sig F τ (vL F l) = (τ l.1 == l.2) := by
    rintro ⟨x, b⟩
    cases b <;> simp [vL, sP, sN]
  have sY : ∀ j : Fin F.clauses.length, sig F τ (vY F j) =
      !((τ (F.clauses.get j).1.1 == (F.clauses.get j).1.2) || (τ (F.clauses.get j).2.1.1 == (F.clauses.get j).2.1.2)) := by
    intro j
    have hj := j.isLt
    show sigN F τ (2 * F.numVars + j.val) = _
    rw [sigN, dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
    have : (⟨2 * F.numVars + j.val - 2 * F.numVars, by omega⟩ : Fin F.clauses.length) = j := by ext; simp
    rw [this]
  have sY' : ∀ j : Fin F.clauses.length, sig F τ (vY' F j) =
      ((τ (F.clauses.get j).1.1 == (F.clauses.get j).1.2) || (τ (F.clauses.get j).2.1.1 == (F.clauses.get j).2.1.2)) := by
    intro j
    have hj := j.isLt
    show sigN F τ (2 * F.numVars + F.clauses.length + j.val) = _
    rw [sigN, dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
    have : (⟨2 * F.numVars + F.clauses.length + j.val - 2 * F.numVars - F.clauses.length, by omega⟩ :
        Fin F.clauses.length) = j := by ext; simp only; omega
    rw [this]
  have sZ : sig F τ (vZ F) = false := by
    show sigN F τ (2 * F.numVars + 2 * F.clauses.length) = _
    rw [sigN, dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
  refine ⟨sig F τ, fun c hc => ?_⟩
  rcases xg.mp hc with hc | hc
  · obtain ⟨x, -, rfl⟩ := xh.mp hc
    show ¬ (sig F τ (mP F x) = sig F τ (vN F x) ∧ sig F τ (vN F x) = sig F τ (vN F x))
    rw [sP, sN]
    cases τ x <;> simp
  · obtain ⟨j, -, hj⟩ := xl.mp hc
    have hsat := hτ _ (List.get_mem F.clauses j)
    have hj' : c = (vL F (F.clauses.get j).1, vL F (F.clauses.get j).2.1, vY F j) ∨
        c = (vY' F j, vL F (F.clauses.get j).2.2, vZ F) ∨ c = (vY F j, vY' F j, vY' F j) := by
      unfold cl3 at hj
      rcases xe.mp hj with h | hj
      · exact Or.inl h
      rcases xe.mp hj with h | hj
      · exact Or.inr (Or.inl h)
      exact Or.inr (Or.inr (xu.mp hj))
    rcases hj' with rfl | rfl | rfl
    · show ¬ (sig F τ (vL F _) = sig F τ (vL F _) ∧ sig F τ (vL F _) = sig F τ (vY F j))
      rw [sL, sL, sY]
      cases τ (F.clauses.get j).1.1 <;> cases (F.clauses.get j).1.2 <;>
        cases τ (F.clauses.get j).2.1.1 <;> cases (F.clauses.get j).2.1.2 <;> simp
    · show ¬ (sig F τ (vY' F j) = sig F τ (vL F _) ∧ sig F τ (vL F _) = sig F τ (vZ F))
      rw [sL, sY', sZ]
      revert hsat
      cases τ (F.clauses.get j).1.1 <;> cases (F.clauses.get j).1.2 <;>
        cases τ (F.clauses.get j).2.1.1 <;> cases (F.clauses.get j).2.1.2 <;>
        cases τ (F.clauses.get j).2.2.1 <;> cases (F.clauses.get j).2.2.2 <;> simp
    · show ¬ (sig F τ (vY F j) = sig F τ (vY' F j) ∧ sig F τ (vY' F j) = sig F τ (vY' F j))
      rw [sY, sY']
      cases (τ (F.clauses.get j).1.1 == (F.clauses.get j).1.2) <;>
        cases (τ (F.clauses.get j).2.1.1 == (F.clauses.get j).2.1.2) <;> simp

theorem toM_iff (F : S3) : (toM F).Feasible ↔ F.Sat := ⟨toM_sound F, toM_complete F⟩

end P156

namespace P156

open Computability Turing

def toS3 (F : ThreeSATInstance) : S3 := ⟨F.numVars, F.clauses⟩

def lv (F : ThreeSATInstance) (p : Bool) (v : ℕ) : ℕ := if p then v else F.numVars + v

def varN (F : ThreeSATInstance) (o : ℕ) : ℕ :=
  if decide (o / 3 < F.numVars) then
    (if decide (o % 3 = 0) then o / 3 else F.numVars + o / 3)
  else if decide ((o / 3 - F.numVars) % 3 = 0) then
    (if decide (o % 3 = 0) then
      lv F (clauseLit1Pol F ((o / 3 - F.numVars) / 3)) (clauseLit1Var F ((o / 3 - F.numVars) / 3))
     else if decide (o % 3 = 1) then
      lv F (clauseLit2Pol F ((o / 3 - F.numVars) / 3)) (clauseLit2Var F ((o / 3 - F.numVars) / 3))
     else 2 * F.numVars + (o / 3 - F.numVars) / 3)
  else if decide ((o / 3 - F.numVars) % 3 = 1) then
    (if decide (o % 3 = 0) then 2 * F.numVars + F.clauses.length + (o / 3 - F.numVars) / 3
     else if decide (o % 3 = 1) then
      lv F (clauseLit3Pol F ((o / 3 - F.numVars) / 3)) (clauseLit3Var F ((o / 3 - F.numVars) / 3))
     else 2 * F.numVars + 2 * F.clauses.length)
  else
    (if decide (o % 3 = 0) then 2 * F.numVars + (o / 3 - F.numVars) / 3
     else 2 * F.numVars + F.clauses.length + (o / 3 - F.numVars) / 3)

def nO (F : ThreeSATInstance) : ℕ := 3 * (F.numVars + 3 * F.clauses.length)

end P156

namespace P156

open Computability Turing

theorem toS3_sat (F : ThreeSATInstance) : F.IsSatisfiable ↔ (toS3 F).Sat := Iff.rfl

theorem nc_toM (G : S3) : nc (toM G) = G.numVars + 3 * G.clauses.length := by
  have h3 : ∀ j, (cl3 G j).length = 3 := fun j => rfl
  simp only [nc, toM, zi, zm, zg, qz, h3,
    List.map_const', kd, smul_eq_mul]
  ring

theorem getElem?_flatMap3 {β γ : Type} (f : β → List γ) (hf : ∀ b, (f b).length = 3) :
    ∀ (L : List β) (d : ℕ), (L.flatMap f)[d]? = (L[d / 3]?).bind (fun b => (f b)[d % 3]?)
  | [], d => by simp
  | b :: L, d => by
    rw [zt]
    by_cases hd : d < 3
    · rw [x7 (by rw [hf]; exact hd)]
      have h1 : d / 3 = 0 := by omega
      have h2 : d % 3 = d := by omega
      simp [h1, h2]
    · rw [zv (by rw [hf]; omega), hf, getElem?_flatMap3 f hf L (d - 3)]
      have h1 : d / 3 = (d - 3) / 3 + 1 := by omega
      have h2 : d % 3 = (d - 3) % 3 := by omega
      rw [h1, h2, k2]

section V

variable (F : ThreeSATInstance)

theorem vL_val (l : Fin (toS3 F).numVars × Bool) : (vL (toS3 F) l).val = lv F l.2 l.1.val := by
  unfold vL lv; split <;> rfl

theorem toM_get (G : S3) (c : ℕ) : (toM G).clauses[c]? =
    ((z2 G.numVars).map (fun x => (mP G x, vN G x, vN G x)) ++
      (z2 G.clauses.length).flatMap (cl3 G))[c]? := rfl

theorem cl_vals (c : ℕ) (hc : c < (toM (toS3 F)).clauses.length) :
    ((toM (toS3 F)).clauses[c].1.val = varN F (3 * c) ∧ (toM (toS3 F)).clauses[c].2.1.val = varN F (3 * c + 1) ∧
      (toM (toS3 F)).clauses[c].2.2.val = varN F (3 * c + 2)) := by
  have e0 : 3 * c / 3 = c := by omega
  have e1 : (3 * c + 1) / 3 = c := by omega
  have e2 : (3 * c + 2) / 3 = c := by omega
  have f0 : 3 * c % 3 = 0 := by omega
  have f1 : (3 * c + 1) % 3 = 1 := by omega
  have f2 : (3 * c + 2) % 3 = 2 := by omega
  simp only [varN, e0, e1, e2, f0, f1, f2]
  have hlen : (toM (toS3 F)).clauses.length = F.numVars + 3 * F.clauses.length := nc_toM (toS3 F)
  by_cases hcn : c < F.numVars
  · have hT : (toM (toS3 F)).clauses[c]? =
        some (mP (toS3 F) ⟨c, hcn⟩, vN (toS3 F) ⟨c, hcn⟩, vN (toS3 F) ⟨c, hcn⟩) := by
      rw [toM_get, x7]
      · rw [zj (by simpa [toS3] using hcn)]
        simp [toS3] <;> rfl
      · simpa [toS3] using hcn
    obtain ⟨_, hT'⟩ := qi.mp hT
    simp only [hT']
    simp [mP, vN, hcn, toS3]
  · have hj : (c - F.numVars) / 3 < F.clauses.length := by omega
    have hB : (toM (toS3 F)).clauses[c]? =
        (cl3 (toS3 F) ⟨(c - F.numVars) / 3, hj⟩)[(c - F.numVars) % 3]? := by
      rw [toM_get, zv]
      · simp only [zm, zg]
        rw [getElem?_flatMap3 _ (fun _ => rfl), zj (by simpa [toS3] using hj)]
        simp [toS3] <;> rfl
      · simp [toS3]; omega
    have g1 := clauseLit1Var_of_lt (Φ := F) hj
    have g2 := clauseLit2Var_of_lt (Φ := F) hj
    have g3 := clauseLit3Var_of_lt (Φ := F) hj
    have p1 := clauseLit1Pol_of_lt (Φ := F) hj
    have p2 := clauseLit2Pol_of_lt (Φ := F) hj
    have p3 := clauseLit3Pol_of_lt (Φ := F) hj
    let jj : Fin (toS3 F).clauses.length := ⟨(c - F.numVars) / 3, hj⟩
    rcases (by omega : (c - F.numVars) % 3 = 0 ∨ (c - F.numVars) % 3 = 1 ∨ (c - F.numVars) % 3 = 2)
      with hs | hs | hs
    · rw [hs] at hB
      have hc3 : (cl3 (toS3 F) jj)[0]? = some (vL (toS3 F) ((toS3 F).clauses.get jj).1,
          vL (toS3 F) ((toS3 F).clauses.get jj).2.1, vY (toS3 F) jj) := by simp [cl3]
      obtain ⟨_, hT'⟩ := qi.mp (hB.trans hc3)
      simp only [hT', vL_val]
      simp [vY, hcn, hs, g1, g2, p1, p2, toS3, jj]
    · rw [hs] at hB
      have hc3 : (cl3 (toS3 F) jj)[1]? = some (vY' (toS3 F) jj,
          vL (toS3 F) ((toS3 F).clauses.get jj).2.2, vZ (toS3 F)) := by simp [cl3]
      obtain ⟨_, hT'⟩ := qi.mp (hB.trans hc3)
      simp only [hT', vL_val]
      simp [vY', vZ, hcn, hs, g3, p3, toS3, jj]
    · rw [hs] at hB
      have hc3 : (cl3 (toS3 F) jj)[2]? = some (vY (toS3 F) jj, vY' (toS3 F) jj, vY' (toS3 F) jj) := by
        simp [cl3]
      obtain ⟨_, hT'⟩ := qi.mp (hB.trans hc3)
      simp only [hT']
      simp [vY, vY', hcn, hs, toS3, jj]

theorem var_val (o : ℕ) (ho : o < nc (toM (toS3 F)) * 3) :
    (var (toM (toS3 F)) ⟨o, ho⟩).val = varN F o := by
  obtain ⟨c, r, hr, rfl⟩ : ∃ c r, r < 3 ∧ o = 3 * c + r := ⟨o / 3, o % 3, jw _ (by norm_num), by omega⟩
  have hc : c < (toM (toS3 F)).clauses.length := by unfold nc at ho; omega
  obtain ⟨h0, h1, h2⟩ := cl_vals F c hc
  have hd : (3 * c + r) / 3 = c := by omega
  have hm : (3 * c + r) % 3 = r := by omega
  unfold var
  simp only [finProdFinEquiv_symm_apply, List.get_eq_getElem, Fin.coe_divNat, hd]
  have hmod : (Fin.modNat (⟨3 * c + r, ho⟩ : Fin (nc (toM (toS3 F)) * 3))) = ⟨r, hr⟩ := by
    ext; simp only [Fin.coe_modNat]; omega
  rw [hmod]
  interval_cases r
  · simpa using h0
  · simpa using h1
  · simpa using h2

end V

theorem succ_char (Φ : Inst) (o s : Fin (nc Φ * 3)) :
    succ Φ o = s ↔ (var Φ s = var Φ o ∧
      ((o < s ∧ ∀ p, o < p → p < s → var Φ p ≠ var Φ o) ∨
       (s ≤ o ∧ (∀ p, o < p → var Φ p ≠ var Φ o) ∧ ∀ p, p < s → var Φ p ≠ var Φ o))) := by
  have hocc : o ∈ occ Φ (var Φ o) := mem_occ Φ o
  have hne : (occ Φ (var Φ o)).Nonempty := ⟨o, hocc⟩
  unfold succ succx
  by_cases h : (aft Φ (var Φ o) o).Nonempty
  · rw [dif_pos h]
    have hm := z3.mp (q5 (aft Φ (var Φ o) o) h)
    constructor
    · rintro rfl
      refine ⟨hm.2.2, Or.inl ⟨hm.2.1, fun p hp1 hp2 hp3 => ?_⟩⟩
      have := xb (aft Φ (var Φ o) o) p (by simp [aft, hp1, hp3])
      exact absurd (lt_of_lt_of_le hp2 this) (lt_irrefl _)
    · rintro ⟨hv, ⟨hos, hmin⟩ | ⟨-, hno, -⟩⟩
      · apply le_antisymm
        · exact xb _ _ (by simp [aft, hos, hv])
        · by_contra hlt
          push Not at hlt
          exact hmin _ hm.2.1 hlt hm.2.2
      · obtain ⟨p, hp⟩ := h
        simp only [aft, z3, zf, true_and] at hp
        exact absurd hp.2 (hno p hp.1)
  · rw [dif_neg h, dif_pos hne]
    have hm := z3.mp (q5 (occ Φ (var Φ o)) hne)
    have hno : ∀ p, o < p → var Φ p ≠ var Φ o := fun p hp hv => h ⟨p, by simp [aft, hp, hv]⟩
    constructor
    · rintro rfl
      refine ⟨hm.2, Or.inr ⟨xb _ _ hocc, hno, fun p hp hv => ?_⟩⟩
      have := xb (occ Φ (var Φ o)) p (by simp [occ, hv])
      exact absurd (lt_of_lt_of_le hp this) (lt_irrefl _)
    · rintro ⟨hv, ⟨hos, -⟩ | ⟨-, -, hbef⟩⟩
      · exact absurd hv (hno s hos)
      · apply le_antisymm
        · exact xb _ _ (by simp [occ, hv])
        · by_contra hlt
          push Not at hlt
          exact hbef _ hlt hm.2

theorem nO_eq (F : ThreeSATInstance) : nO F = nc (toM (toS3 F)) * 3 := by
  rw [nc_toM]; unfold nO; simp only [toS3]; ring

end P156

namespace P156

open Computability Turing

section M

variable {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {F : α → ThreeSATInstance}

theorem cnv (hF : ComputableInPolyTime ea encodeThreeSAT F) :
    ComputableInPolyTime ea unaryUnit (fun x => (F x).numVars) :=
  hF.comp computableInPolyTime_numVars_threeSAT

theorem cnm (hF : ComputableInPolyTime ea encodeThreeSAT F) :
    ComputableInPolyTime ea unaryUnit (fun x => (F x).clauses.length) :=
  hF.comp computableInPolyTime_numClauses_threeSAT

theorem clv {p : α → Bool} {v : α → ℕ} (hF : ComputableInPolyTime ea encodeThreeSAT F)
    (hp : ComputableInPolyTime ea encodeBool p) (hv : ComputableInPolyTime ea unaryUnit v) :
    ComputableInPolyTime ea unaryUnit (fun x => lv (F x) (p x) (v x)) :=
  (ComputableInPolyTime.ite hp hv (qadd (cnv hF) hv)).of_eq fun _ => rfl

section Lits

variable {j : α → ℕ} (hF : ComputableInPolyTime ea encodeThreeSAT F) (hj : ComputableInPolyTime ea unaryUnit j)

include hF hj

theorem c1v : ComputableInPolyTime ea unaryUnit (fun x => clauseLit1Var (F x) (j x)) :=
  (hF.prodMk hj).comp computableInPolyTime_clauseLit1Var

theorem c2v : ComputableInPolyTime ea unaryUnit (fun x => clauseLit2Var (F x) (j x)) :=
  (hF.prodMk hj).comp computableInPolyTime_clauseLit2Var

theorem c3v : ComputableInPolyTime ea unaryUnit (fun x => clauseLit3Var (F x) (j x)) :=
  (hF.prodMk hj).comp computableInPolyTime_clauseLit3Var

theorem c1p : ComputableInPolyTime ea encodeBool (fun x => clauseLit1Pol (F x) (j x)) :=
  (hF.prodMk hj).comp computableInPolyTime_clauseLit1Pol

theorem c2p : ComputableInPolyTime ea encodeBool (fun x => clauseLit2Pol (F x) (j x)) :=
  (hF.prodMk hj).comp computableInPolyTime_clauseLit2Pol

theorem c3p : ComputableInPolyTime ea encodeBool (fun x => clauseLit3Pol (F x) (j x)) :=
  (hF.prodMk hj).comp computableInPolyTime_clauseLit3Pol

end Lits

theorem cvarN {o : α → ℕ} (hF : ComputableInPolyTime ea encodeThreeSAT F)
    (ho : ComputableInPolyTime ea unaryUnit o) :
    ComputableInPolyTime ea unaryUnit (fun x => varN (F x) (o x)) := by
  have hn := cnv hF
  have hm := cnm hF
  have hc := qdiv ho (qconst 3)
  have hr := qmod ho (qconst 3)
  have hd := qsub hc hn
  have hj := qdiv hd (qconst 3)
  have hs := qmod hd (qconst 3)
  have h2n := qmul (qconst 2) hn
  exact (ComputableInPolyTime.ite (qlt hc hn) (ComputableInPolyTime.ite (qeq hr (qconst 0)) hc (qadd hn hc))
    (ComputableInPolyTime.ite (qeq hs (qconst 0))
      (ComputableInPolyTime.ite (qeq hr (qconst 0)) (clv hF (c1p hF hj) (c1v hF hj))
        (ComputableInPolyTime.ite (qeq hr (qconst 1)) (clv hF (c2p hF hj) (c2v hF hj)) (qadd h2n hj)))
      (ComputableInPolyTime.ite (qeq hs (qconst 1))
        (ComputableInPolyTime.ite (qeq hr (qconst 0)) (qadd (qadd h2n hm) hj)
          (ComputableInPolyTime.ite (qeq hr (qconst 1)) (clv hF (c3p hF hj) (c3v hF hj))
            (qadd h2n (qmul (qconst 2) hm))))
        (ComputableInPolyTime.ite (qeq hr (qconst 0)) (qadd h2n hj) (qadd (qadd h2n hm) hj))))).of_eq
    fun _ => rfl

theorem cnO (hF : ComputableInPolyTime ea encodeThreeSAT F) :
    ComputableInPolyTime ea unaryUnit (fun x => nO (F x)) :=
  qmul (qconst 3) (qadd (cnv hF) (qmul (qconst 3) (cnm hF)))

end M

end P156

namespace P156

section D

variable (Φ : Inst)

abbrev kk : ℕ := Φ.numVars + 2

abbrev Vx := Fin (kk Φ) ⊕ Fin (kk Φ) ⊕ (Fin (nc Φ) × Fin 6 × Fin 3)

def occJ (o : Fin (nc Φ * 3)) : Fin (nc Φ) := (finProdFinEquiv.symm o).1

def occR (o : Fin (nc Φ * 3)) : Fin 3 := (finProdFinEquiv.symm o).2

def occOf (j : Fin (nc Φ)) (r : Fin 3) : Fin (nc Φ * 3) := finProdFinEquiv (j, r)

def gv (j : Fin (nc Φ)) (l : Fin 6) (r : Fin 3) : Vx Φ := Sum.inr (Sum.inr (j, l, r))

def uv (v : Fin (kk Φ)) : Vx Φ := Sum.inl v

def wv (v : Fin (kk Φ)) : Vx Φ := Sum.inr (Sum.inl v)

def entry (o : Fin (nc Φ * 3)) : Vx Φ := gv Φ (occJ Φ o) 0 (occR Φ o)

def exit (o : Fin (nc Φ * 3)) : Vx Φ := gv Φ (occJ Φ o) 5 (occR Φ o)

def vk (o : Fin (nc Φ * 3)) : Fin (kk Φ) := Fin.castLE (zp _ 2) (var Φ o)

def occK (v : Fin (kk Φ)) : Finset (Fin (nc Φ * 3)) := q7.filter (fun o => vk Φ o = v)

def wout : Vx Φ × Bool → Vx Φ × Bool
  | (Sum.inr (Sum.inr (j, l, r)), false) => (gv Φ j l (r + 1), false)
  | (Sum.inr (Sum.inr (j, l, r)), true) =>
      if h : l.val < 5 then (gv Φ j ⟨l.val + 1, by omega⟩ r, true)
      else if occOf Φ j r < succ Φ (occOf Φ j r) then (entry Φ (succ Φ (occOf Φ j r)), true)
      else (wv Φ (vk Φ (occOf Φ j r)), false)
  | (Sum.inl v, false) =>
      if h : (occK Φ v).Nonempty then (entry Φ ((occK Φ v).min' h), true) else (wv Φ v, false)
  | (Sum.inl v, true) => (wv Φ v, true)
  | (Sum.inr (Sum.inl v), false) => (uv Φ (v + 1), false)
  | (Sum.inr (Sum.inl v), true) => (uv Φ (v - 1), true)

def win : Vx Φ × Bool → Vx Φ × Bool
  | (Sum.inr (Sum.inr (j, l, r)), false) => (gv Φ j l (r - 1), false)
  | (Sum.inr (Sum.inr (j, l, r)), true) =>
      if h : 0 < l.val then (gv Φ j ⟨l.val - 1, by omega⟩ r, true)
      else if pred Φ (occOf Φ j r) < occOf Φ j r then (exit Φ (pred Φ (occOf Φ j r)), true)
      else (uv Φ (vk Φ (occOf Φ j r)), false)
  | (Sum.inr (Sum.inl v), false) =>
      if h : (occK Φ v).Nonempty then (exit Φ ((occK Φ v).max' h), true) else (uv Φ v, false)
  | (Sum.inr (Sum.inl v), true) => (uv Φ v, true)
  | (Sum.inl v, false) => (wv Φ (v - 1), false)
  | (Sum.inl v, true) => (wv Φ (v + 1), true)

theorem occOf_JR (o : Fin (nc Φ * 3)) : occOf Φ (occJ Φ o) (occR Φ o) = o :=
  finProdFinEquiv.apply_symm_apply o

theorem occJ_of (j : Fin (nc Φ)) (r : Fin 3) : occJ Φ (occOf Φ j r) = j := by
  simp [occOf, occJ]

theorem occR_of (j : Fin (nc Φ)) (r : Fin 3) : occR Φ (occOf Φ j r) = r := by
  simp [occOf, occR]

theorem vk_inj {o o' : Fin (nc Φ * 3)} : vk Φ o = vk Φ o' ↔ var Φ o = var Φ o' := by
  constructor
  · intro h; exact Fin.castLE_injective _ h
  · intro h; simp [vk, h]

theorem mem_occK (o : Fin (nc Φ * 3)) : o ∈ occK Φ (vk Φ o) := by simp [occK]

theorem last_iff (o : Fin (nc Φ * 3)) :
    ¬ o < succ Φ o ↔ ∀ o', var Φ o' = var Φ o → o' ≤ o := by
  constructor
  · intro h o' ho'
    by_contra hc
    push Not at hc
    apply h
    have hn : (aft Φ (var Φ o) o).Nonempty := ⟨o', by simp [aft, hc, ho']⟩
    simp only [succ, succx, hn, dif_pos]
    exact (z3.mp (q5 _ hn)).2.1
  · intro h hlt
    have := h (succ Φ o) (var_succ Φ o)
    exact absurd hlt (not_lt.mpr this)

theorem first_iff (o : Fin (nc Φ * 3)) :
    ¬ pred Φ o < o ↔ ∀ o', var Φ o' = var Φ o → o ≤ o' := by
  constructor
  · intro h o' ho'
    by_contra hc
    push Not at hc
    exact h (pred_lt Φ o ⟨o', hc, ho'⟩)
  · intro h hlt
    have := h (pred Φ o) (var_pred Φ o)
    exact absurd hlt (not_lt.mpr this)

theorem max_occK {v : Fin (kk Φ)} (h : (occK Φ v).Nonempty) :
    vk Φ ((occK Φ v).max' h) = v ∧ ¬ (occK Φ v).max' h < succ Φ ((occK Φ v).max' h) := by
  have hm := z3.mp (qw _ h)
  refine ⟨hm.2, (last_iff Φ _).mpr fun o' ho' => ?_⟩
  apply qq
  simp only [occK, z3, zf, true_and]
  rw [← hm.2]
  exact (vk_inj Φ).mpr ho'

theorem min_occK {v : Fin (kk Φ)} (h : (occK Φ v).Nonempty) :
    vk Φ ((occK Φ v).min' h) = v ∧ ¬ pred Φ ((occK Φ v).min' h) < (occK Φ v).min' h := by
  have hm := z3.mp (q5 _ h)
  refine ⟨hm.2, (first_iff Φ _).mpr fun o' ho' => ?_⟩
  apply xb
  simp only [occK, z3, zf, true_and]
  rw [← hm.2]
  exact (vk_inj Φ).mpr ho'

theorem eq_max_occK (o : Fin (nc Φ * 3)) (h : ¬ o < succ Φ o) :
    (occK Φ (vk Φ o)).max' ⟨o, mem_occK Φ o⟩ = o := by
  apply le_antisymm
  · apply jx
    intro o' ho'
    simp only [occK, z3, zf, true_and] at ho'
    exact (last_iff Φ o).mp h o' ((vk_inj Φ).mp ho')
  · exact qq _ _ (mem_occK Φ o)

theorem eq_min_occK (o : Fin (nc Φ * 3)) (h : ¬ pred Φ o < o) :
    (occK Φ (vk Φ o)).min' ⟨o, mem_occK Φ o⟩ = o := by
  apply le_antisymm
  · exact xb _ _ (mem_occK Φ o)
  · apply jy
    intro o' ho'
    simp only [occK, z3, zf, true_and] at ho'
    exact (first_iff Φ o).mp h o' ((vk_inj Φ).mp ho')

theorem win_wout (x : Vx Φ × Bool) : win Φ (wout Φ x) = x := by
  rcases x with ⟨(v | v | ⟨j, l, r⟩), (_ | _)⟩
  ·
    simp only [wout]
    split_ifs with h
    · obtain ⟨h1, h2⟩ := min_occK Φ h
      simp only [entry, gv, win, Fin.val_zero, lt_irrefl, dif_neg, not_false_eq_true, occOf_JR, h2,
        if_false, h1, uv]
    · simp [win, wv, h, uv]
  · simp [wout, win, wv, uv]
  · simp [wout, win, uv, wv]
  · simp [wout, win, uv, wv]
  · simp [wout, win, gv]
  · simp only [wout]
    split_ifs with h1 h2
    · simp only [win, gv]
      rw [dif_pos (by simp)]
      simp only [Prod.mk.injEq, Sum.inr.injEq, and_true, true_and]
      exact Fin.ext (by simp)
    · have hl : l = 5 := by omega
      subst hl
      have hp : pred Φ (succ Φ (occOf Φ j r)) = occOf Φ j r := pred_succ Φ _
      simp only [entry, gv, win, Fin.val_zero, lt_irrefl, dif_neg, not_false_eq_true, occOf_JR, hp, h2,
        if_true, exit, occJ_of, occR_of]
    · have hl : l = 5 := by omega
      subst hl
      have hn : (occK Φ (vk Φ (occOf Φ j r))).Nonempty := ⟨_, mem_occK Φ _⟩
      simp only [wv, win, hn, dif_pos, eq_max_occK Φ _ h2, exit, occJ_of, occR_of]
      rfl

theorem wout_win (x : Vx Φ × Bool) : wout Φ (win Φ x) = x := by
  rcases x with ⟨(v | v | ⟨j, l, r⟩), (_ | _)⟩
  · simp [win, wout, wv, uv]
  · simp [win, wout, wv, uv]
  ·
    simp only [win]
    split_ifs with h
    · obtain ⟨h1, h2⟩ := max_occK Φ h
      have h5 : ¬ ((5 : Fin 6).val < 5) := by decide
      simp only [exit, gv, wout, dif_neg h5, occOf_JR, h2, if_false, h1, wv]
    · simp [wout, uv, h, wv]
  · simp [win, wout, uv, wv]
  · simp [win, wout, gv]
  · simp only [win]
    split_ifs with h1 h2
    · simp only [wout, gv]
      rw [dif_pos (show l.val - 1 < 5 by omega)]
      simp only [Prod.mk.injEq, Sum.inr.injEq, and_true, true_and]
      exact Fin.ext (by simp; omega)
    · have hl : l = 0 := Fin.ext (by simp at h1; omega)
      subst hl
      have hs : succ Φ (pred Φ (occOf Φ j r)) = occOf Φ j r := succ_pred Φ _
      have h5 : ¬ ((5 : Fin 6).val < 5) := by decide
      simp only [exit, gv, wout, dif_neg h5, occOf_JR, hs, h2, if_true, entry, occJ_of, occR_of]
    · have hl : l = 0 := Fin.ext (by simp at h1; omega)
      subst hl
      have hn : (occK Φ (vk Φ (occOf Φ j r))).Nonempty := ⟨_, mem_occK Φ _⟩
      simp only [uv, wout, hn, dif_pos, eq_min_occK Φ _ h2, entry, occJ_of, occR_of]
      rfl

def wireV : Equiv.Perm (Vx Φ × Bool) := ⟨wout Φ, win Φ, win_wout Φ, wout_win Φ⟩

end D

end P156

namespace P156

section Gen

variable {V : Type} (w : Equiv.Perm (V × Bool)) (paint : V × Bool → Bool)

def cArc (b : Bool) (i j : V) : Prop := ∃ p : V × Bool, p.1 = i ∧ (w p).1 = j ∧ paint p = b

def cGraph (b : Bool) : SimpleGraph V where
  Adj i j := i ≠ j ∧ (cArc w paint b i j ∨ cArc w paint b j i)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def DecV : Prop := ∃ paint : V × Bool → Bool,
  (∀ i, paint (i, false) ≠ paint (i, true)) ∧
  (∀ i, paint (w.symm (i, false)) ≠ paint (w.symm (i, true))) ∧
  ∀ b, (cGraph w paint b).Preconnected

theorem reach_closed {G : SimpleGraph V} {S : V → Prop} (hS : ∀ x y, S x → G.Adj x y → S y)
    {x y : V} (hx : S x) (h : G.Reachable x y) : S y := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact hx
  | tail _ hab ih => exact hS _ _ ih hab

end Gen

section Conv

variable (Φ : Inst) (paint : Vx Φ × Bool → Bool)
  (hout : ∀ i, paint (i, false) ≠ paint (i, true))
  (hin : ∀ i, paint ((wireV Φ).symm (i, false)) ≠ paint ((wireV Φ).symm (i, true)))

def ic (j : Fin (nc Φ)) (l : Fin 6) (r : Fin 3) : Bool := paint (win Φ (gv Φ j l r, true))

def r3 (r : Fin 3) (m : ℕ) : Fin 3 := ⟨(r.val + m) % 3, jw _ (by omega)⟩

include hout hin in

theorem rail_out (j : Fin (nc Φ)) (l : Fin 6) (r : Fin 3) : paint (gv Φ j l r, true) = ic Φ paint j l (r + 1) := by
  have h1 := hout (gv Φ j l r)
  have h2 := hin (gv Φ j l (r + 1))
  change paint (win Φ (gv Φ j l (r + 1), false)) ≠ paint (win Φ (gv Φ j l (r + 1), true)) at h2
  have hw : win Φ (gv Φ j l (r + 1), false) = (gv Φ j l r, false) := by simp [win, gv]
  rw [hw] at h2
  unfold ic
  cases h3 : paint (gv Φ j l r, false) <;> cases h4 : paint (gv Φ j l r, true) <;>
    cases h5 : paint (win Φ (gv Φ j l (r + 1), true)) <;> simp_all

include hout hin in

theorem rot (j : Fin (nc Φ)) : ∀ (m : ℕ) (hm : m < 6) (r : Fin 3),
    ic Φ paint j ⟨m, hm⟩ r = ic Φ paint j 0 (r3 r m) := by
  intro m
  induction m with
  | zero =>
    intro _ r
    have : r3 r 0 = r := Fin.ext (by simp [r3, xq r.2])
    rw [this]
    rfl
  | succ m ih =>
    intro hm r
    have hw : win Φ (gv Φ j ⟨m + 1, hm⟩ r, true) = (gv Φ j ⟨m, by omega⟩ r, true) := by
      simp [win, gv]
    have e1 : ic Φ paint j ⟨m + 1, hm⟩ r = paint (gv Φ j ⟨m, by omega⟩ r, true) := by
      unfold ic; rw [hw]
    rw [e1, rail_out Φ paint hout hin, ih (by omega)]
    congr 1
    apply Fin.ext
    simp only [r3, Fin.val_add, Fin.val_one]
    omega

include hout hin in

theorem exit_col (j : Fin (nc Φ)) (r : Fin 3) : paint (gv Φ j 5 r, true) = ic Φ paint j 0 r := by
  rw [rail_out Φ paint hout hin]
  have := rot Φ paint hout hin j 5 (by omega) (r + 1)
  rw [show (5 : Fin 6) = ⟨5, by omega⟩ from rfl, this]
  congr 1
  apply Fin.ext
  simp only [r3, Fin.val_add, Fin.val_one]
  omega

include hout hin in

theorem chain_col : ∀ (n : ℕ) (o : Fin (nc Φ * 3)), o.val = n →
    ic Φ paint (occJ Φ o) 0 (occR Φ o) = paint (uv Φ (vk Φ o), false) := by
  intro n
  induction n using k0 with
  | _ n ih =>
    intro o ho
    unfold ic
    have hw : win Φ (gv Φ (occJ Φ o) 0 (occR Φ o), true) =
        if pred Φ o < o then (exit Φ (pred Φ o), true) else (uv Φ (vk Φ o), false) := by
      simp [win, gv, occOf_JR]
    rw [hw]
    split_ifs with h
    · unfold exit
      rw [exit_col Φ paint hout hin, ih (pred Φ o).val (by omega) (pred Φ o) rfl]
      rw [(vk_inj Φ).mpr (var_pred Φ o)]
    · rfl

end Conv

end P156

namespace P156

section Conv2

variable (Φ : Inst) (paint : Vx Φ × Bool → Bool)
  (hout : ∀ i, paint (i, false) ≠ paint (i, true))
  (hin : ∀ i, paint ((wireV Φ).symm (i, false)) ≠ paint ((wireV Φ).symm (i, true)))

theorem var_occOf (j : Fin (nc Φ)) (r : Fin 3) :
    var Φ (occOf Φ j r) = ![(Φ.clauses.get j).1, (Φ.clauses.get j).2.1, (Φ.clauses.get j).2.2] r := by
  simp [var, occOf]

include hout hin in

theorem not_all_eq (hconn : ∀ b, (cGraph (wireV Φ) paint b).Preconnected) (j : Fin (nc Φ)) (β : Bool)
    (h0 : ic Φ paint j 0 0 = β) (h1 : ic Φ paint j 0 1 = β) (h2 : ic Φ paint j 0 2 = β) : False := by
  have hic : ∀ r : Fin 3, ic Φ paint j 0 r = β := by
    intro r; fin_cases r
    · exact h0
    · exact h1
    · exact h2
  have hrail : ∀ r : Fin 3, paint (gv Φ j 0 r, true) = β := by
    intro r; rw [rail_out Φ paint hout hin]; exact hic _
  have htri : ∀ r : Fin 3, paint (gv Φ j 0 r, false) = !β := by
    intro r
    have := hout (gv Φ j 0 r)
    rw [hrail r] at this
    cases β <;> simp_all
  have hclosed : ∀ x y, (∃ r, x = gv Φ j 0 r) → (cGraph (wireV Φ) paint (!β)).Adj x y →
      ∃ r, y = gv Φ j 0 r := by
    rintro x y ⟨r, rfl⟩ ⟨_, ⟨p, hp1, hp2, hp3⟩ | ⟨p, hp1, hp2, hp3⟩⟩
    · rcases p with ⟨x', c⟩
      simp only at hp1
      subst hp1
      cases c
      · refine ⟨r + 1, ?_⟩
        rw [← hp2]
        simp [wireV, wout, gv]
      · rw [hrail r] at hp3
        cases β <;> simp at hp3
    · obtain ⟨q, hq⟩ : ∃ q, (wireV Φ) p = q := ⟨_, rfl⟩
      rcases q with ⟨x', c⟩
      rw [hq] at hp2
      simp only at hp2
      subst hp2
      have hp : p = win Φ (gv Φ j 0 r, c) := by
        rw [← hq]
        exact ((wireV Φ).symm_apply_apply p).symm
      cases c
      · refine ⟨r - 1, ?_⟩
        rw [← hp1, hp]
        simp [win, gv]
      · rw [hp] at hp3
        have := hic r
        unfold ic at this
        rw [this] at hp3
        cases β <;> simp at hp3
  have hreach := hconn (!β) (gv Φ j 0 0) (uv Φ 0)
  obtain ⟨r, hr⟩ := reach_closed hclosed ⟨0, rfl⟩ hreach
  simp [uv, gv] at hr

theorem ic_occ (j : Fin (nc Φ)) (r : Fin 3)
    (hc : ∀ (n : ℕ) (o : Fin (nc Φ * 3)), o.val = n →
      ic Φ paint (occJ Φ o) 0 (occR Φ o) = paint (uv Φ (vk Φ o), false)) :
    ic Φ paint j 0 r = paint (uv Φ (Fin.castLE (zp _ 2) (var Φ (occOf Φ j r))), false) := by
  have := hc _ (occOf Φ j r) rfl
  rwa [occJ_of, occR_of] at this

end Conv2

theorem dec_feasible (Φ : Inst) (h : DecV (wireV Φ)) : Φ.Feasible := by
  obtain ⟨paint, hout, hin, hconn⟩ := h
  have hc := chain_col Φ paint hout hin
  refine ⟨fun x => paint (uv Φ (Fin.castLE (zp _ 2) x), false), fun c hc' => ?_⟩
  obtain ⟨j, rfl⟩ := ki.mp hc'
  rintro ⟨e1, e2⟩
  have i0 := ic_occ Φ paint j 0 hc
  have i1 := ic_occ Φ paint j 1 hc
  have i2 := ic_occ Φ paint j 2 hc
  rw [var_occOf] at i0 i1 i2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at i0 i1 i2
  exact not_all_eq Φ paint hout hin hconn j _ i0 (i1.trans e1.symm) (i2.trans (e1.trans e2).symm)

end P156

namespace P156

def nxb (e : Fin 3 → Bool) (b : Bool) (x : Fin 6 × Fin 3) : Option (Fin 6 × Fin 3) :=
  if e (r3 x.2 (x.1.val + 1)) = b then
    (if h : x.1.val < 5 then some (⟨x.1.val + 1, by omega⟩, x.2) else none)
  else some (x.1, x.2 + 1)

def walk (e : Fin 3 → Bool) (b : Bool) : ℕ → Fin 6 × Fin 3 → List (Fin 6 × Fin 3)
  | 0, x => [x]
  | n + 1, x => x :: (match nxb e b x with
    | none => []
    | some y => walk e b n y)

theorem gF1 : ∀ e : Fin 3 → Bool, ∀ b : Bool, ∀ r : Fin 3, e r = b → ((5 : Fin 6), r) ∈ walk e b 18 (0, r) := by
  decide

theorem gF2 : ∀ e : Fin 3 → Bool, ¬ (e 0 = e 1 ∧ e 1 = e 2) → ∀ b : Bool, ∀ x : Fin 6 × Fin 3,
    ∃ r : Fin 3, e r = b ∧ x ∈ walk e b 18 (0, r) := by
  decide

theorem walk_reach {V : Type} {G : SimpleGraph V} (f : Fin 6 × Fin 3 → V) (e : Fin 3 → Bool) (b : Bool)
    (hadj : ∀ x y, nxb e b x = some y → G.Adj (f x) (f y)) :
    ∀ (n : ℕ) (s x : Fin 6 × Fin 3), x ∈ walk e b n s → G.Reachable (f s) (f x) := by
  intro n
  induction n with
  | zero =>
    intro s x hx
    simp only [walk, xu] at hx
    subst hx
    exact SimpleGraph.Reachable.rfl
  | succ n ih =>
    intro s x hx
    simp only [walk, xe] at hx
    rcases hx with rfl | hx
    · exact SimpleGraph.Reachable.rfl
    · cases hn : nxb e b s with
      | none => rw [hn] at hx; simp at hx
      | some y =>
        rw [hn] at hx
        exact (hadj s y hn).reachable.trans (ih y x hx)

end P156

namespace P156

section Fwd

variable (Φ : Inst) (τ : Fin Φ.numVars → Bool)

def tk (v : Fin (kk Φ)) : Bool := if h : v.val < Φ.numVars then τ ⟨v.val, h⟩ else false

theorem tk_vk (o : Fin (nc Φ * 3)) : tk Φ τ (vk Φ o) = τ (var Φ o) := by
  simp [tk, vk]

def ge (j : Fin (nc Φ)) (s : Fin 3) : Bool := tk Φ τ (vk Φ (occOf Φ j s))

def fpaint : Vx Φ × Bool → Bool
  | (Sum.inl v, c) => if c then !tk Φ τ v else tk Φ τ v
  | (Sum.inr (Sum.inl _), c) => !c
  | (Sum.inr (Sum.inr (j, l, r)), c) =>
      if c then ge Φ τ j (r3 r (l.val + 1)) else !ge Φ τ j (r3 r (l.val + 1))

theorem r3_six (r : Fin 3) : r3 r 6 = r := Fin.ext (by simp [r3]; omega)

theorem fpaint_exit (o : Fin (nc Φ * 3)) : fpaint Φ τ (exit Φ o, true) = tk Φ τ (vk Φ o) := by
  show ge Φ τ (occJ Φ o) (r3 (occR Φ o) ((5 : Fin 6).val + 1)) = _
  rw [show (5 : Fin 6).val + 1 = 6 from rfl, r3_six]
  unfold ge
  rw [occOf_JR]

theorem fin3_ne_succ : ∀ r : Fin 3, r ≠ r + 1 := by decide

theorem f_out (i : Vx Φ) : fpaint Φ τ (i, false) ≠ fpaint Φ τ (i, true) := by
  rcases i with v | v | ⟨j, l, r⟩ <;> simp [fpaint]

theorem f_in (i : Vx Φ) :
    fpaint Φ τ ((wireV Φ).symm (i, false)) ≠ fpaint Φ τ ((wireV Φ).symm (i, true)) := by
  change fpaint Φ τ (win Φ (i, false)) ≠ fpaint Φ τ (win Φ (i, true))
  rcases i with v | v | ⟨j, l, r⟩
  · simp [win, wv, fpaint]
  · simp only [win]
    split_ifs with h
    · rw [fpaint_exit, (max_occK Φ h).1]
      simp [uv, fpaint]
    · simp [uv, fpaint]
  · have hr : r3 (r - 1) (l.val + 1) = r3 r l.val := Fin.ext (by
      simp only [r3, Fin.val_sub, Fin.val_one]
      omega)
    simp only [win]
    split_ifs with h1 h2
    · simp only [gv, fpaint, if_true, if_false, hr]
      rw [show (l.val - 1 + 1) = l.val by omega]
      simp
    · have hl : l = 0 := Fin.ext (by simp at h1; omega)
      subst hl
      rw [fpaint_exit, (vk_inj Φ).mpr (var_pred Φ _)]
      have hr0 : r3 (r - 1) ((0 : Fin 6).val + 1) = r := Fin.ext (by
        simp only [r3, Fin.val_sub, Fin.val_one, Fin.val_zero]
        omega)
      show (!ge Φ τ j (r3 (r - 1) ((0 : Fin 6).val + 1))) ≠ _
      rw [hr0]
      unfold ge
      simp
    · have hl : l = 0 := Fin.ext (by simp at h1; omega)
      subst hl
      have hr0 : r3 (r - 1) ((0 : Fin 6).val + 1) = r := Fin.ext (by
        simp only [r3, Fin.val_sub, Fin.val_one, Fin.val_zero]
        omega)
      show (!ge Φ τ j (r3 (r - 1) ((0 : Fin 6).val + 1))) ≠ tk Φ τ (vk Φ (occOf Φ j r))
      rw [hr0]
      unfold ge
      simp

variable {Φ τ}

theorem fadj (b : Bool) (p : Vx Φ × Bool) (hp : fpaint Φ τ p = b) (hne : p.1 ≠ (wout Φ p).1) :
    (cGraph (wireV Φ) (fpaint Φ τ) b).Adj p.1 (wout Φ p).1 :=
  ⟨hne, Or.inl ⟨p, rfl, rfl, hp⟩⟩

theorem gadj (b : Bool) (j : Fin (nc Φ)) (l : Fin 6) (r : Fin 3) (y : Fin 6 × Fin 3)
    (h : nxb (ge Φ τ j) b (l, r) = some y) :
    (cGraph (wireV Φ) (fpaint Φ τ) b).Adj (gv Φ j l r) (gv Φ j y.1 y.2) := by
  unfold nxb at h
  dsimp only at h
  by_cases h1 : ge Φ τ j (r3 r (l.val + 1)) = b
  · rw [if_pos h1] at h
    by_cases h2 : l.val < 5
    · rw [dif_pos h2] at h
      cases h
      have hne : (gv Φ j l r) ≠ (wout Φ (gv Φ j l r, true)).1 := by
        simp only [gv, wout, dif_pos h2, ne_eq, Sum.inr.injEq, Prod.mk.injEq, true_and, and_true]
        intro he
        have := congrArg Fin.val he
        simp at this
      have := fadj (τ := τ) b (gv Φ j l r, true) (by simp [gv, fpaint, h1]) hne
      simpa [gv, wout, h2] using this
    · rw [dif_neg h2] at h
      cases h
  · rw [if_neg h1] at h
    cases h
    have hne : (gv Φ j l r) ≠ (wout Φ (gv Φ j l r, false)).1 := by
      simp only [gv, wout, ne_eq, Sum.inr.injEq, Prod.mk.injEq, true_and]
      exact fin3_ne_succ r
    have hp : fpaint Φ τ (gv Φ j l r, false) = b := by
      show (!ge Φ τ j (r3 r (l.val + 1))) = b
      cases hb : ge Φ τ j (r3 r (l.val + 1)) <;> cases b <;> simp_all
    have := fadj (τ := τ) b (gv Φ j l r, false) hp hne
    simpa [gv, wout] using this

theorem chain_reach (b : Bool) : ∀ (n : ℕ) (o : Fin (nc Φ * 3)), o.val = n → tk Φ τ (vk Φ o) = b →
    (cGraph (wireV Φ) (fpaint Φ τ) b).Reachable (uv Φ (vk Φ o)) (entry Φ o) ∧
    (cGraph (wireV Φ) (fpaint Φ τ) b).Reachable (uv Φ (vk Φ o)) (exit Φ o) := by
  intro n
  induction n using k0 with
  | _ n ih =>
    intro o ho hb
    have hent : (cGraph (wireV Φ) (fpaint Φ τ) b).Reachable (uv Φ (vk Φ o)) (entry Φ o) := by
      by_cases hf : pred Φ o < o
      · have hv : vk Φ (pred Φ o) = vk Φ o := (vk_inj Φ).mpr (var_pred Φ o)
        obtain ⟨-, h2⟩ := ih (pred Φ o).val (by omega) (pred Φ o) rfl (by rw [hv]; exact hb)
        rw [hv] at h2
        have hs : succ Φ (pred Φ o) = o := succ_pred Φ o
        have hw : (wout Φ (exit Φ (pred Φ o), true)).1 = entry Φ o := by
          simp [exit, gv, wout, occOf_JR, hs, hf, entry]
        have ha := fadj (τ := τ) b (exit Φ (pred Φ o), true) (by rw [fpaint_exit, hv]; exact hb)
          (by rw [hw]; simp [exit, entry, gv])
        rw [hw] at ha
        exact h2.trans ha.reachable
      · have hn : (occK Φ (vk Φ o)).Nonempty := ⟨o, mem_occK Φ o⟩
        have ha := fadj (τ := τ) b (uv Φ (vk Φ o), false) (by simp [uv, fpaint, hb])
          (by simp [uv, wout, hn, entry, gv])
        have hw : (wout Φ (uv Φ (vk Φ o), false)).1 = entry Φ o := by
          simp only [uv, wout, hn, dif_pos, eq_min_occK Φ o hf]
        rw [hw] at ha
        exact ha.reachable
    refine ⟨hent, hent.trans ?_⟩
    have hj := gF1 (ge Φ τ (occJ Φ o)) b (occR Φ o) (by unfold ge; rw [occOf_JR]; exact hb)
    have := walk_reach (G := cGraph (wireV Φ) (fpaint Φ τ) b) (fun x => gv Φ (occJ Φ o) x.1 x.2)
      (ge Φ τ (occJ Φ o)) b (fun x y h => gadj b (occJ Φ o) x.1 x.2 y h) 18 _ _ hj
    exact this

end Fwd

end P156

namespace P156

section Fwd2

variable {Φ : Inst} {τ : Fin Φ.numVars → Bool}

theorem uw_reach (b : Bool) (v : Fin (kk Φ)) :
    (cGraph (wireV Φ) (fpaint Φ τ) b).Reachable (uv Φ v) (wv Φ v) := by
  by_cases ht : tk Φ τ v = b
  · by_cases hn : (occK Φ v).Nonempty
    · obtain ⟨hm1, hm2⟩ := max_occK Φ hn
      obtain ⟨-, h2⟩ := chain_reach (τ := τ) b _ ((occK Φ v).max' hn) rfl (by rw [hm1]; exact ht)
      rw [hm1] at h2
      have hw : (wout Φ (exit Φ ((occK Φ v).max' hn), true)).1 = wv Φ v := by
        simp [exit, gv, wout, occOf_JR, hm2, hm1]
      have ha := fadj (τ := τ) b (exit Φ ((occK Φ v).max' hn), true) (by rw [fpaint_exit, hm1]; exact ht)
        (by rw [hw]; simp [exit, gv, wv])
      rw [hw] at ha
      exact h2.trans ha.reachable
    · have hw : (wout Φ (uv Φ v, false)).1 = wv Φ v := by simp [uv, wout, hn]
      have ha := fadj (τ := τ) b (uv Φ v, false) (by simp [uv, fpaint, ht]) (by rw [hw]; simp [uv, wv])
      rw [hw] at ha
      exact ha.reachable
  · have hw : (wout Φ (uv Φ v, true)).1 = wv Φ v := rfl
    have hp : fpaint Φ τ (uv Φ v, true) = b := by
      show (!tk Φ τ v) = b
      cases hb : tk Φ τ v <;> cases b <;> simp_all
    have ha := fadj (τ := τ) b (uv Φ v, true) hp (by rw [hw]; simp [uv, wv])
    rw [hw] at ha
    exact ha.reachable

theorem ring_step (b : Bool) (v : Fin (kk Φ)) :
    (cGraph (wireV Φ) (fpaint Φ τ) b).Reachable (uv Φ v) (uv Φ (v + 1)) := by
  cases b
  · have h1 := uw_reach (τ := τ) false (v + 1)
    have hw : (wout Φ (wv Φ (v + 1), true)).1 = uv Φ v := by simp [wv, wout, uv]
    have ha := fadj (τ := τ) false (wv Φ (v + 1), true) (by simp [wv, fpaint]) (by rw [hw]; simp [wv, uv])
    rw [hw] at ha
    exact (h1.trans ha.reachable).symm
  · have h1 := uw_reach (τ := τ) true v
    have hw : (wout Φ (wv Φ v, false)).1 = uv Φ (v + 1) := rfl
    have ha := fadj (τ := τ) true (wv Φ v, false) (by simp [wv, fpaint]) (by rw [hw]; simp [wv, uv])
    rw [hw] at ha
    exact h1.trans ha.reachable

theorem u_reach (b : Bool) : ∀ (n : ℕ) (hn : n < kk Φ),
    (cGraph (wireV Φ) (fpaint Φ τ) b).Reachable (uv Φ 0) (uv Φ ⟨n, hn⟩) := by
  intro n
  induction n with
  | zero => intro _; exact SimpleGraph.Reachable.rfl
  | succ n ih =>
    intro hn
    have h := (ih (by omega)).trans (ring_step (τ := τ) b ⟨n, by omega⟩)
    have he : (⟨n, by omega⟩ : Fin (kk Φ)) + 1 = ⟨n + 1, hn⟩ := by
      apply Fin.ext
      simp only [Fin.val_add, Fin.val_one]
      rw [xq hn]
    rwa [he] at h

end Fwd2

theorem feasible_dec (Φ : Inst) (h : Φ.Feasible) : DecV (wireV Φ) := by
  obtain ⟨τ, hτ⟩ := h
  refine ⟨fpaint Φ τ, f_out Φ τ, f_in Φ τ, fun b => ?_⟩
  have hu : ∀ v : Fin (kk Φ), (cGraph (wireV Φ) (fpaint Φ τ) b).Reachable (uv Φ 0) (uv Φ v) :=
    fun v => u_reach b v.val v.2
  have hall : ∀ x, (cGraph (wireV Φ) (fpaint Φ τ) b).Reachable (uv Φ 0) x := by
    rintro (v | v | ⟨j, l, r⟩)
    · exact hu v
    · exact (hu v).trans (uw_reach b v)
    · have hnae : ¬ (ge Φ τ j 0 = ge Φ τ j 1 ∧ ge Φ τ j 1 = ge Φ τ j 2) := by
        have hc := hτ (Φ.clauses.get j) (List.get_mem _ j)
        unfold ge
        rw [tk_vk, tk_vk, tk_vk, var_occOf, var_occOf, var_occOf]
        simpa using hc
      obtain ⟨r', hr', hw⟩ := gF2 (ge Φ τ j) hnae b (l, r)
      have h1 := walk_reach (G := cGraph (wireV Φ) (fpaint Φ τ) b) (fun x => gv Φ j x.1 x.2)
        (ge Φ τ j) b (fun x y h => gadj b j x.1 x.2 y h) 18 _ _ hw
      have h2 := (chain_reach (τ := τ) b _ (occOf Φ j r') rfl hr').1
      have he : entry Φ (occOf Φ j r') = gv Φ j 0 r' := by simp [entry, occJ_of, occR_of]
      rw [he] at h2
      exact (hu _).trans (h2.trans h1)
  intro x y
  exact (hall x).symm.trans (hall y)

end P156

open private OMA.R_mo_156324_R1.Wire OMA.R_mo_156324_R1.Ports OMA.R_mo_156324_R1.Loopless
  OMA.R_mo_156324_R1.encodeWire OMA.R_mo_156324_R1.Decomposes OMA.R_mo_156324_R1.WireHamilton
  OMA.R_mo_156324_R1.contracted OMA.R_mo_156324_R1.coloredArc from OMAReductions.R_mo_156324_R1

namespace P156

section Conj

variable {V V' : Type} (e : V ≃ V')

def conjW (w : Equiv.Perm (V × Bool)) : Equiv.Perm (V' × Bool) :=
  ((e.prodCongr (Equiv.refl Bool)).symm.trans w).trans (e.prodCongr (Equiv.refl Bool))

theorem conjW_apply (w : Equiv.Perm (V × Bool)) (x : V' × Bool) :
    conjW e w x = ((e (w (e.symm x.1, x.2)).1), (w (e.symm x.1, x.2)).2) := rfl

theorem conjW_symm_apply (w : Equiv.Perm (V × Bool)) (x : V' × Bool) :
    (conjW e w).symm x = ((e (w.symm (e.symm x.1, x.2)).1), (w.symm (e.symm x.1, x.2)).2) := rfl

theorem decV_conj (w : Equiv.Perm (V × Bool)) (h : DecV w) : DecV (conjW e w) := by
  obtain ⟨paint, hout, hin, hconn⟩ := h
  refine ⟨fun p => paint (e.symm p.1, p.2), fun i => hout (e.symm i), fun i => ?_, fun b => ?_⟩
  · simp only [conjW_symm_apply, Equiv.symm_apply_apply]
    exact hin (e.symm i)
  · have hmap : ∀ x y, (cGraph w paint b).Adj x y →
        (cGraph (conjW e w) (fun p => paint (e.symm p.1, p.2)) b).Adj (e x) (e y) := by
      rintro x y ⟨hxy, ⟨p, hp1, hp2, hp3⟩ | ⟨p, hp1, hp2, hp3⟩⟩
      · refine ⟨fun h => hxy (e.injective h), Or.inl ⟨(e p.1, p.2), by rw [hp1], ?_, ?_⟩⟩
        · simp [conjW_apply, hp2]
        · simpa using hp3
      · refine ⟨fun h => hxy (e.injective h), Or.inr ⟨(e p.1, p.2), by rw [hp1], ?_, ?_⟩⟩
        · simp [conjW_apply, hp2]
        · simpa using hp3
    let f : cGraph w paint b →g cGraph (conjW e w) (fun p => paint (e.symm p.1, p.2)) b :=
      ⟨e, fun h => hmap _ _ h⟩
    intro u v
    have := SimpleGraph.Reachable.map f (hconn b (e.symm u) (e.symm v))
    simpa [f] using this

theorem conjW_conjW (w : Equiv.Perm (V × Bool)) : conjW e.symm (conjW e w) = w := by
  ext x <;> simp [conjW_apply]

theorem decV_conj_iff (w : Equiv.Perm (V × Bool)) : DecV (conjW e w) ↔ DecV w :=
  ⟨fun h => by simpa [conjW_conjW] using decV_conj e.symm _ h, decV_conj e w⟩

end Conj

section Num

variable (Φ : Inst)

abbrev NN : ℕ := kk Φ + (kk Φ + nc Φ * 18)

def vnum : Vx Φ ≃ Fin (NN Φ) :=
  (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _)
    ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv))).trans
    ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv)

theorem vnum_u (v : Fin (kk Φ)) : (vnum Φ (uv Φ v)).val = v.val := by
  simp [vnum, uv]

theorem vnum_w (v : Fin (kk Φ)) : (vnum Φ (wv Φ v)).val = kk Φ + v.val := by
  simp [vnum, wv]

theorem vnum_g (j : Fin (nc Φ)) (l : Fin 6) (r : Fin 3) :
    (vnum Φ (gv Φ j l r)).val = kk Φ + (kk Φ + (r.val + 3 * l.val + 18 * j.val)) := by
  have h1 : ∀ x : Fin 6 × Fin 3, (finProdFinEquiv x).val = x.2.val + 3 * x.1.val :=
    fun x => finProdFinEquiv_apply_val x
  simp [vnum, gv, h1]

def wireF : Equiv.Perm (Fin (NN Φ) × Bool) := conjW (vnum Φ) (wireV Φ)

theorem loop_free (x : Vx Φ × Bool) : (wout Φ x).1 ≠ x.1 := by
  rcases x with ⟨(v | v | ⟨j, l, r⟩), (_ | _)⟩
  · simp only [wout]; split_ifs <;> simp [entry, gv, wv]
  · simp [wout, wv]
  · simp [wout, uv]
  · simp [wout, uv]
  · simp only [wout, gv, ne_eq, Sum.inr.injEq, Prod.mk.injEq, true_and]
    intro h; exact fin3_ne_succ r h.symm
  · simp only [wout]
    split_ifs with h1 h2
    · simp only [gv, ne_eq, Sum.inr.injEq, Prod.mk.injEq, true_and, and_true]
      intro h; have := congrArg Fin.val h; simp at this
    · have hl : l = 5 := Fin.ext (by omega)
      subst hl
      simp [entry, gv]
    · simp [wv, gv]

end Num

end P156

open private OMA.R_mo_156324_R1.Wire OMA.R_mo_156324_R1.Ports OMA.R_mo_156324_R1.Loopless
  OMA.R_mo_156324_R1.encodeWire OMA.R_mo_156324_R1.Decomposes OMA.R_mo_156324_R1.WireHamilton
  OMA.R_mo_156324_R1.contracted OMA.R_mo_156324_R1.coloredArc from OMAReductions.R_mo_156324_R1

namespace P156

theorem encodeWire_inj {n : ℕ} {w w' : RWire n}
    (h : OMA.R_mo_156324_R1.encodeWire w = OMA.R_mo_156324_R1.encodeWire w') : w = w' := by
  ext1 x
  have h1 := encodeWire_getD w ((ptE n).symm x) ((ptE n).symm (w' x))
  have h2 := encodeWire_getD w' ((ptE n).symm x) ((ptE n).symm (w' x))
  rw [h, h2] at h1
  simp only [Equiv.apply_symm_apply] at h1
  exact of_decide_eq_true (h1.symm.trans (by simp))

theorem loopless_F (Φ : Inst) : OMA.R_mo_156324_R1.Loopless (wireF Φ) := by
  intro p
  change (vnum Φ (wout Φ ((vnum Φ).symm p.1, p.2)).1) ≠ p.1
  intro h
  apply loop_free Φ ((vnum Φ).symm p.1, p.2)
  apply (vnum Φ).injective
  rw [h]
  simp

theorem wireHamilton_iff (Φ : Inst) :
    OMA.R_mo_156324_R1.WireHamilton (OMA.R_mo_156324_R1.encodeWire (wireF Φ)) ↔ Φ.Feasible := by
  constructor
  · rintro ⟨n, -, w, -, he, hd⟩
    have hl := congrArg List.length he
    rw [length_encodeWire, length_encodeWire] at hl
    have hn : n = NN Φ := by
      have : 2 * n = 2 * NN Φ := Nat.mul_self_inj.mp hl
      omega
    subst hn
    have hw := encodeWire_inj he
    subst hw
    exact dec_feasible Φ ((decV_conj_iff (vnum Φ) (wireV Φ)).mp hd)
  · intro h
    exact ⟨NN Φ, by unfold NN kk; omega, wireF Φ, loopless_F Φ, rfl,
      (decV_conj_iff (vnum Φ) (wireV Φ)).mpr (feasible_dec Φ h)⟩

end P156

namespace P156

open Computability Turing

def kF (F : ThreeSATInstance) : ℕ := 2 * F.numVars + 2 * F.clauses.length + 1 + 2

def NF (F : ThreeSATInstance) : ℕ := kF F + (kF F + (F.numVars + 3 * F.clauses.length) * 18)

def ENT (k a : ℕ) : Bool := decide (2 * k ≤ a) && decide ((a - 2 * k) % 18 < 3)

def occA (k a : ℕ) : ℕ := 3 * ((a - 2 * k) / 18) + (a - 2 * k) % 3

def noneBef (F : ThreeSATInstance) (v o : ℕ) : Bool := (z6 o).all (fun p => !decide (varN F p = v))

def noneBtw (F : ThreeSATInstance) (v o s : ℕ) : Bool :=
  (z6 s).all (fun p => !(decide (o < p) && decide (varN F p = v)))

def bU0 (F : ThreeSATInstance) (a Q : ℕ) : Bool :=
  (decide (Q % 2 = 1) && ENT (kF F) (Q / 2) && decide (varN F (occA (kF F) (Q / 2)) = a) &&
      noneBef F a (occA (kF F) (Q / 2))) ||
    (decide (Q % 2 = 0) && decide (Q / 2 = kF F + a) && noneBef F a (nO F))

def bX (F : ThreeSATInstance) (o Q : ℕ) : Bool :=
  (decide (Q % 2 = 1) && ENT (kF F) (Q / 2) && decide (o < occA (kF F) (Q / 2)) &&
      decide (varN F (occA (kF F) (Q / 2)) = varN F o) && noneBtw F (varN F o) o (occA (kF F) (Q / 2))) ||
    (decide (Q % 2 = 0) && decide (Q / 2 = kF F + varN F o) && noneBtw F (varN F o) o (nO F))

def bitW (F : ThreeSATInstance) (P Q : ℕ) : Bool :=
  if decide (P / 2 < kF F) then
    (if decide (P % 2 = 1) then decide (Q / 2 = kF F + P / 2) && decide (Q % 2 = 1)
     else bU0 F (P / 2) Q)
  else if decide (P / 2 < 2 * kF F) then
    (if decide (P % 2 = 0) then decide (Q / 2 = (P / 2 - kF F + 1) % kF F) && decide (Q % 2 = 0)
     else decide (Q / 2 = (P / 2 - kF F + kF F - 1) % kF F) && decide (Q % 2 = 1))
  else
    (if decide (P % 2 = 0) then
      decide (Q / 2 = 2 * kF F + 18 * ((P / 2 - 2 * kF F) / 18) + 3 * ((P / 2 - 2 * kF F) % 18 / 3) +
        ((P / 2 - 2 * kF F) % 3 + 1) % 3) && decide (Q % 2 = 0)
     else if decide ((P / 2 - 2 * kF F) % 18 / 3 < 5) then decide (Q / 2 = P / 2 + 3) && decide (Q % 2 = 1)
     else bX F (3 * ((P / 2 - 2 * kF F) / 18) + (P / 2 - 2 * kF F) % 3) Q)

def redW (F : ThreeSATInstance) : List Bool :=
  (z6 (2 * NF F * (2 * NF F))).map (fun i => bitW F (i / (2 * NF F)) (i % (2 * NF F)))

section M

variable {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {F : α → ThreeSATInstance}
  (hF : ComputableInPolyTime ea encodeThreeSAT F)

include hF

theorem ckF : ComputableInPolyTime ea unaryUnit (fun x => kF (F x)) :=
  (qadd (qadd (qadd (qmul (qconst 2) (cnv hF)) (qmul (qconst 2) (cnm hF))) (qconst 1)) (qconst 2)).of_eq
    fun _ => rfl

theorem cNF : ComputableInPolyTime ea unaryUnit (fun x => NF (F x)) :=
  (qadd (ckF hF) (qadd (ckF hF) (qmul (qadd (cnv hF) (qmul (qconst 3) (cnm hF))) (qconst 18)))).of_eq
    fun _ => rfl

theorem cENT {a : α → ℕ} (ha : ComputableInPolyTime ea unaryUnit a) :
    ComputableInPolyTime ea encodeBool (fun x => ENT (kF (F x)) (a x)) :=
  ((qle (qmul (qconst 2) (ckF hF)) ha).and
    (qlt (qmod (qsub ha (qmul (qconst 2) (ckF hF))) (qconst 18)) (qconst 3))).of_eq fun _ => rfl

theorem coccA {a : α → ℕ} (ha : ComputableInPolyTime ea unaryUnit a) :
    ComputableInPolyTime ea unaryUnit (fun x => occA (kF (F x)) (a x)) :=
  (qadd (qmul (qconst 3) (qdiv (qsub ha (qmul (qconst 2) (ckF hF))) (qconst 18)))
    (qmod (qsub ha (qmul (qconst 2) (ckF hF))) (qconst 3))).of_eq fun _ => rfl

theorem cnoneBef {v o : α → ℕ} (hv : ComputableInPolyTime ea unaryUnit v)
    (ho : ComputableInPolyTime ea unaryUnit o) :
    ComputableInPolyTime ea encodeBool (fun x => noneBef (F x) (v x) (o x)) := by
  have hF1 : ComputableInPolyTime (E1 ea) encodeThreeSAT (fun p : α × ℕ => F p.1) := qfst.comp hF
  have hv1 : ComputableInPolyTime (E1 ea) unaryUnit (fun p : α × ℕ => v p.1) := qfst.comp hv
  exact (ho.forall_lt (qeq (cvarN hF1 qsnd) hv1).not).of_eq fun _ => rfl

theorem cnoneBtw {v o s : α → ℕ} (hv : ComputableInPolyTime ea unaryUnit v)
    (ho : ComputableInPolyTime ea unaryUnit o) (hs : ComputableInPolyTime ea unaryUnit s) :
    ComputableInPolyTime ea encodeBool (fun x => noneBtw (F x) (v x) (o x) (s x)) := by
  have hF1 : ComputableInPolyTime (E1 ea) encodeThreeSAT (fun p : α × ℕ => F p.1) := qfst.comp hF
  have hv1 : ComputableInPolyTime (E1 ea) unaryUnit (fun p : α × ℕ => v p.1) := qfst.comp hv
  have ho1 : ComputableInPolyTime (E1 ea) unaryUnit (fun p : α × ℕ => o p.1) := qfst.comp ho
  exact (hs.forall_lt ((qlt ho1 qsnd).and (qeq (cvarN hF1 qsnd) hv1)).not).of_eq fun _ => rfl

theorem cbU0 {a Q : α → ℕ} (ha : ComputableInPolyTime ea unaryUnit a)
    (hQ : ComputableInPolyTime ea unaryUnit Q) :
    ComputableInPolyTime ea encodeBool (fun x => bU0 (F x) (a x) (Q x)) := by
  have hq2 := qdiv hQ (qconst 2)
  have hoc := coccA hF hq2
  exact (((((qeq (qmod hQ (qconst 2)) (qconst 1)).and (cENT hF hq2)).and (qeq (cvarN hF hoc) ha)).and
    (cnoneBef hF ha hoc)).or
    (((qeq (qmod hQ (qconst 2)) (qconst 0)).and (qeq hq2 (qadd (ckF hF) ha))).and
      (cnoneBef hF ha (cnO hF)))).of_eq fun _ => rfl

theorem cbX {o Q : α → ℕ} (ho : ComputableInPolyTime ea unaryUnit o)
    (hQ : ComputableInPolyTime ea unaryUnit Q) :
    ComputableInPolyTime ea encodeBool (fun x => bX (F x) (o x) (Q x)) := by
  have hq2 := qdiv hQ (qconst 2)
  have hoc := coccA hF hq2
  have hvo := cvarN hF ho
  exact ((((((qeq (qmod hQ (qconst 2)) (qconst 1)).and (cENT hF hq2)).and (qlt ho hoc)).and
    (qeq (cvarN hF hoc) hvo)).and (cnoneBtw hF hvo ho hoc)).or
    (((qeq (qmod hQ (qconst 2)) (qconst 0)).and (qeq hq2 (qadd (ckF hF) hvo))).and
      (cnoneBtw hF hvo ho (cnO hF)))).of_eq fun _ => rfl

theorem cbitW {P Q : α → ℕ} (hP : ComputableInPolyTime ea unaryUnit P)
    (hQ : ComputableInPolyTime ea unaryUnit Q) :
    ComputableInPolyTime ea encodeBool (fun x => bitW (F x) (P x) (Q x)) := by
  have hk := ckF hF
  have ha := qdiv hP (qconst 2)
  have hq2 := qdiv hQ (qconst 2)
  have hc := qmod hP (qconst 2)
  have hd := qmod hQ (qconst 2)
  have hg := qsub ha (qmul (qconst 2) hk)
  refine ((qlt ha hk).ite ((qeq hc (qconst 1)).ite ((qeq hq2 (qadd hk ha)).and (qeq hd (qconst 1)))
      (cbU0 hF ha hQ))
    ((qlt ha (qmul (qconst 2) hk)).ite
      ((qeq hc (qconst 0)).ite ((qeq hq2 (qmod (qadd (qsub ha hk) (qconst 1)) hk)).and (qeq hd (qconst 0)))
        ((qeq hq2 (qmod (qsub (qadd (qsub ha hk) hk) (qconst 1)) hk)).and (qeq hd (qconst 1))))
      ((qeq hc (qconst 0)).ite
        ((qeq hq2 (qadd (qadd (qadd (qmul (qconst 2) hk) (qmul (qconst 18) (qdiv hg (qconst 18))))
          (qmul (qconst 3) (qdiv (qmod hg (qconst 18)) (qconst 3))))
          (qmod (qadd (qmod hg (qconst 3)) (qconst 1)) (qconst 3)))).and (qeq hd (qconst 0)))
        ((qlt (qdiv (qmod hg (qconst 18)) (qconst 3)) (qconst 5)).ite
          ((qeq hq2 (qadd ha (qconst 3))).and (qeq hd (qconst 1)))
          (cbX hF (qadd (qmul (qconst 3) (qdiv hg (qconst 18))) (qmod hg (qconst 3))) hQ))))).of_eq ?_
  intro x
  rfl

end M

theorem credW : ComputableInPolyTime encodeThreeSAT (id : List Bool → List Bool) redW := by
  have hF : ComputableInPolyTime encodeThreeSAT encodeThreeSAT (fun F : ThreeSATInstance => F) :=
    computableInPolyTime_id _
  have hF1 : ComputableInPolyTime (E1 encodeThreeSAT) encodeThreeSAT (fun p : ThreeSATInstance × ℕ => p.1) :=
    qfst
  have hN1 := qmul (qconst 2) (cNF hF1)
  have hi : ComputableInPolyTime (E1 encodeThreeSAT) unaryUnit (fun p : ThreeSATInstance × ℕ => p.2) := qsnd
  exact ((qmul (qmul (qconst 2) (cNF hF)) (qmul (qconst 2) (cNF hF))).build_bool_list
    (cbitW hF1 (qdiv hi hN1) (qmod hi hN1))).of_eq fun _ => rfl

end P156

open private OMA.R_mo_156324_R1.Wire OMA.R_mo_156324_R1.encodeWire from OMAReductions.R_mo_156324_R1

namespace P156

open Computability

section C

variable (F : ThreeSATInstance)

theorem kk_eq : kk (toM (toS3 F)) = kF F := rfl

theorem nc_eq : nc (toM (toS3 F)) = F.numVars + 3 * F.clauses.length := nc_toM _

theorem NN_eq : NN (toM (toS3 F)) = NF F := by
  unfold NN NF
  rw [kk_eq, nc_eq]

def pidx (y : Vx (toM (toS3 F))) (c : Bool) : ℕ := 2 * (vnum (toM (toS3 F)) y).val + c.toNat

theorem vnum_entry (o : Fin (nc (toM (toS3 F)) * 3)) :
    (vnum (toM (toS3 F)) (entry (toM (toS3 F)) o)).val = 2 * kF F + 18 * (o.val / 3) + o.val % 3 := by
  have h1 : (occJ (toM (toS3 F)) o).val = o.val / 3 := by simp [occJ]
  have h2 : (occR (toM (toS3 F)) o).val = o.val % 3 := by simp [occR]
  unfold entry
  rw [vnum_g, h1, h2, kk_eq]
  simp
  ring

theorem ent_entry (o : Fin (nc (toM (toS3 F)) * 3)) :
    ENT (kF F) (vnum (toM (toS3 F)) (entry (toM (toS3 F)) o)).val = true ∧
      occA (kF F) (vnum (toM (toS3 F)) (entry (toM (toS3 F)) o)).val = o.val := by
  rw [vnum_entry]
  unfold ENT occA
  constructor
  · simp only [xt, decide_eq_true_eq]
    omega
  · omega

theorem entry_of_ent {a : ℕ} (ha : a < NF F) (he : ENT (kF F) a = true) :
    ∃ o : Fin (nc (toM (toS3 F)) * 3), o.val = occA (kF F) a ∧
      (vnum (toM (toS3 F)) (entry (toM (toS3 F)) o)).val = a := by
  unfold ENT at he
  simp only [xt, decide_eq_true_eq] at he
  have hN : NF F = kF F + (kF F + (F.numVars + 3 * F.clauses.length) * 18) := rfl
  have hlt : occA (kF F) a < nc (toM (toS3 F)) * 3 := by
    rw [nc_eq]
    unfold occA
    omega
  refine ⟨⟨occA (kF F) a, hlt⟩, rfl, ?_⟩
  rw [vnum_entry]
  unfold occA
  simp only
  omega

theorem pidx_u (v : Fin (kk (toM (toS3 F)))) (c : Bool) : pidx F (uv _ v) c = 2 * v.val + c.toNat := by
  simp [pidx, vnum_u]

theorem pidx_w (v : Fin (kk (toM (toS3 F)))) (c : Bool) :
    pidx F (wv _ v) c = 2 * (kF F + v.val) + c.toNat := by
  simp [pidx, vnum_w, kk_eq]

theorem fin_add_one_val (v : Fin (kk (toM (toS3 F)))) :
    ((v + 1 : Fin (kk (toM (toS3 F))))).val = (v.val + 1) % kF F := by
  rw [Fin.val_add]
  rfl

theorem bitW_u1 {P Q : ℕ} (h1 : P / 2 < kF F) (h2 : P % 2 = 1) :
    bitW F P Q = (decide (Q / 2 = kF F + P / 2) && decide (Q % 2 = 1)) := by
  unfold bitW
  rw [if_pos (decide_eq_true h1), if_pos (decide_eq_true h2)]

theorem bitW_u0 {P Q : ℕ} (h1 : P / 2 < kF F) (h2 : P % 2 = 0) : bitW F P Q = bU0 F (P / 2) Q := by
  unfold bitW
  rw [if_pos (decide_eq_true h1), if_neg (by simp [h2])]

theorem bitW_w0 {P Q : ℕ} (h1 : ¬ P / 2 < kF F) (h2 : P / 2 < 2 * kF F) (h3 : P % 2 = 0) :
    bitW F P Q = (decide (Q / 2 = (P / 2 - kF F + 1) % kF F) && decide (Q % 2 = 0)) := by
  unfold bitW
  rw [if_neg (by simp [h1]), if_pos (decide_eq_true h2), if_pos (decide_eq_true h3)]

theorem bitW_w1 {P Q : ℕ} (h1 : ¬ P / 2 < kF F) (h2 : P / 2 < 2 * kF F) (h3 : P % 2 = 1) :
    bitW F P Q = (decide (Q / 2 = (P / 2 - kF F + kF F - 1) % kF F) && decide (Q % 2 = 1)) := by
  unfold bitW
  rw [if_neg (by simp [h1]), if_pos (decide_eq_true h2), if_neg (by simp [h3])]

theorem bit_u1 (v : Fin (kk (toM (toS3 F)))) (Q : ℕ) :
    bitW F (pidx F (uv _ v) true) Q =
      decide (pidx F (wout _ (uv _ v, true)).1 (wout _ (uv _ v, true)).2 = Q) := by
  have hv : v.val < kF F := v.2
  have hw : wout _ (uv _ v, true) = (wv (toM (toS3 F)) v, true) := rfl
  rw [hw, pidx_u, pidx_w]
  generalize hP : 2 * v.val + true.toNat = P
  have e1 : P / 2 = v.val := by subst hP; simp only [xa]; omega
  have e2 : P % 2 = 1 := by subst hP; simp only [xa]; omega
  rw [bitW_u1 F (by rw [e1]; exact hv) e2, e1]
  apply q6.mpr
  simp only [xt, decide_eq_true_eq, xa]
  omega

theorem fin_sub_one_val (v : Fin (kk (toM (toS3 F)))) :
    ((v - 1 : Fin (kk (toM (toS3 F))))).val = (kF F - 1 + v.val) % kF F := by
  rw [Fin.sub_def]
  show (kk (toM (toS3 F)) - (1 : Fin (kk (toM (toS3 F)))).val + v.val) % kk (toM (toS3 F)) = _
  rw [Fin.val_one]
  rfl

theorem bit_w0 (v : Fin (kk (toM (toS3 F)))) (Q : ℕ) :
    bitW F (pidx F (wv _ v) false) Q =
      decide (pidx F (wout _ (wv _ v, false)).1 (wout _ (wv _ v, false)).2 = Q) := by
  have hv : v.val < kF F := v.2
  have hw : wout _ (wv _ v, false) = (uv (toM (toS3 F)) (v + 1), false) := rfl
  rw [hw, pidx_u, pidx_w, fin_add_one_val]
  generalize hP : 2 * (kF F + v.val) + false.toNat = P
  have e1 : P / 2 = kF F + v.val := by subst hP; simp only [xn]; omega
  have e2 : P % 2 = 0 := by subst hP; simp only [xn]; omega
  rw [bitW_w0 F (by rw [e1]; omega) (by rw [e1]; omega) e2, e1,
    show kF F + v.val - kF F + 1 = v.val + 1 by omega]
  apply q6.mpr
  simp only [xt, decide_eq_true_eq, xn]
  omega

theorem bit_w1 (v : Fin (kk (toM (toS3 F)))) (Q : ℕ) :
    bitW F (pidx F (wv _ v) true) Q =
      decide (pidx F (wout _ (wv _ v, true)).1 (wout _ (wv _ v, true)).2 = Q) := by
  have hv : v.val < kF F := v.2
  have hw : wout _ (wv _ v, true) = (uv (toM (toS3 F)) (v - 1), true) := rfl
  rw [hw, pidx_u, pidx_w, fin_sub_one_val]
  generalize hP : 2 * (kF F + v.val) + true.toNat = P
  have e1 : P / 2 = kF F + v.val := by subst hP; simp only [xa]; omega
  have e2 : P % 2 = 1 := by subst hP; simp only [xa]; omega
  rw [bitW_w1 F (by rw [e1]; omega) (by rw [e1]; omega) e2, e1,
    show kF F + v.val - kF F + kF F - 1 = kF F - 1 + v.val by omega]
  apply q6.mpr
  simp only [xt, decide_eq_true_eq, xa]
  omega

theorem pidx_g (j : Fin (nc (toM (toS3 F)))) (l : Fin 6) (r : Fin 3) (c : Bool) :
    pidx F (gv _ j l r) c = 2 * (2 * kF F + 18 * j.val + 3 * l.val + r.val) + c.toNat := by
  simp only [pidx, vnum_g, kk_eq]
  ring

theorem bitW_g0 {P Q : ℕ} (h1 : ¬ P / 2 < kF F) (h2 : ¬ P / 2 < 2 * kF F) (h3 : P % 2 = 0) :
    bitW F P Q = (decide (Q / 2 = 2 * kF F + 18 * ((P / 2 - 2 * kF F) / 18) +
      3 * ((P / 2 - 2 * kF F) % 18 / 3) + ((P / 2 - 2 * kF F) % 3 + 1) % 3) && decide (Q % 2 = 0)) := by
  unfold bitW
  rw [if_neg (by simp [h1]), if_neg (by simp [h2]), if_pos (decide_eq_true h3)]

theorem bitW_g1 {P Q : ℕ} (h1 : ¬ P / 2 < kF F) (h2 : ¬ P / 2 < 2 * kF F) (h3 : P % 2 = 1)
    (h4 : (P / 2 - 2 * kF F) % 18 / 3 < 5) :
    bitW F P Q = (decide (Q / 2 = P / 2 + 3) && decide (Q % 2 = 1)) := by
  unfold bitW
  rw [if_neg (by simp [h1]), if_neg (by simp [h2]), if_neg (by simp [h3]), if_pos (decide_eq_true h4)]

theorem bitW_gx {P Q : ℕ} (h1 : ¬ P / 2 < kF F) (h2 : ¬ P / 2 < 2 * kF F) (h3 : P % 2 = 1)
    (h4 : ¬ (P / 2 - 2 * kF F) % 18 / 3 < 5) :
    bitW F P Q = bX F (3 * ((P / 2 - 2 * kF F) / 18) + (P / 2 - 2 * kF F) % 3) Q := by
  unfold bitW
  rw [if_neg (by simp [h1]), if_neg (by simp [h2]), if_neg (by simp [h3]), if_neg (by simp [h4])]

theorem bit_g0 (j : Fin (nc (toM (toS3 F)))) (l : Fin 6) (r : Fin 3) (Q : ℕ) :
    bitW F (pidx F (gv _ j l r) false) Q =
      decide (pidx F (wout _ (gv _ j l r, false)).1 (wout _ (gv _ j l r, false)).2 = Q) := by
  have hw : wout _ (gv _ j l r, false) = (gv (toM (toS3 F)) j l (r + 1), false) := rfl
  rw [hw, pidx_g, pidx_g]
  have hr1 : (r + 1 : Fin 3).val = (r.val + 1) % 3 := by rw [Fin.val_add]; rfl
  rw [hr1]
  have hl := l.2
  have hr := r.2
  generalize hP : 2 * (2 * kF F + 18 * j.val + 3 * l.val + r.val) + false.toNat = P
  have e1 : P / 2 = 2 * kF F + 18 * j.val + 3 * l.val + r.val := by
    subst hP; simp only [xn]; omega
  have e2 : P % 2 = 0 := by subst hP; simp only [xn]; omega
  rw [bitW_g0 F (by rw [e1]; omega) (by rw [e1]; omega) e2, e1]
  have f1 : (2 * kF F + 18 * j.val + 3 * l.val + r.val - 2 * kF F) / 18 = j.val := by omega
  have f2 : (2 * kF F + 18 * j.val + 3 * l.val + r.val - 2 * kF F) % 18 / 3 = l.val := by omega
  have f3 : (2 * kF F + 18 * j.val + 3 * l.val + r.val - 2 * kF F) % 3 = r.val := by omega
  rw [f1, f2, f3]
  apply q6.mpr
  simp only [xt, decide_eq_true_eq, xn]
  omega

theorem bit_g1 (j : Fin (nc (toM (toS3 F)))) (l : Fin 6) (r : Fin 3) (hl5 : l.val < 5) (Q : ℕ) :
    bitW F (pidx F (gv _ j l r) true) Q =
      decide (pidx F (wout _ (gv _ j l r, true)).1 (wout _ (gv _ j l r, true)).2 = Q) := by
  have hw : wout _ (gv _ j l r, true) = (gv (toM (toS3 F)) j ⟨l.val + 1, by omega⟩ r, true) := by
    simp [wout, gv, hl5]
  rw [hw, pidx_g, pidx_g]
  have hr := r.2
  generalize hP : 2 * (2 * kF F + 18 * j.val + 3 * l.val + r.val) + true.toNat = P
  have e1 : P / 2 = 2 * kF F + 18 * j.val + 3 * l.val + r.val := by
    subst hP; simp only [xa]; omega
  have e2 : P % 2 = 1 := by subst hP; simp only [xa]; omega
  have f2 : (P / 2 - 2 * kF F) % 18 / 3 < 5 := by rw [e1]; omega
  rw [bitW_g1 F (by rw [e1]; omega) (by rw [e1]; omega) e2 f2, e1]
  apply q6.mpr
  simp only [xt, decide_eq_true_eq, xa]
  omega

theorem noneBef_iff (v o : ℕ) : noneBef F v o = true ↔ ∀ p < o, varN F p ≠ v := by
  simp [noneBef]

theorem vk_val (o : Fin (nc (toM (toS3 F)) * 3)) : (vk (toM (toS3 F)) o).val = varN F o.val := by
  rw [← var_val F o.val o.2]
  rfl

theorem occK_ne_iff (v : Fin (kk (toM (toS3 F)))) :
    (occK (toM (toS3 F)) v).Nonempty ↔ ∃ p < nO F, varN F p = v.val := by
  constructor
  · rintro ⟨o, ho⟩
    simp only [occK, z3, zf, true_and] at ho
    refine ⟨o.val, by rw [nO_eq]; exact o.2, ?_⟩
    rw [← vk_val, ho]
  · rintro ⟨p, hp, hv⟩
    rw [nO_eq] at hp
    refine ⟨⟨p, hp⟩, ?_⟩
    simp only [occK, z3, zf, true_and]
    apply Fin.ext
    rw [vk_val]
    exact hv

theorem min_char (v : Fin (kk (toM (toS3 F)))) (h : (occK (toM (toS3 F)) v).Nonempty)
    (o : Fin (nc (toM (toS3 F)) * 3)) :
    (occK (toM (toS3 F)) v).min' h = o ↔ (varN F o.val = v.val ∧ ∀ p < o.val, varN F p ≠ v.val) := by
  constructor
  · rintro rfl
    obtain ⟨h1, -⟩ := min_occK (toM (toS3 F)) h
    refine ⟨by rw [← vk_val, h1], fun p hp hpv => ?_⟩
    have hp' : p < nc (toM (toS3 F)) * 3 := lt_trans hp ((occK (toM (toS3 F)) v).min' h).2
    have hmem : (⟨p, hp'⟩ : Fin _) ∈ occK (toM (toS3 F)) v := by
      simp only [occK, z3, zf, true_and]
      apply Fin.ext
      rw [vk_val]
      exact hpv
    have := xb _ _ hmem
    exact absurd hp (not_lt.mpr this)
  · rintro ⟨h1, h2⟩
    have hmem : o ∈ occK (toM (toS3 F)) v := by
      simp only [occK, z3, zf, true_and]
      apply Fin.ext
      rw [vk_val]
      exact h1
    apply le_antisymm (xb _ _ hmem)
    by_contra hc
    push Not at hc
    have hm := (z3.mp (q5 _ h)).2
    exact h2 _ hc (by rw [← vk_val, hm])

theorem bit_u0 (v : Fin (kk (toM (toS3 F)))) (Q : ℕ) (hQ : Q < 2 * NF F) :
    bitW F (pidx F (uv _ v) false) Q =
      decide (pidx F (wout _ (uv _ v, false)).1 (wout _ (uv _ v, false)).2 = Q) := by
  have hv : v.val < kF F := v.2
  rw [pidx_u]
  generalize hP : 2 * v.val + false.toNat = P
  have e1 : P / 2 = v.val := by subst hP; simp only [xn]; omega
  have e2 : P % 2 = 0 := by subst hP; simp only [xn]; omega
  rw [bitW_u0 F (by rw [e1]; exact hv) e2, e1]
  apply q6.mpr
  rw [decide_eq_true_iff]
  unfold bU0
  simp only [ju, xt, decide_eq_true_eq]
  by_cases h : (occK (toM (toS3 F)) v).Nonempty
  · have hw : wout _ (uv _ v, false) = (entry (toM (toS3 F)) ((occK _ v).min' h), true) := by
      simp [wout, uv, h]
    rw [hw]
    simp only [pidx, xa]
    obtain ⟨hmv, hmb⟩ := (min_char F v h ((occK (toM (toS3 F)) v).min' h)).mp rfl
    constructor
    · rintro (⟨⟨⟨hq1, hent⟩, hvar⟩, hnb⟩ | ⟨⟨hq0, hqa⟩, hnb⟩)
      · obtain ⟨o, ho1, ho2⟩ := entry_of_ent F (by omega) hent
        have hom : (occK (toM (toS3 F)) v).min' h = o :=
          (min_char F v h o).mpr ⟨by rw [ho1]; exact hvar, by rw [ho1]; exact (noneBef_iff F _ _).mp hnb⟩
        rw [hom, ho2]
        omega
      · obtain ⟨p, hp, hpv⟩ := (occK_ne_iff F v).mp h
        exact absurd hpv ((noneBef_iff F _ _).mp hnb p hp)
    · intro hQe
      left
      obtain ⟨hE, hO⟩ := ent_entry F ((occK (toM (toS3 F)) v).min' h)
      have hq2 : Q / 2 = (vnum (toM (toS3 F)) (entry (toM (toS3 F)) ((occK _ v).min' h))).val := by omega
      refine ⟨⟨⟨by omega, by rw [hq2]; exact hE⟩, by rw [hq2, hO]; exact hmv⟩, ?_⟩
      rw [hq2, hO]
      exact (noneBef_iff F _ _).mpr hmb
  · have hw : wout _ (uv _ v, false) = (wv (toM (toS3 F)) v, false) := by simp [wout, uv, h]
    rw [hw, pidx_w]
    simp only [xn]
    constructor
    · rintro (⟨⟨⟨hq1, hent⟩, hvar⟩, hnb⟩ | ⟨⟨hq0, hqa⟩, hnb⟩)
      · exfalso
        obtain ⟨o, ho1, ho2⟩ := entry_of_ent F (by omega) hent
        apply h
        exact (occK_ne_iff F v).mpr ⟨o.val, by rw [nO_eq]; exact o.2, by rw [ho1]; exact hvar⟩
      · omega
    · intro hQe
      right
      exact ⟨⟨by omega, by omega⟩,
        (noneBef_iff F _ _).mpr fun p hp hpv => h ((occK_ne_iff F v).mpr ⟨p, hp, hpv⟩)⟩

theorem noneBtw_iff (v o s : ℕ) : noneBtw F v o s = true ↔ ∀ p < s, o < p → varN F p ≠ v := by
  simp only [noneBtw, List.all_eq_true, q1, Bool.not_eq_true', k8,
    decide_eq_false_iff_not]
  constructor
  · intro h p hp hop hv
    rcases h p hp with h1 | h1
    · exact h1 hop
    · exact h1 hv
  · intro h p hp
    by_cases hop : o < p
    · exact Or.inr (h p hp hop)
    · exact Or.inl hop

theorem varN_eq_iff (o p : Fin (nc (toM (toS3 F)) * 3)) :
    var (toM (toS3 F)) p = var (toM (toS3 F)) o ↔ varN F p.val = varN F o.val := by
  rw [← var_val F p.val p.2, ← var_val F o.val o.2, Fin.val_inj]

theorem occOf_val (j : Fin (nc (toM (toS3 F)))) (r : Fin 3) :
    (occOf (toM (toS3 F)) j r).val = 3 * j.val + r.val := by
  simp [occOf, finProdFinEquiv_apply_val]
  ring

theorem bit_gx (j : Fin (nc (toM (toS3 F)))) (r : Fin 3) (Q : ℕ) (hQ : Q < 2 * NF F) :
    bitW F (pidx F (gv _ j 5 r) true) Q =
      decide (pidx F (wout _ (gv _ j 5 r, true)).1 (wout _ (gv _ j 5 r, true)).2 = Q) := by
  have hr := r.2
  rw [pidx_g]
  generalize hP : 2 * (2 * kF F + 18 * j.val + 3 * (5 : Fin 6).val + r.val) + true.toNat = P
  have h5 : (5 : Fin 6).val = 5 := rfl
  have e1 : P / 2 = 2 * kF F + 18 * j.val + 15 + r.val := by
    subst hP; simp only [xa, h5]; omega
  have e2 : P % 2 = 1 := by subst hP; simp only [xa]; omega
  have f4 : ¬ (P / 2 - 2 * kF F) % 18 / 3 < 5 := by rw [e1]; omega
  rw [bitW_gx F (by rw [e1]; omega) (by rw [e1]; omega) e2 f4, e1]
  have f5 : 3 * ((2 * kF F + 18 * j.val + 15 + r.val - 2 * kF F) / 18) +
      (2 * kF F + 18 * j.val + 15 + r.val - 2 * kF F) % 3 = (occOf (toM (toS3 F)) j r).val := by
    rw [occOf_val]; omega
  rw [f5]
  set o := occOf (toM (toS3 F)) j r with ho
  apply q6.mpr
  rw [decide_eq_true_iff]
  unfold bX
  simp only [ju, xt, decide_eq_true_eq]
  have hwo : (wout _ (gv _ j 5 r, true)) = if o < succ (toM (toS3 F)) o then
      (entry (toM (toS3 F)) (succ (toM (toS3 F)) o), true) else (wv (toM (toS3 F)) (vk (toM (toS3 F)) o), false) := by
    simp [wout, gv, ho]
  rw [hwo]
  by_cases hs : o < succ (toM (toS3 F)) o
  · rw [if_pos hs]
    simp only [pidx, xa]
    have hsv : varN F (succ (toM (toS3 F)) o).val = varN F o.val :=
      (varN_eq_iff F o _).mp (var_succ _ o)
    have hsc := (succ_char (toM (toS3 F)) o (succ (toM (toS3 F)) o)).mp rfl
    have hbtw : ∀ p < (succ (toM (toS3 F)) o).val, o.val < p → varN F p ≠ varN F o.val := by
      intro p hp hop hpv
      rcases hsc.2 with ⟨-, hno⟩ | ⟨hle, -⟩
      · have hp' : p < nc (toM (toS3 F)) * 3 := lt_trans hp (succ (toM (toS3 F)) o).2
        exact hno ⟨p, hp'⟩ hop hp ((varN_eq_iff F o ⟨p, hp'⟩).mpr hpv)
      · exact absurd hs (not_lt.mpr hle)
    constructor
    · rintro (⟨⟨⟨⟨hq1, hent⟩, hlt⟩, hvar⟩, hnb⟩ | ⟨⟨hq0, hqa⟩, hnb⟩)
      · obtain ⟨o', ho1, ho2⟩ := entry_of_ent F (by omega) hent
        have hso : succ (toM (toS3 F)) o = o' := by
          rw [succ_char]
          refine ⟨(varN_eq_iff F o o').mpr (by rw [ho1]; exact hvar), Or.inl ⟨by
            rw [Fin.lt_def, ho1]; exact hlt, fun p hp1 hp2 hpv => ?_⟩⟩
          rw [Fin.lt_def] at hp1 hp2
          rw [ho1] at hp2
          exact (noneBtw_iff F _ _ _).mp hnb p.val hp2 hp1 ((varN_eq_iff F o p).mp hpv)
        rw [hso, ho2]
        omega
      · exact absurd hsv ((noneBtw_iff F _ _ _).mp hnb _ (by rw [nO_eq]; exact (succ _ o).2) hs)
    · intro hQe
      left
      obtain ⟨hE, hO⟩ := ent_entry F (succ (toM (toS3 F)) o)
      have hq2 : Q / 2 = (vnum (toM (toS3 F)) (entry (toM (toS3 F)) (succ (toM (toS3 F)) o))).val := by omega
      refine ⟨⟨⟨⟨by omega, by rw [hq2]; exact hE⟩, by rw [hq2, hO]; exact hs⟩, by rw [hq2, hO]; exact hsv⟩, ?_⟩
      rw [hq2, hO]
      exact (noneBtw_iff F _ _ _).mpr hbtw
  · rw [if_neg hs]
    simp only [pidx, xn, vnum_w, kk_eq, vk_val]
    have hlast := (last_iff (toM (toS3 F)) o).mp hs
    have hnone : ∀ p < nO F, o.val < p → varN F p ≠ varN F o.val := by
      intro p hp hop hpv
      rw [nO_eq] at hp
      have := hlast ⟨p, hp⟩ ((varN_eq_iff F o ⟨p, hp⟩).mpr hpv)
      exact absurd hop (not_lt.mpr this)
    constructor
    · rintro (⟨⟨⟨⟨hq1, hent⟩, hlt⟩, hvar⟩, hnb⟩ | ⟨⟨hq0, hqa⟩, hnb⟩)
      · exfalso
        obtain ⟨o', ho1, ho2⟩ := entry_of_ent F (by omega) hent
        exact hnone o'.val (by rw [nO_eq]; exact o'.2) (by rw [ho1]; exact hlt) (by rw [ho1]; exact hvar)
      · omega
    · intro hQe
      right
      exact ⟨⟨by omega, by omega⟩, (noneBtw_iff F _ _ _).mpr hnone⟩

theorem ptE_sv (n : ℕ) (p : Fin n × Bool) : ((ptE n).symm p).val = p.1.val * 2 + p.2.toNat := rfl

theorem bit_spec (y : Vx (toM (toS3 F))) (c : Bool) (Q : ℕ) (hQ : Q < 2 * NF F) :
    bitW F (pidx F y c) Q = decide (pidx F (wout _ (y, c)).1 (wout _ (y, c)).2 = Q) := by
  rcases y with v | v | ⟨j, l, r⟩
  · cases c
    · exact bit_u0 F v Q hQ
    · exact bit_u1 F v Q
  · cases c
    · exact bit_w0 F v Q
    · exact bit_w1 F v Q
  · cases c
    · exact bit_g0 F j l r Q
    · by_cases hl : l.val < 5
      · exact bit_g1 F j l r hl Q
      · have h5 : l = 5 := Fin.ext (by have := l.2; simp; omega)
        subst h5
        exact bit_gx F j r Q hQ

theorem redW_eq : redW F = OMA.R_mo_156324_R1.encodeWire (wireF (toM (toS3 F))) := by
  have hN := NN_eq F
  apply mat_ext (n := 2 * NF F)
  · simp [redW]
  · rw [length_encodeWire, hN]
  intro P Q hP hQ
  have hlt : P * (2 * NF F) + Q < 2 * NF F * (2 * NF F) := by nlinarith
  rw [show redW F = (z6 (2 * NF F * (2 * NF F))).map
      (fun i => bitW F (i / (2 * NF F)) (i % (2 * NF F))) from rfl,
    jf _ _ (by simpa using hlt), jr, jk, (dm hQ).1, (dm hQ).2]
  have hP' : P < 2 * NN (toM (toS3 F)) := by rw [hN]; exact hP
  have hQ' : Q < 2 * NN (toM (toS3 F)) := by rw [hN]; exact hQ
  have e := encodeWire_getD (wireF (toM (toS3 F))) ⟨P, hP'⟩ ⟨Q, hQ'⟩
  rw [show P * (2 * NF F) + Q = (⟨P, hP'⟩ : Fin (2 * NN (toM (toS3 F)))).val * (2 * NN (toM (toS3 F))) +
    (⟨Q, hQ'⟩ : Fin (2 * NN (toM (toS3 F)))).val by simp [hN], e]
  set z := ptE (NN (toM (toS3 F))) ⟨P, hP'⟩ with hz
  set y := (vnum (toM (toS3 F))).symm z.1 with hy
  have hPy : P = pidx F y z.2 := by
    have h1 : (ptE_val (NN (toM (toS3 F))) ⟨P, hP'⟩) = _ := rfl
    have hv := ptE_val (NN (toM (toS3 F))) ⟨P, hP'⟩
    simp only [pidx, hy, Equiv.apply_symm_apply]
    rw [← hz] at hv
    simp only at hv
    omega
  rw [hPy, bit_spec F y z.2 Q hQ]
  apply q6.mpr
  simp only [decide_eq_true_iff]
  have hw : wireF (toM (toS3 F)) z = (vnum (toM (toS3 F)) (wout _ (y, z.2)).1, (wout _ (y, z.2)).2) := rfl
  rw [hw]
  have hQv := ptE_val (NN (toM (toS3 F))) ⟨Q, hQ'⟩
  simp only at hQv
  constructor
  · intro h
    rw [← (ptE (NN (toM (toS3 F)))).apply_symm_apply (vnum (toM (toS3 F)) (wout _ (y, z.2)).1,
      (wout _ (y, z.2)).2)]
    congr 1
    apply Fin.ext
    rw [ptE_sv]
    simp only [pidx] at h
    simp only
    omega
  · intro h
    have := congrArg (fun t => ((ptE (NN (toM (toS3 F)))).symm t).val) h
    simp only [Equiv.symm_apply_apply, ptE_sv] at this
    simp only [pidx]
    omega

end C

end P156

open private OMA.R_mo_156324_R1.WireHamilton OMA.R_mo_156324_R1.encodeWire from OMAReductions.R_mo_156324_R1

namespace P156

open Computability Turing

theorem red_ok : PolyTimeManyOneReducible encodeThreeSAT (id : List Bool → List Bool) threeSATLanguage
    {x | OMA.R_mo_156324_R1.WireHamilton x} :=
  ⟨redW, credW, fun F => by
    rw [mem_threeSATLanguage_iff, toS3_sat, ← toM_iff, ← wireHamilton_iff, ← redW_eq]
    rfl⟩

theorem h2 : OMA.R_mo_156324_R1.H2 := npHard_of_threeSAT red_ok

end P156

theorem OMA.solution : OMA.R_mo_156324_R1.H2 := P156.h2
