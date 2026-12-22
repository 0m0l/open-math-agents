import FormalConjectures.ErdosProblems.«611»
import Mathlib

/-!
# Erdős Problem 611, part (i): a negative answer

Adapted from the repository dumbjack/erdos-611-lean (JSP-000496), licensed under the Apache
License 2.0 (https://www.apache.org/licenses/LICENSE-2.0); AI-generated proofs maintained by
Hong Haomiao, building on informal arguments of Cinna Davis and on files from openai/math
(Apache-2.0). Changes: the modules were concatenated into one file with comments removed,
and the final wrapper below was added. The definitions in `JSP496.Targets` reproduce those of
Formal Conjectures (Copyright 2026 The Formal Conjectures Authors, Apache License 2.0).

For every `0 < c < 1` there are `δ > 0` and, for all large `n`, graphs on `n` vertices whose
maximal cliques all have at least `c n` vertices but whose clique transversal number is at
least `δ n`; so `τ(G) = o(n)` fails.
-/


theorem qad {c : Prop} {h : Decidable c} (hc : c) {α : Sort _} {t e : α} :
   (ite c t e) = t := if_pos hc

theorem q8 {c : Prop} {h : Decidable c} (hnc : ¬c) {α : Sort _} {t e : α} :
   (ite c t e) = e := if_neg hnc

theorem qjm {c : Prop} {h : Decidable c} (hnc : ¬c) {α : Sort _} {t : c -> α}
   {e : ¬ c -> α} : (dite c t e) = e hnc := dif_neg hnc

section

namespace JSP496

open scoped BigOperators
open Filter

def Indep {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
 ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v

def MIS {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
 Indep G S ∧ ∀ v : V, v ∉ S -> ∃ u ∈ S, G.Adj u v

def Hits {V : Type*} (G : SimpleGraph V) (T : Finset V) : Prop :=
 ∀ S : Finset V, MIS G S -> ∃ v, v ∈ S ∧ v ∈ T

def qbk {V : Type*} (G : SimpleGraph V) (r : ℝ) : Prop :=
 ∀ S : Finset V, MIS G S -> r <= (S.card : ℝ)

def qcn {V : Type*} (G : SimpleGraph V) (r : ℝ) : Prop :=
 ∀ T : Finset V, Hits G T -> r <= (T.card : ℝ)

def qcl {V : Type*} (G : SimpleGraph V) (r : ℝ) : Prop :=
 ∀ T : Finset V, Hits G T -> r < (T.card : ℝ)

def qbe {V : Type*} (G : SimpleGraph V) (s : ℕ) : Prop :=
 ∃ col : V -> Fin s, ∀ u v, G.Adj u v -> col u ≠ col v

noncomputable def qbr {n : ℕ} (G : SimpleGraph (Fin n)) (p : ℝ) : ℝ := by
 classical
 exact ∑ T : Finset (Fin n),
   if Hits G T then p ^ T.card * (1 - p) ^ (n - T.card) else 0

structure q9 (b n : ℕ) where
 graph : SimpleGraph (Fin n)
 leaves : Finset (Fin n)
 color : Fin n -> Fin b

def q9.qae {b n : ℕ} (F : q9 b n) (j : Fin b) : Finset (Fin n) :=
 F.leaves.filter fun v => F.color v = j

def q9.qac {b n : ℕ} (F : q9 b n) (j : Fin b) : Finset (Fin n) :=
 Finset.univ.filter fun v => v ∉ F.leaves ∧ F.color v = j

def q9.Valid {b n : ℕ} (F : q9 b n) : Prop :=
 Indep F.graph F.leaves ∧
 (∀ j, Indep F.graph (F.qac j)) ∧
 (∀ u v, u ∉ F.leaves -> v ∈ F.leaves -> F.graph.Adj u v -> F.color u = F.color v)

noncomputable def q9.qep {b n : ℕ} (F : q9 b n)
   (I : Finset (Fin n)) : Finset (Fin n) := by
 classical
 exact F.leaves.filter fun v => ∃ u ∈ I, F.graph.Adj u v

def q9.qbx {b n : ℕ} (F : q9 b n) (r : ℝ) : Prop :=
 ∀ I : Finset (Fin n), Indep F.graph I ->
   (∀ u ∈ I, u ∉ F.leaves) -> ((F.qep I).card : ℝ) <= r

theorem qjh {V : Type*} {G : SimpleGraph V} {T T' : Finset V}
   (hT : Hits G T) (hsub : T ⊆ T') : Hits G T' := by
 intro S hS
 obtain ⟨v, hvS, hvT⟩ := hT S hS
 exact ⟨v, hvS, hsub hvT⟩

theorem qhf {V : Type*} (G : SimpleGraph V) (S : Finset V) :
   MIS G S ↔ Indep G S ∧ ∀ T : Finset V, Indep G T -> S ⊆ T -> T = S := by
 classical
 constructor
 · rintro ⟨hI, hD⟩
   refine ⟨hI, ?_⟩
   intro T hT hST
   apply Finset.Subset.antisymm ?_ hST
   intro v hv
   by_contra hvS
   obtain ⟨u, hu, huv⟩ := hD v hvS
   exact hT u (hST hu) v hv huv
 · rintro ⟨hI, hM⟩
   refine ⟨hI, ?_⟩
   intro v hv
   by_contra h
   have hnot : ∀ u ∈ S, ¬ G.Adj u v := fun u hu huv => h ⟨u, hu, huv⟩
   have hi : Indep G (insert v S) := by
     intro u hu w hw
     rcases Finset.mem_insert.mp hu with rfl | hu'
     · rcases Finset.mem_insert.mp hw with rfl | hw'
       · exact G.loopless.irrefl _
       · exact fun hadj => hnot w hw' hadj.symm
     · rcases Finset.mem_insert.mp hw with rfl | hw'
       · exact hnot u hu'
       · exact hI u hu' w hw'
   have he := hM (insert v S) hi (Finset.subset_insert v S)
   exact hv (he ▸ Finset.mem_insert_self v S)

theorem qh6 {V : Type*} {G : SimpleGraph V} {S : Finset V}
   (hS : MIS G S) {v : V} (h : ∀ u ∈ S, ¬ G.Adj u v) : v ∈ S := by
 by_contra hv
 obtain ⟨u, hu, huv⟩ := hS.2 v hv
 exact h u hu huv

theorem qb3 {V W : Type*} (G : SimpleGraph V) (e : V ≃ W)
   (G' : SimpleGraph W) (he : ∀ u v, G'.Adj (e u) (e v) ↔ G.Adj u v)
   (S : Finset V) :
   MIS G S ↔ MIS G' (S.map e.toEmbedding) := by
 constructor
 · rintro ⟨hI, hD⟩
   refine ⟨?_, ?_⟩
   · intro x hx y hy hxy
     obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
     obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
     exact hI u hu v hv ((he u v).mp hxy)
   · intro w hw
     have hv : e.symm w ∉ S := fun h => hw (Finset.mem_map.mpr ⟨e.symm w, h, by simp⟩)
     obtain ⟨u, hu, huv⟩ := hD (e.symm w) hv
     refine ⟨e u, Finset.mem_map.mpr ⟨u, hu, rfl⟩, ?_⟩
     simpa using (he u (e.symm w)).mpr huv
 · rintro ⟨hI, hD⟩
   refine ⟨?_, ?_⟩
   · intro u hu v hv huv
     exact hI (e u) (Finset.mem_map.mpr ⟨u, hu, rfl⟩)
       (e v) (Finset.mem_map.mpr ⟨v, hv, rfl⟩) ((he u v).mpr huv)
   · intro v hv
     have hw : e v ∉ S.map e.toEmbedding := by
       intro h
       obtain ⟨u, hu, huv⟩ := Finset.mem_map.mp h
       exact hv (e.injective huv ▸ hu)
     obtain ⟨x, hx, hxv⟩ := hD (e v) hw
     obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
     exact ⟨u, hu, (he u v).mp hxv⟩

theorem qcs {J C A : Type*} (place : A -> J) (color : A -> C)
   (active : A -> Prop)
   (h : ∀ x y, active x -> active y -> color x ≠ color y -> place x = place y)
   (hm : ∃ x y, active x ∧ active y ∧ color x ≠ color y) :
   ∃ j : J, ∀ x, active x -> place x = j := by
 obtain ⟨x, y, hx, hy, hxy⟩ := hm
 refine ⟨place x, ?_⟩
 intro z hz
 by_cases hzx : color z = color x
 · have hzy : color z ≠ color y := by simpa [hzx] using hxy
   exact (h z y hz hy hzy).trans (h x y hx hy hxy).symm
 · exact h z x hz hx hzx

noncomputable def qax {r ℓ : ℕ} (B : Finset (Fin r))
   (y : Fin r -> ZMod ℓ) (j : ZMod ℓ) : Fin r -> ZMod ℓ :=
 fun i => if i ∈ B then y i + j else y i

theorem qh2 {r ℓ : ℕ} [NeZero ℓ] (B : Finset (Fin r))
   (y : Fin r -> ZMod ℓ) (j j' : ZMod ℓ) :
   (Finset.univ.filter fun i : Fin r => qax B y j i ≠ qax B y j' i) ⊆ B := by
 intro i hi
 by_contra hn
 exact (Finset.mem_filter.mp hi).2 (by simp [qax, hn])

theorem qf1 {r ℓ : ℕ} [NeZero ℓ] (B : Finset (Fin r))
   (y : Fin r -> ZMod ℓ) (i : Fin r) (hi : i ∈ B) :
   Function.Bijective (fun j : ZMod ℓ => qax B y j i) := by
 constructor
 · intro a b hab
   simpa [qax, hi] using hab
 · intro a
   refine ⟨a - y i, ?_⟩
   simp only [qax, hi, ite_true]
   abel

theorem qhb {r ℓ : ℕ} [NeZero ℓ] (B : Finset (Fin r))
   (j : ZMod ℓ) :
   Function.Bijective (fun y : Fin r -> ZMod ℓ => qax B y j) := by
 constructor
 · intro a b hab
   funext i
   have h := congrFun hab i
   by_cases hi : i ∈ B
   · simpa [qax, hi] using h
   · simpa [qax, hi] using h
 · intro y
   refine ⟨fun i => if i ∈ B then y i - j else y i, ?_⟩
   funext i
   by_cases hi : i ∈ B <;> simp [qax, hi]

end JSP496

end

section

open Filter
open scoped Asymptotics

namespace JSP496

def AllMaximalCliquesAtLeast {V : Type} (G : SimpleGraph V) (k : ℝ) : Prop :=
 ∀ s ∈ G.cliqueSizes, k <= (s : ℝ)

def qjl : Prop :=
 ∀ c > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
   AllMaximalCliquesAtLeast G (c * (n : ℝ)) ->
     (G.cliqueTransversalNumber : ℝ) <= ε * (n : ℝ)

def qjy : Prop := ¬ qjl

def qe5 : Prop :=
 ∀ c : ℝ, 0 < c -> c < 1 -> ∃ δ : ℝ, 0 < δ ∧
   ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
     AllMaximalCliquesAtLeast G (c * (n : ℝ)) ∧
     δ * (n : ℝ) <= (G.cliqueTransversalNumber : ℝ)

end JSP496

end

section

namespace JSP496

open Filter
open scoped Asymptotics

theorem qbv {V : Type*} (G : SimpleGraph V) (S : Finset V) :
   Indep G S ↔ Gᶜ.IsClique (S : Set V) := by
 rw [SimpleGraph.isClique_compl, SimpleGraph.isIndepSet_iff]
 constructor
 · intro h a ha b hb _
   exact h a ha b hb
 · intro h a ha b hb
   by_cases hab : a = b
   · subst hab
     exact G.loopless.irrefl a
   · exact h ha hb hab

theorem qa8 {V : Type*} (G : SimpleGraph V) (S : Finset V) :
   MIS G S ↔ Maximal (fun T : Finset V => Gᶜ.IsClique (T : Set V)) S := by
 rw [qhf]
 constructor
 · rintro ⟨hI, hM⟩
   refine ⟨(qbv G S).mp hI, ?_⟩
   intro T hT hST
   exact (hM T ((qbv G T).mpr hT) hST).le
 · intro h
   refine ⟨(qbv G S).mpr h.1, ?_⟩
   intro T hT hST
   exact le_antisymm (h.2 ((qbv G T).mp hT) hST) hST

theorem qd6 {n : ℕ} (G : SimpleGraph (Fin n)) (r : ℝ) :
   qbk G r ↔ AllMaximalCliquesAtLeast Gᶜ r := by
 constructor
 · intro h k hk
   obtain ⟨S, hS, rfl⟩ := hk
   exact h S ((qa8 G S).mpr hS)
 · intro h S hS
   exact h S.card ⟨S, (qa8 G S).mp hS, rfl⟩

theorem qcy {n : ℕ} (G : SimpleGraph (Fin n)) (h2 : qbk G 2)
   (T : Finset (Fin n)) :
   Hits G T ↔ Gᶜ.IsCliqueTransversal T := by
 constructor
 · intro h S hS
   exact h S ((qa8 G S).mpr hS.1)
 · intro h S hS
   have hcard : 2 <= S.card := by exact_mod_cast h2 S hS
   exact h S ⟨(qa8 G S).mp hS, hcard⟩

theorem qfy {n : ℕ} (G : SimpleGraph (Fin n)) :
   (∃ T : Finset (Fin n), G.IsCliqueTransversal T ∧ T.card = G.cliqueTransversalNumber) ∧
   ∀ T : Finset (Fin n), G.IsCliqueTransversal T -> G.cliqueTransversalNumber <= T.card := by
 classical
 let K : Set ℕ := {k | ∃ T : Finset (Fin n), G.IsCliqueTransversal T ∧ T.card = k}
 have hAll : G.IsCliqueTransversal Finset.univ := by
   intro S hS
   have hh := hS.2
   obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
   exact ⟨v, hv, Finset.mem_univ v⟩
 have hn : K.Nonempty := ⟨n, Finset.univ, hAll, by simp⟩
 change (∃ T : Finset (Fin n), G.IsCliqueTransversal T ∧ T.card = sInf K) ∧
   ∀ T : Finset (Fin n), G.IsCliqueTransversal T -> sInf K <= T.card
 exact ⟨Nat.sInf_mem hn, fun T hT => Nat.sInf_le ⟨T, hT, rfl⟩⟩

theorem qgh {n : ℕ} (G : SimpleGraph (Fin n))
   (h2 : qbk G 2) :
   (∀ r, qbk G r ↔ AllMaximalCliquesAtLeast Gᶜ r) ∧
   (∀ r, qcn G r ↔ r <= ((Gᶜ).cliqueTransversalNumber : ℝ)) ∧
   (∀ r, qcl G r ↔ r < ((Gᶜ).cliqueTransversalNumber : ℝ)) := by
 obtain ⟨⟨T, hT, hcard⟩, hMin⟩ := qfy Gᶜ
 have hHit := (qcy G h2 T).mpr hT
 refine ⟨qd6 G, ?_, ?_⟩
 · intro r
   constructor
   · intro h
     simpa [hcard] using h T hHit
   · intro h U hU
     have hc := hMin U ((qcy G h2 U).mp hU)
     exact h.trans (by exact_mod_cast hc)
 · intro r
   constructor
   · intro h
     simpa [hcard] using h T hHit
   · intro h U hU
     have hc := hMin U ((qcy G h2 U).mp hU)
     exact h.trans_le (by exact_mod_cast hc)

theorem qh0
   (hO04 : ∀ c : ℝ, 0 < c -> c < 1 ->
     ∃ (δ : ℝ) (s : ℕ), 0 < δ ∧ 0 < s ∧
       ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
         qbe G s ∧ qbk G (c * (n : ℝ)) ∧ qcn G (δ * (n : ℝ))) :
   qe5 := by
 intro c hc hc1
 obtain ⟨δ, s, hδ, _, hEv⟩ := hO04 c hc hc1
 refine ⟨δ, hδ, ?_⟩
 have hN : ∀ᶠ n : ℕ in atTop, 2 <= c * (n : ℝ) := by
   filter_upwards [eventually_ge_atTop (Nat.ceil (2 / c))] with n hn
   have h1 : 2 / c <= (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
   exact (div_le_iff₀ hc).mp h1 |>.trans_eq (mul_comm _ _)
 filter_upwards [hEv, hN] with n hn h2n
 obtain ⟨G, _, hMIS, hTau⟩ := hn
 have h2 : qbk G 2 := fun S hS => h2n.trans (hMIS S hS)
 obtain ⟨hB1, hB2, _⟩ := qgh G h2
 exact ⟨Gᶜ, (hB1 _).mp hMIS, (hB2 _).mp hTau⟩

theorem qh1 (h : qe5) : qjy := by
 intro hi
 obtain ⟨δ, hδ, hEv⟩ := h (1 / 2) (by norm_num) (by norm_num)
 have hBound := hi (1 / 2) (by norm_num) (δ / 2) (by positivity)
 have hFalse : ∀ᶠ n : ℕ in atTop, False := by
   filter_upwards [hEv, hBound, eventually_ge_atTop (1 : ℕ)] with n hn hb hn1
   obtain ⟨G, hG, hτ⟩ := hn
   have hu := hb G hG
   have hnpos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
   nlinarith
 exact (Filter.Eventually.exists hFalse).elim fun _ hn => hn

end JSP496

end

section

namespace OAI

noncomputable section

universe u

namespace LeanBlast.SecondKahnKalai

def qc {X : Type u} [Fintype X] [DecidableEq X]
   (p : ℝ) (W : Finset X) : ℝ :=
 ∏ x, if x ∈ W then p else 1 - p

def qk {X : Type u} [Fintype X] [DecidableEq X]
   (p : ℝ) (f : Finset X -> ℝ) : ℝ :=
 ∑ W, qc p W * f W

def qb {X : Type u} [Fintype X] [DecidableEq X]
   (p : ℝ) (P : Finset X -> Prop) : ℝ := by
 classical
 exact ∑ W, if P W then qc p W else 0

end LeanBlast.SecondKahnKalai

end

end OAI

end

section

namespace OAI

noncomputable section

namespace LeanBlast.SecondKahnKalai

structure qd (Ω : Type*) [Fintype Ω] where
 weight : Ω -> ℝ
 nonneg : ∀ ω, 0 <= weight ω
 total : ∑ ω, weight ω = 1

namespace qd

def qj {Ω : Type*} [Fintype Ω] (μ : qd Ω) (f : Ω -> ℝ) : ℝ :=
 ∑ ω, μ.weight ω * f ω

def prob {Ω : Type*} [Fintype Ω] (μ : qd Ω) (P : Ω -> Prop) : ℝ := by
 classical
 exact ∑ ω, if P ω then μ.weight ω else 0

end qd

end LeanBlast.SecondKahnKalai

end

end OAI

end

section

namespace OAI

open scoped BigOperators
noncomputable section
open scoped Classical

namespace LeanBlast.SecondKahnKalai

namespace qd

variable {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]

@[simp] theorem qb5 (μ : qd Ω) (c : ℝ) :
   μ.qj (fun _ => c) = c := by
 rw [qj, <- Finset.sum_mul, μ.total, one_mul]

theorem qiv (μ : qd Ω) (f g : Ω -> ℝ) :
   μ.qj (fun ω => f ω + g ω) = μ.qj f + μ.qj g := by
 simp [qj, mul_add, Finset.sum_add_distrib]

theorem qix (μ : qd Ω) (f g : Ω -> ℝ) :
   μ.qj (fun ω => f ω - g ω) = μ.qj f - μ.qj g := by
 simp [qj, mul_sub, Finset.sum_sub_distrib]

theorem qfl (μ : qd Ω) (c : ℝ) (f : Ω -> ℝ) :
   μ.qj (fun ω => c * f ω) = c * μ.qj f := by
 simp [qj, Finset.mul_sum, mul_left_comm]

theorem qcx (μ : qd Ω) {f g : Ω -> ℝ} (hfg : ∀ ω, f ω <= g ω) :
   μ.qj f <= μ.qj g :=
 Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hfg ω) (μ.nonneg ω)

theorem qbt (μ : qd Ω) (P : Ω -> Prop) :
   μ.prob P = μ.qj (fun ω => if P ω then 1 else 0) := by
 classical
 simp [prob, qj, mul_ite]

@[simp] theorem qjg (μ : qd Ω) : μ.prob (fun _ => True) = 1 := by
 simp [prob, μ.total]

@[simp] theorem qkf (μ : qd Ω) : μ.prob (fun _ => False) = 0 := by
 simp [prob]

theorem qbf (μ : qd Ω) (P : Ω -> Prop) : 0 <= μ.prob P := by
 classical
 exact Finset.sum_nonneg fun ω _ => by split_ifs <;> simp [μ.nonneg]

theorem q4 (μ : qd Ω) {P Q : Ω -> Prop} (hPQ : ∀ ω, P ω -> Q ω) :
   μ.prob P <= μ.prob Q := by
 classical
 apply Finset.sum_le_sum
 intro ω _
 by_cases hp : P ω
 · simp [hp, hPQ ω hp]
 · by_cases hq : Q ω <;> simp [hp, hq, μ.nonneg ω]

theorem prob_le_one (μ : qd Ω) (P : Ω -> Prop) : μ.prob P <= 1 := by
 simpa using μ.q4 (Q := fun _ => True) (fun _ _ => trivial)

theorem qj0 (μ : qd Ω) (P : Ω -> Prop) :
   μ.prob (fun ω => ¬ P ω) = 1 - μ.prob P := by
 classical
 have h : μ.prob P + μ.prob (fun ω => ¬ P ω) = 1 := by
   rw [prob, prob, <- Finset.sum_add_distrib, <- μ.total]
   apply Finset.sum_congr rfl
   intro ω _
   by_cases hp : P ω <;> simp [hp]
 linarith

theorem qg3 (μ : qd Ω) (P Q : Ω -> Prop) :
   μ.prob (fun ω => P ω ∨ Q ω) <= μ.prob P + μ.prob Q := by
 classical
 rw [prob, prob, prob, <- Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro ω _
 by_cases hp : P ω <;> by_cases hq : Q ω <;> simp [hp, hq, μ.nonneg]

theorem qhg (μ : qd Ω) (P : Ω -> Prop) (f : Ω -> ℝ)
   (hf : ∀ ω, 0 <= f ω) (hP : ∀ ω, P ω -> 1 <= f ω) : μ.prob P <= μ.qj f := by
 classical
 rw [qbt]
 apply μ.qcx
 intro ω
 by_cases hp : P ω
 · simpa [hp] using hP ω hp
 · simpa [hp] using hf ω

theorem qc1 (μ : qd Ω) (f : Ω -> ℝ)
   (hf : ∀ ω, 0 <= f ω) {t : ℝ} (ht : 0 < t) :
   μ.prob (fun ω => t <= f ω) <= μ.qj f / t := by
 have h := μ.qhg (fun ω => t <= f ω) (fun ω => t⁻¹ * f ω)
   (fun ω => mul_nonneg (inv_nonneg.mpr ht.le) (hf ω))
   (fun ω hω => by simpa [ht.ne'] using mul_le_mul_of_nonneg_left hω (inv_nonneg.mpr ht.le))
 rw [qfl] at h
 simpa [div_eq_mul_inv, mul_comm] using h

def prod (μ : qd Ω) (ν : qd Γ) : qd (Ω × Γ) where
 weight ω := μ.weight ω.1 * ν.weight ω.2
 nonneg ω := mul_nonneg (μ.nonneg _) (ν.nonneg _)
 total := by
   simp only [Fintype.sum_prod_type, <- Finset.mul_sum, ν.total, mul_one, μ.total]

@[simp] theorem qkb (μ : qd Ω) (ν : qd Γ) (ω : Ω) (γ : Γ) :
   (μ.prod ν).weight (ω, γ) = μ.weight ω * ν.weight γ := rfl

def pi {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι -> Type*} [∀ i, Fintype (A i)]
   (μ : ∀ i, qd (A i)) : qd (∀ i, A i) := by
 classical
 exact {
   weight := fun ω => ∏ i, (μ i).weight (ω i)
   nonneg := fun ω => Finset.prod_nonneg fun i _ => (μ i).nonneg (ω i)
   total := by
     rw [<- Fintype.prod_sum (fun i a => (μ i).weight a)]
     simp_rw [(μ _).total]
     simp }

@[simp] theorem qj4 {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι -> Type*} [∀ i, Fintype (A i)]
   (μ : ∀ i, qd (A i)) (ω : ∀ i, A i) :
   (pi μ).weight ω = ∏ i, (μ i).weight (ω i) := rfl

def iid (μ : qd Ω) (n : ℕ) : qd (Fin n -> Ω) := pi (fun _ : Fin n => μ)

@[simp] theorem qkj (μ : qd Ω) (n : ℕ) (ω : Fin n -> Ω) :
   (iid μ n).weight ω = ∏ i, μ.weight (ω i) := rfl

def uniform (Ω : Type*) [Fintype Ω] [Nonempty Ω] : qd Ω where
 weight _ := (Fintype.card Ω : ℝ)⁻¹
 nonneg _ := inv_nonneg.mpr (Nat.cast_nonneg _)
 total := by
   have hN : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
   simp [hN]

theorem qhl (Ω : Type*) [Fintype Ω] [Nonempty Ω] (P : Ω -> Prop) :
   (uniform Ω).prob P = ((Finset.univ.filter P).card : ℝ) / Fintype.card Ω := by
 simp [prob, uniform, <- Finset.sum_filter, div_eq_mul_inv]

end qd

variable {X : Type*} [Fintype X] [DecidableEq X]

def qi0 : Finset X ≃ (X -> Bool) where
 toFun W x := decide (x ∈ W)
 invFun b := Finset.univ.filter fun x => b x = true
 left_inv W := by ext x; simp
 right_inv b := by
   funext x
   cases hb : b x <;> simp [hb]

theorem sum_finset_product (f : X -> Bool -> ℝ) :
   (∑ W : Finset X, ∏ x, f x (decide (x ∈ W))) =
     ∏ x, (f x true + f x false) := by
 calc
   (∑ W : Finset X, ∏ x, f x (decide (x ∈ W))) =
       ∑ b : X -> Bool, ∏ x, f x (b x) :=
     (qi0 (X := X)).sum_comp (fun b => ∏ x, f x (b x))
   _ = _ := by rw [<- Fintype.prod_sum f]; simp only [Fintype.sum_bool]

theorem qa6 (p : ℝ) (f : X -> Bool -> ℝ) :
   qk p (fun W => ∏ x, f x (decide (x ∈ W))) =
     ∏ x, (p * f x true + (1 - p) * f x false) := by
 unfold qk qc
 simp_rw [<- Finset.prod_mul_distrib]
 simpa using sum_finset_product (fun x b => (if b then p else 1 - p) * f x b)

theorem qf9 {p : ℝ} (hp0 : 0 <= p) (hp1 : p <= 1) (W : Finset X) :
   0 <= qc p W := by
 apply Finset.prod_nonneg
 intro x _
 split_ifs <;> linarith

theorem qc4 (p : ℝ) : ∑ W : Finset X, qc p W = 1 := by
 have hp : p + (1 - p) = 1 := by ring
 simpa [qk, hp] using
   qa6 p (fun (_ : X) (_ : Bool) => 1)

def qx (p : ℝ) (hp0 : 0 <= p) (hp1 : p <= 1) : qd (Finset X) where
 weight := qc p
 nonneg := qf9 hp0 hp1
 total := qc4 p

@[simp] theorem qj2 (p : ℝ) (hp0 : 0 <= p) (hp1 : p <= 1) (W : Finset X) :
   (qx p hp0 hp1).weight W = qc p W := rfl

@[simp] theorem qjv (p : ℝ) (hp0 : 0 <= p) (hp1 : p <= 1)
   (f : Finset X -> ℝ) :
   (qx p hp0 hp1).qj f = qk p f := rfl

@[simp] theorem qj5 (p : ℝ) (hp0 : 0 <= p) (hp1 : p <= 1)
   (P : Finset X -> Prop) : (qx p hp0 hp1).prob P = qb p P := rfl

theorem q6 (p : ℝ) (P : Finset X -> Prop) :
   qb p P = qk p (fun W => if P W then 1 else 0) := by
 classical
 simp [qb, qk, mul_ite]

theorem qdc (A W : Finset X) :
   (if A ⊆ W then (1 : ℝ) else 0) =
     ∏ x, (if x ∈ A then (if x ∈ W then (1 : ℝ) else 0) else 1) := by
 rw [Fintype.prod_ite_mem, Finset.prod_boole]
 rfl

theorem qbc (p : ℝ) (A : Finset X) :
   qb p (fun W => A ⊆ W) = p ^ A.card := by
 trans qk p (fun W =>
   ∏ x, (if x ∈ A then (if x ∈ W then (1 : ℝ) else 0) else 1))
 · unfold qb qk
   apply Finset.sum_congr rfl
   intro W _
   dsimp only
   by_cases hs : A ⊆ W
   · have hh := (qdc A W).symm
     simp only [qad hs] at hh
     rw [hh]
     simp [hs]
   · have hh := (qdc A W).symm
     simp only [q8 hs] at hh
     rw [hh]
     simp [hs]
 calc
   qk p (fun W =>
       ∏ x, (if x ∈ A then (if x ∈ W then (1 : ℝ) else 0) else 1)) =
       ∏ x, (p * (if x ∈ A then (1 : ℝ) else 1) +
         (1 - p) * (if x ∈ A then (0 : ℝ) else 1)) := by
     simpa only [decide_eq_true_eq, Bool.true_eq, ite_true, Bool.false_eq_true, ite_false] using
       qa6 p
         (fun x b => if x ∈ A then (if b then (1 : ℝ) else 0) else 1)
   _ = ∏ x, (if x ∈ A then p else 1) := by
     apply Finset.prod_congr rfl
     intro x _
     by_cases hx : x ∈ A <;> simp [hx]
   _ = p ^ A.card := by rw [Fintype.prod_ite_mem]; simp

end LeanBlast.SecondKahnKalai

end

end OAI

end

section

namespace JSP496

open scoped BigOperators
open OAI.LeanBlast.SecondKahnKalai

open scoped Classical

noncomputable section

theorem qz {Ω ι : Type*} [Fintype Ω]
   (μ : qd Ω) (S : Finset ι) (P : ι -> Ω -> Prop) :
   μ.prob (fun ω => ∃ i ∈ S, P i ω) <= ∑ i ∈ S, μ.prob (P i) := by
 induction S using Finset.induction_on with
 | empty => simp
 | @insert a s ha ih =>
   rw [Finset.sum_insert ha]
   have h1 : μ.prob (fun ω => ∃ i ∈ insert a s, P i ω) <=
       μ.prob (fun ω => P a ω ∨ ∃ i ∈ s, P i ω) :=
     μ.q4 fun ω ⟨i, hi, hPi⟩ => by
       rcases Finset.mem_insert.mp hi with rfl | his
       · exact Or.inl hPi
       · exact Or.inr ⟨i, his, hPi⟩
   exact (h1.trans (μ.qg3 _ _)).trans (add_le_add le_rfl ih)

theorem qaf {Ω ι : Type*} [Fintype Ω] [Fintype ι]
   (μ : qd Ω) (P : ι -> Ω -> Prop) :
   μ.prob (fun ω => ∃ i, P i ω) <= ∑ i, μ.prob (P i) := by
 simpa using qz μ Finset.univ P

theorem qa9 {Ω : Type*} [Fintype Ω]
   (μ : qd Ω) {P : Ω -> Prop} (h : μ.prob P < 1) :
   ∃ ω : Ω, ¬ P ω := by
 by_contra hall
 push Not at hall
 have h1 : μ.prob P = 1 := by
   rw [<- μ.qjg]
   exact le_antisymm (μ.q4 fun _ _ => trivial) (μ.q4 fun ω _ => hall ω)
 linarith

theorem qdp {Ω : Type*} [Fintype Ω]
   (μ : qd Ω) {f : Ω -> ℝ} {c : ℝ} (h : μ.qj f <= c) :
   ∃ ω : Ω, f ω <= c := by
 by_contra hall
 push Not at hall
 have hlt : μ.prob (fun ω => c < f ω) = 1 := by
   have h1 := μ.q4 (P := fun _ => True) (Q := fun ω => c < f ω) (fun ω _ => hall ω)
   exact le_antisymm (μ.prob_le_one _) (by simpa using h1)
 have hstrict : c < μ.qj f := by
   have hpos : 0 < μ.qj (fun ω => f ω - c) := by
     have hne : ∃ ω, 0 < μ.weight ω := by
       by_contra h0
       push Not at h0
       have : ∑ ω : Ω, μ.weight ω = 0 :=
         Finset.sum_eq_zero fun ω _ => le_antisymm (h0 ω) (μ.nonneg ω)
       linarith [μ.total]
     obtain ⟨ω₀, hω₀⟩ := hne
     unfold qd.qj
     exact Finset.sum_pos' (fun ω _ => mul_nonneg (μ.nonneg ω) (sub_nonneg.mpr (hall ω).le))
       ⟨ω₀, Finset.mem_univ _, mul_pos hω₀ (sub_pos.mpr (hall ω₀))⟩
   rw [μ.qix, μ.qb5] at hpos
   linarith
 linarith

theorem qd7 {ι : Type*} [Fintype ι] [DecidableEq ι]
   {A : ι -> Type*} [∀ i, Fintype (A i)]
   (μ : ∀ i, qd (A i)) (f : ∀ i, A i -> ℝ) :
   (qd.pi μ).qj (fun ω => ∏ i, f i (ω i)) =
     ∏ i, (μ i).qj (f i) := by
 simp only [qd.qj, qd.qj4, <- Finset.prod_mul_distrib]
 exact (Fintype.prod_sum (fun i a => (μ i).weight a * f i a)).symm

theorem qbu {ι : Type*} [Fintype ι] [DecidableEq ι]
   {A : ι -> Type*} [∀ i, Fintype (A i)]
   (μ : ∀ i, qd (A i)) (S : Finset ι) (P : ∀ i, A i -> Prop) :
   (qd.pi μ).prob (fun ω => ∀ i ∈ S, P i (ω i)) =
     ∏ i ∈ S, (μ i).prob (P i) := by
 rw [(qd.pi μ).qbt]
 have hind : ∀ ω : ∀ i, A i,
     (if ∀ i ∈ S, P i (ω i) then (1 : ℝ) else 0) =
       ∏ i : ι, if i ∈ S then (if P i (ω i) then (1 : ℝ) else 0) else 1 := by
   intro ω
   rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_boole]
   by_cases h : ∀ i ∈ S, P i (ω i)
   · rw [qad h, qad]
     intro i hi
     exact h i (Finset.mem_filter.mp hi).2
   · rw [q8 h, q8]
     intro hall
     exact h fun i hi => hall i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
 trans (qd.pi μ).qj
     (fun ω => ∏ i : ι, if i ∈ S then (if P i (ω i) then (1 : ℝ) else 0) else 1)
 · unfold qd.qj
   apply Finset.sum_congr rfl
   intro ω _; congr 1; dsimp only
   rw [<- hind ω]; congr 1
 rw [qd7 μ (fun i a => if i ∈ S then (if P i a then (1 : ℝ) else 0) else 1)]
 rw [<- Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S)]
 have h1 : ∏ i ∈ Finset.univ.filter (· ∈ S),
     (μ i).qj (fun a => if i ∈ S then (if P i a then (1 : ℝ) else 0) else 1) =
     ∏ i ∈ S, (μ i).prob (P i) := by
   have hfs : Finset.univ.filter (· ∈ S) = S := by ext i; simp
   rw [hfs]
   apply Finset.prod_congr rfl
   intro i hi
   simp only [hi, ite_true, <- qd.qbt]
 have h2 : ∏ i ∈ Finset.univ.filter (fun x => x ∉ S),
     (μ i).qj (fun a => if i ∈ S then (if P i a then (1 : ℝ) else 0) else 1) = 1 := by
   apply Finset.prod_eq_one
   intro i hi
   have hni : i ∉ S := (Finset.mem_filter.mp hi).2
   simp only [hni, ite_false]
   exact (μ i).qb5 1
 rw [h1, h2, mul_one]

theorem qbd {Ω ι : Type*} [Fintype Ω] [DecidableEq ι]
   (μ : qd Ω) (S : Finset ι) (P : ι -> Ω -> Prop) (r : ℕ) (q : ℝ)
   (hcorr : ∀ T ∈ S.powersetCard r, μ.prob (fun ω => ∀ i ∈ T, P i ω) <= q) :
   μ.prob (fun ω => r <= (S.filter fun i => P i ω).card) <= (Nat.choose S.card r : ℝ) * q := by
 have himp : ∀ ω, r <= (S.filter fun i => P i ω).card ->
     ∃ T ∈ S.powersetCard r, ∀ i ∈ T, P i ω := by
   intro ω hω
   obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hω
   refine ⟨T, Finset.mem_powersetCard.mpr ⟨fun x hx => (Finset.mem_filter.mp (hTsub hx)).1, hTcard⟩,
     fun i hi => (Finset.mem_filter.mp (hTsub hi)).2⟩
 calc μ.prob (fun ω => r <= (S.filter fun i => P i ω).card)
     <= μ.prob (fun ω => ∃ T ∈ S.powersetCard r, ∀ i ∈ T, P i ω) := μ.q4 himp
   _ <= ∑ T ∈ S.powersetCard r, μ.prob (fun ω => ∀ i ∈ T, P i ω) :=
       qz μ _ _
   _ <= ∑ _T ∈ S.powersetCard r, q := Finset.sum_le_sum hcorr
   _ = (Nat.choose S.card r : ℝ) * q := by
       rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]

theorem qy {X : Type*} [Fintype X] [DecidableEq X]
   (p : ℝ) (W : Finset X) :
   qc p W = p ^ W.card * (1 - p) ^ (Fintype.card X - W.card) := by
 unfold qc
 rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
 have h1 : (Finset.univ.filter (· ∈ W)).card = W.card := by
   congr 1; ext x; simp
 have h2 : (Finset.univ.filter (· ∉ W)).card = Fintype.card X - W.card := by
   have : Finset.univ.filter (· ∉ W) = Finset.univ \ W := by ext x; simp
   rw [this, Finset.card_sdiff_of_subset (Finset.subset_univ W), Finset.card_univ]
 rw [h1, h2]

theorem qbh {n : ℕ} (G : SimpleGraph (Fin n)) (p : ℝ) :
   qbr G p = qb p (Hits G) := by
 unfold qbr qb
 apply Finset.sum_congr rfl
 intro T _
 rw [qy, Fintype.card_fin]

theorem qb6 {X : Type*} [Fintype X] [DecidableEq X]
   {p : ℝ} (hp0 : 0 <= p) (hp1 : p <= 1) (A : Finset X) :
   qb p (fun W => ∃ x ∈ A, x ∈ W) <= (A.card : ℝ) * p := by
 let μ := qx (X := X) p hp0 hp1
 calc qb p (fun W => ∃ x ∈ A, x ∈ W)
     = μ.prob (fun W => ∃ x ∈ A, x ∈ W) := rfl
   _ <= ∑ x ∈ A, μ.prob (fun W => x ∈ W) := qz μ A _
   _ = ∑ _x ∈ A, p := by
       apply Finset.sum_congr rfl
       intro x _
       simpa [μ] using qbc (X := X) p {x}
   _ = (A.card : ℝ) * p := by simp

theorem one_sub_le_exp_neg (x : ℝ) : 1 - x <= Real.exp (-x) := by
 linarith [Real.add_one_le_exp (-x)]

theorem qcq (n k : ℕ) (hk : 1 <= k) :
   (Nat.choose n k : ℝ) <= (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
 have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
 have hfac : (Nat.choose n k : ℝ) * (Nat.factorial k : ℝ) <= (n : ℝ) ^ k := by
   exact_mod_cast (by
     rw [mul_comm, <- Nat.descFactorial_eq_factorial_mul_choose]
     exact Nat.descFactorial_le_pow n k)
 have hfacpos : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
 have hexp : (k : ℝ) ^ k / (Nat.factorial k : ℝ) <= Real.exp (k : ℝ) :=
   Real.pow_div_factorial_le_exp (k : ℝ) hkpos.le k
 have hexpk : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
   rw [<- Real.exp_nat_mul, mul_one]
 rw [hexpk] at hexp
 have h1 : (Nat.choose n k : ℝ) <= (n : ℝ) ^ k / (Nat.factorial k : ℝ) :=
   (le_div_iff₀ hfacpos).mpr hfac
 have h2 : (n : ℝ) ^ k / (Nat.factorial k : ℝ) =
     ((k : ℝ) ^ k / (Nat.factorial k : ℝ)) * ((n : ℝ) / (k : ℝ)) ^ k := by
   rw [div_pow]; field_simp
 calc (Nat.choose n k : ℝ)
     <= ((k : ℝ) ^ k / (Nat.factorial k : ℝ)) * ((n : ℝ) / (k : ℝ)) ^ k := h2 ▸ h1
   _ <= (Real.exp 1) ^ k * ((n : ℝ) / (k : ℝ)) ^ k :=
       mul_le_mul_of_nonneg_right hexp (by positivity)
   _ = (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
       rw [<- mul_pow, mul_div_assoc']

theorem choose_le_two_pow (n k : ℕ) : (Nat.choose n k : ℝ) <= (2 : ℝ) ^ n := by
 exact_mod_cast (by
   calc Nat.choose n k <= ∑ i ∈ Finset.range (n + 1), Nat.choose n i := by
         by_cases h : k <= n
         · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
         · simp [Nat.choose_eq_zero_of_lt (by omega : n < k)]
     _ = 2 ^ n := Nat.sum_range_choose n)

theorem qce {α : Type*} [Fintype α] [DecidableEq α]
   (k : ℕ) (S : Finset α) :
   ((Finset.univ.powersetCard k).filter fun T => S ⊆ T).card =
     if S.card <= k then Nat.choose (Fintype.card α - S.card) (k - S.card) else 0 := by
 by_cases hsk : S.card <= k
 · rw [qad hsk]
   have hcard : (Finset.univ \ S).card = Fintype.card α - S.card := by
     rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
   rw [<- hcard, <- Finset.card_powersetCard]
   apply Finset.card_bij (fun T _ => T \ S)
   · intro T hT
     simp only [Finset.mem_filter, Finset.mem_powersetCard] at hT ⊢
     refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ T) subset_rfl, ?_⟩
     rw [Finset.card_sdiff_of_subset hT.2, hT.1.2]
   · intro T₁ hT₁ T₂ hT₂ heq
     have h1 : S ⊆ T₁ := (Finset.mem_filter.mp hT₁).2
     have h2 : S ⊆ T₂ := (Finset.mem_filter.mp hT₂).2
     rw [<- Finset.sdiff_union_of_subset h1, <- Finset.sdiff_union_of_subset h2, heq]
   · intro U hU
     simp only [Finset.mem_powersetCard] at hU
     refine ⟨U ∪ S, ?_, ?_⟩
     · simp only [Finset.mem_filter, Finset.mem_powersetCard]
       have hdisj : Disjoint U S := Finset.disjoint_left.mpr fun x hx =>
         (Finset.mem_sdiff.mp (hU.1 hx)).2
       refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_right⟩
       rw [Finset.card_union_of_disjoint hdisj, hU.2]; omega
     · ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
       constructor
       · rintro ⟨hx | hx, hnx⟩
         · exact hx
         · exact absurd hx hnx
       · intro hx
         exact ⟨Or.inl hx, (Finset.mem_sdiff.mp (hU.1 hx)).2⟩
 · rw [q8 hsk, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
   intro T hT hST
   have hc := Finset.card_le_card hST
   rw [(Finset.mem_powersetCard.mp hT).2] at hc
   omega

theorem qdd (a N s : ℕ) (haN : a <= N) (hN : 0 < N) :
   (a.descFactorial s : ℝ) / (N.descFactorial s : ℝ) <= ((a : ℝ) / (N : ℝ)) ^ s := by
 induction s generalizing a N with
 | zero => simp
 | succ s ih =>
   by_cases h1 : N = 1
   · subst h1
     have h0 : a = 0 ∨ a = 1 := by omega
     rcases h0 with rfl | rfl
     · simp [Nat.descFactorial_succ]
     · cases s with
       | zero => simp
       | succ s => simp
   · obtain ⟨N', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
     have hN1 : 0 < N' := by omega
     cases a with
     | zero => simp [Nat.descFactorial_succ]
     | succ a' =>
       have haN' : a' <= N' := by omega
       have hstep := ih a' N' haN' hN1
       rw [Nat.succ_descFactorial_succ, Nat.succ_descFactorial_succ]
       have hfrac : ((a' : ℝ) / (N' : ℝ)) <= (((a' + 1 : ℕ) : ℝ) / ((N' + 1 : ℕ) : ℝ)) := by
         rw [div_le_div_iff₀ (by exact_mod_cast hN1) (by positivity)]
         have hle : (a' : ℝ) <= (N' : ℝ) := by exact_mod_cast haN'
         push_cast; nlinarith
       have hstep2 : (a'.descFactorial s : ℝ) / (N'.descFactorial s : ℝ) <=
           (((a' + 1 : ℕ) : ℝ) / ((N' + 1 : ℕ) : ℝ)) ^ s :=
         hstep.trans (pow_le_pow_left₀ (by positivity) hfrac s)
       push_cast
       calc ((a' + 1 : ℝ) * (a'.descFactorial s : ℝ)) /
             ((N' + 1 : ℝ) * (N'.descFactorial s : ℝ))
           = ((a' + 1 : ℝ) / (N' + 1 : ℝ)) *
             ((a'.descFactorial s : ℝ) / (N'.descFactorial s : ℝ)) := by
             rw [mul_div_mul_comm]
         _ <= ((a' + 1 : ℝ) / (N' + 1 : ℝ)) * (((a' + 1 : ℝ) / (N' + 1 : ℝ)) ^ s) := by
             apply mul_le_mul_of_nonneg_left _ (by positivity)
             simpa using hstep2
         _ = ((a' + 1 : ℝ) / (N' + 1 : ℝ)) ^ (s + 1) := by ring

theorem qfw (N k : ℕ) (S : Finset (Fin N))
   (hN : 0 < N) (hk : k <= N) :
   (((Finset.univ.powersetCard k).filter fun T : Finset (Fin N) => S ⊆ T).card : ℝ) /
     (Nat.choose N k : ℝ) <= ((k : ℝ) / (N : ℝ)) ^ S.card := by
 rw [qce, Fintype.card_fin]
 split_ifs with hsk
 · have hpos : (0 : ℝ) < (Nat.choose N k : ℝ) := by
     exact_mod_cast Nat.choose_pos hk
   have hNfac : (Nat.choose N k : ℝ) * (Nat.factorial k : ℝ) = (N.descFactorial k : ℝ) := by
     exact_mod_cast (by rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose])
   have hid : Nat.choose (N - S.card) (k - S.card) * N.descFactorial S.card =
       Nat.choose N k * k.descFactorial S.card := by

     have h2 := Nat.choose_mul_factorial_mul_factorial hk
     have h3 := Nat.choose_mul_factorial_mul_factorial (show k - S.card <= N - S.card by omega)
     have h4 : k.descFactorial S.card * (k - S.card).factorial = k.factorial := by
       rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm S.card.factorial]
       exact Nat.choose_mul_factorial_mul_factorial hsk
     have h5 : N.descFactorial S.card * (N - S.card).factorial = N.factorial := by
       rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm S.card.factorial]
       exact Nat.choose_mul_factorial_mul_factorial (show S.card <= N by omega)
     have h6 : N - S.card - (k - S.card) = N - k := by omega
     rw [h6] at h3
     have hpos1 : 0 < (k - S.card).factorial * (N - k).factorial :=
       Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
     have hpos2 : 0 < k.factorial := Nat.factorial_pos k

     apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hpos1 hpos2)
     calc Nat.choose (N - S.card) (k - S.card) * N.descFactorial S.card *
             ((k - S.card).factorial * (N - k).factorial * k.factorial)
         = (Nat.choose (N - S.card) (k - S.card) * (k - S.card).factorial * (N - k).factorial) *
             N.descFactorial S.card * k.factorial := by ring
       _ = (N - S.card).factorial * N.descFactorial S.card * k.factorial := by rw [h3]
       _ = N.factorial * k.factorial := by rw [mul_comm (N - S.card).factorial, h5]
       _ = (Nat.choose N k * k.factorial * (N - k).factorial) * k.factorial := by rw [h2]
       _ = Nat.choose N k * k.factorial * (N - k).factorial *
             (k.descFactorial S.card * (k - S.card).factorial) := by rw [h4]
       _ = Nat.choose N k * k.descFactorial S.card *
             ((k - S.card).factorial * (N - k).factorial * k.factorial) := by ring
   have hNdpos : (0 : ℝ) < (N.descFactorial S.card : ℝ) := by
     exact_mod_cast Nat.descFactorial_pos.mpr (show S.card <= N by omega)
   have hreq : (Nat.choose (N - S.card) (k - S.card) : ℝ) / (Nat.choose N k : ℝ) =
       (k.descFactorial S.card : ℝ) / (N.descFactorial S.card : ℝ) := by
     rw [div_eq_div_iff hpos.ne' hNdpos.ne']
     exact_mod_cast (by linarith [hid, mul_comm (Nat.choose N k) (k.descFactorial S.card)])
   rw [hreq]
   exact qdd k N S.card hk hN
 · simp; positivity

theorem qdq {X : Type*} [Fintype X] [DecidableEq X]
   {p : ℝ} (hp0 : 0 <= p) (hp1 : p <= 1) (S : Finset X) :
   qb p (fun W => ((W ∩ S).card : ℝ) <= (S.card : ℝ) * p / 2) <=
     Real.exp (-((S.card : ℝ) * p) / 8) := by
 let μ := qx (X := X) p hp0 hp1
 let m : ℝ := (S.card : ℝ) * p
 let f : Finset X -> ℝ := fun W => Real.exp (-(Real.log 2) * ((W ∩ S).card : ℝ))
 have hf_nn : ∀ W, 0 <= f W := fun _ => (Real.exp_pos _).le
 have ht_pos : 0 < Real.exp (-(Real.log 2) * (m / 2)) := Real.exp_pos _
 have hmarkov : μ.prob (fun W => ((W ∩ S).card : ℝ) <= m / 2) <=
     μ.qj f / Real.exp (-(Real.log 2) * (m / 2)) := by
   calc μ.prob (fun W => ((W ∩ S).card : ℝ) <= m / 2)
       <= μ.prob (fun W => Real.exp (-(Real.log 2) * (m / 2)) <= f W) := by
         apply μ.q4
         intro W hW
         apply Real.exp_le_exp.mpr
         have hl2 : 0 <= Real.log 2 := Real.log_nonneg (by norm_num)
         nlinarith
     _ <= μ.qj f / Real.exp (-(Real.log 2) * (m / 2)) :=
         μ.qc1 f hf_nn ht_pos
 have hf_prod : ∀ W, f W = ∏ x : X,
     if x ∈ S then (if decide (x ∈ W) then (1 / 2 : ℝ) else 1) else 1 := by
   intro W
   have hc : ((W ∩ S).card : ℝ) = ∑ x : X, if x ∈ S ∧ x ∈ W then (1 : ℝ) else 0 := by
     simp [Finset.sum_boole, Finset.inter_comm]
     congr 1; ext x; simp
   simp only [f, hc, Finset.mul_sum, Real.exp_sum]
   apply Finset.prod_congr rfl
   intro x _
   by_cases hxS : x ∈ S <;> by_cases hxW : x ∈ W <;> simp [hxS, hxW]
   rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
 have hexp_f : μ.qj f <= Real.exp (-m / 2) := by
   change qk p f <= _
   rw [show f = (fun W => ∏ x : X,
       if x ∈ S then (if decide (x ∈ W) then (1 / 2 : ℝ) else 1) else 1) by funext W; exact hf_prod W]
   rw [qa6 p (fun x b => if x ∈ S then (if b then (1 / 2 : ℝ) else 1) else 1)]
   calc ∏ x : X, (p * (if x ∈ S then (1 / 2 : ℝ) else 1) +
           (1 - p) * (if x ∈ S then (1 : ℝ) else 1))
       = ∏ x : X, (if x ∈ S then 1 - p / 2 else 1) := by
         apply Finset.prod_congr rfl
         intro x _
         by_cases hx : x ∈ S <;> simp [hx]; ring
     _ = (1 - p / 2) ^ S.card := by
         rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
         congr 2; ext x; simp
     _ <= (Real.exp (-(p / 2))) ^ S.card :=
         pow_le_pow_left₀ (by linarith) (one_sub_le_exp_neg (p / 2)) _
     _ = Real.exp (-m / 2) := by
         rw [<- Real.exp_nat_mul]; congr 1; simp only [m]; ring
 have hlog2 : Real.log 2 <= 3 / 4 := by linarith [Real.log_two_lt_d9]
 have hm_nn : 0 <= m := mul_nonneg (Nat.cast_nonneg _) hp0
 calc qb p (fun W => ((W ∩ S).card : ℝ) <= m / 2)
     <= μ.qj f / Real.exp (-(Real.log 2) * (m / 2)) := hmarkov
   _ <= Real.exp (-m / 2) / Real.exp (-(Real.log 2) * (m / 2)) :=
       div_le_div_of_nonneg_right hexp_f ht_pos.le
   _ = Real.exp (-m / 2 - -(Real.log 2) * (m / 2)) := (Real.exp_sub _ _).symm
   _ <= Real.exp (-m / 8) := Real.exp_le_exp.mpr (by nlinarith)

end

end JSP496

end

section

namespace JSP496

open scoped BigOperators
open Filter OAI.LeanBlast.SecondKahnKalai

open scoped Classical

noncomputable section

theorem qft {Ω : Type*} [Fintype Ω]
   (μ : qd Ω) {t : ℕ} {i j : Fin t} (hij : i ≠ j) (P : Ω -> Ω -> Prop) :
   (qd.iid μ t).prob (fun ω => P (ω i) (ω j)) <=
     μ.qj (fun a => μ.prob (fun b => P a b)) := by
 let S : Finset Ω := Finset.univ
 calc (qd.iid μ t).prob (fun ω => P (ω i) (ω j))
     <= (qd.iid μ t).prob (fun ω => ∃ a ∈ S, ω i = a ∧ P a (ω j)) :=
       (qd.iid μ t).q4 fun ω hω => ⟨ω i, Finset.mem_univ _, rfl, hω⟩
   _ <= ∑ a ∈ S, (qd.iid μ t).prob (fun ω => ω i = a ∧ P a (ω j)) :=
       qz _ S _
   _ = ∑ a ∈ S, μ.weight a * μ.prob (fun b => P a b) := by
       apply Finset.sum_congr rfl
       intro a _
       let Q : Fin t -> Ω -> Prop := fun k x =>
         if k = i then x = a else if k = j then P a x else True
       have heq : (qd.iid μ t).prob (fun ω => ω i = a ∧ P a (ω j)) =
           (qd.pi (fun _ : Fin t => μ)).prob (fun ω => ∀ k ∈ ({i, j} : Finset (Fin t)), Q k (ω k)) := by
         unfold qd.iid qd.prob
         apply Finset.sum_congr rfl
         intro ω _
         have hiff : (ω i = a ∧ P a (ω j)) ↔ ∀ k ∈ ({i, j} : Finset (Fin t)), Q k (ω k) := by
           simp [Q, hij.symm]
         split_ifs with h1 h2 h2
         · rfl
         · exact absurd (hiff.mp h1) h2
         · exact absurd (hiff.mpr h2) h1
         · rfl
       rw [heq, qbu, Finset.prod_pair hij]
       have hQi : μ.prob (Q i) = μ.weight a := by
         unfold qd.prob
         simp [Q, Finset.sum_ite_eq']
       have hQj : μ.prob (Q j) = μ.prob (fun b => P a b) := by
         unfold qd.prob
         simp [Q, hij.symm]
       rw [hQi, hQj]

theorem qdv {d f r : ℕ} (hd : 0 < d) (hfd : f <= d)
   [hne : Nonempty {B : Finset (Fin d) // B.card = f}]
   (A : Finset (Fin d)) (hA : A.card = f) :
   (qd.uniform {B : Finset (Fin d) // B.card = f}).prob (fun B => r <= (A ∩ B.1).card) <=
     (Nat.choose f r : ℝ) * ((f : ℝ) / (d : ℝ)) ^ r := by
 let Ω := {B : Finset (Fin d) // B.card = f}
 have _ : Nonempty Ω := hne
 have hcardΩ : Fintype.card Ω = Nat.choose d f := by
   rw [show Fintype.card Ω = (Finset.univ.powersetCard f).card from
     Fintype.card_of_subtype (Finset.univ.powersetCard f)
       (fun B => by simp [Finset.mem_powersetCard])]
   simp [Finset.card_powersetCard]
 have himp : ∀ B : Ω, r <= (A ∩ B.1).card ->
     ∃ U ∈ A.powersetCard r, U ⊆ B.1 := by
   intro B hB
   obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hB
   exact ⟨U, Finset.mem_powersetCard.mpr ⟨hUsub.trans Finset.inter_subset_left, hUcard⟩,
     hUsub.trans Finset.inter_subset_right⟩
 change (qd.uniform Ω).prob (fun B => r <= (A ∩ B.1).card) <= _
 let μΩ := qd.uniform Ω
 have h1 : μΩ.prob (fun B => r <= (A ∩ B.1).card) <=
     μΩ.prob (fun B => ∃ U ∈ A.powersetCard r, U ⊆ B.1) := μΩ.q4 himp
 have h2 : μΩ.prob (fun B => ∃ U ∈ A.powersetCard r, U ⊆ B.1) <=
     ∑ U ∈ A.powersetCard r, μΩ.prob (fun B => U ⊆ B.1) :=
   qz μΩ (A.powersetCard r) (fun U B => U ⊆ B.1)
 have h3 : ∑ U ∈ A.powersetCard r, μΩ.prob (fun B => U ⊆ B.1) <=
     ∑ _U ∈ A.powersetCard r, ((f : ℝ) / (d : ℝ)) ^ r := by
       apply Finset.sum_le_sum
       intro U hU
       have hUr : U.card = r := (Finset.mem_powersetCard.mp hU).2
       dsimp only [μΩ]
       rw [qd.qhl, hcardΩ]
       calc _ = (((Finset.univ.powersetCard f).filter fun B : Finset (Fin d) => U ⊆ B).card : ℝ) /
             (Nat.choose d f : ℝ) := by
               congr 1
               norm_cast
               apply Finset.card_bij (fun B _ => B.1)
               · intro B hB; simp only [Finset.mem_filter, Finset.mem_powersetCard] at hB ⊢
                 exact ⟨⟨Finset.subset_univ _, B.2⟩, hB.2⟩
               · intro B₁ _ B₂ _ heq; exact Subtype.ext heq
               · intro B hB; simp only [Finset.mem_filter, Finset.mem_powersetCard] at hB ⊢
                 exact ⟨⟨B, hB.1.2⟩, ⟨Finset.mem_univ _, hB.2⟩, rfl⟩
         _ <= ((f : ℝ) / (d : ℝ)) ^ r := by
               rw [<- hUr]
               exact qfw d f U hd hfd
 have h4 : ∑ _U ∈ A.powersetCard r, ((f : ℝ) / (d : ℝ)) ^ r =
     (Nat.choose f r : ℝ) * ((f : ℝ) / (d : ℝ)) ^ r := by
   rw [Finset.sum_const, Finset.card_powersetCard, hA, nsmul_eq_mul]
 linarith

theorem qgl :
   ∀ᶠ b : ℕ in atTop, ∀ᶠ z : ℝ in atTop,
     let L : ℕ := b ^ 2
     let f : ℕ := ⌈(b : ℝ) ^ 4 * z ^ 2⌉₊
     let d : ℕ := L ^ 2 * f
     let t : ℕ := ⌈Real.exp (z ^ 2)⌉₊
     ∃ S : Fin t -> Finset (Fin d),
       (∀ i, (S i).card = f) ∧
       (∀ i j, i ≠ j -> ((S i ∩ S j).card : ℝ) < (f : ℝ) / (4 * (L : ℝ))) := by
 filter_upwards [eventually_ge_atTop (6 : ℕ)] with b hb
 filter_upwards [eventually_ge_atTop (2 : ℝ)] with z hz
 intro L f d t
 have hbR : (6 : ℝ) <= (b : ℝ) := by exact_mod_cast hb
 have hL : 36 <= L := by dsimp [L]; nlinarith
 have hLR : (36 : ℝ) <= (L : ℝ) := by exact_mod_cast hL
 have hLpos : (0 : ℝ) < (L : ℝ) := by linarith
 have hf_ge : (b : ℝ) ^ 4 * z ^ 2 <= (f : ℝ) := Nat.le_ceil _
 have hf_posR : (1 : ℝ) <= (f : ℝ) := by
   have hb4 : (1 : ℝ) <= (b : ℝ) ^ 4 := one_le_pow₀ (by linarith)
   have hz2' : (1 : ℝ) <= z ^ 2 := by nlinarith
   nlinarith
 have hf_pos : 0 < f := by exact_mod_cast hf_posR
 have hd_pos : 0 < d := by dsimp [d]; positivity
 have hfd : f <= d := by
   dsimp [d]
   exact Nat.le_mul_of_pos_left f (by positivity)
 let r : ℕ := ⌈(f : ℝ) / (4 * (L : ℝ))⌉₊
 have hr_ge : (f : ℝ) / (4 * (L : ℝ)) <= (r : ℝ) := Nat.le_ceil _
 have hr_posR : (0 : ℝ) < (r : ℝ) := lt_of_lt_of_le (by positivity) hr_ge
 have hr_pos : 1 <= r := by exact_mod_cast hr_posR
 have hr_z2 : 9 * z ^ 2 <= (r : ℝ) := by
   have hLsq : (L : ℝ) = (b : ℝ) ^ 2 := by dsimp [L]; push_cast; ring
   have h1 : (b : ℝ) ^ 2 * z ^ 2 / 4 <= (f : ℝ) / (4 * (L : ℝ)) := by
     rw [hLsq, div_le_div_iff₀ (by norm_num) (by positivity)]
     nlinarith [pow_nonneg (show (0 : ℝ) <= b by linarith) 2]
   have hb2 : (36 : ℝ) <= (b : ℝ) ^ 2 := by nlinarith
   nlinarith
 let Ω := {B : Finset (Fin d) // B.card = f}
 have _ : Nonempty {B : Finset (Fin d) // B.card = f} := by
   obtain ⟨B, _, hB⟩ := Finset.exists_subset_card_eq
     (show f <= (Finset.univ : Finset (Fin d)).card by simpa)
   exact ⟨⟨B, hB⟩⟩
 have _ : Nonempty Ω := ‹_›
 let μ := qd.uniform Ω
 let ν := qd.iid μ t
 have hbase : (Real.exp 1 * (f : ℝ) / (r : ℝ)) * ((f : ℝ) / (d : ℝ)) <= Real.exp (-1) := by
   have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
   have hdR : (d : ℝ) = (L : ℝ) ^ 2 * (f : ℝ) := by dsimp [d]; push_cast; ring
   have h1 : (f : ℝ) / (r : ℝ) <= 4 * (L : ℝ) := by
     have hmul : (f : ℝ) <= (r : ℝ) * (4 * (L : ℝ)) := (div_le_iff₀ (by positivity)).mp hr_ge
     rw [div_le_iff₀ hr_posR]
     linarith
   have h2 : (f : ℝ) / (d : ℝ) = 1 / (L : ℝ) ^ 2 := by
     rw [hdR]; field_simp
   have h3 : (Real.exp 1 * (f : ℝ) / (r : ℝ)) * ((f : ℝ) / (d : ℝ)) <=
       Real.exp 1 * (4 * (L : ℝ)) * (1 / (L : ℝ) ^ 2) := by
     rw [h2, show Real.exp 1 * (f : ℝ) / (r : ℝ) = Real.exp 1 * ((f : ℝ) / (r : ℝ)) by ring]
     exact mul_le_mul_of_nonneg_right
       (mul_le_mul_of_nonneg_left h1 (Real.exp_pos 1).le) (by positivity)
   have h4 : Real.exp 1 * (4 * (L : ℝ)) * (1 / (L : ℝ) ^ 2) = 4 * Real.exp 1 / (L : ℝ) := by
     field_simp
   have h5 : 4 * Real.exp 1 / (L : ℝ) <= 1 / 3 := by
     rw [div_le_div_iff₀ hLpos (by norm_num)]
     linarith
   have h6 : (1 : ℝ) / 3 <= Real.exp (-1) := by
     rw [Real.exp_neg, one_div]
     exact inv_anti₀ (Real.exp_pos 1) he3.le
   linarith
 have hpair_bound : ∀ i j : Fin t, i ≠ j ->
     ν.prob (fun S => ¬ ((S i).1 ∩ (S j).1).card < (f : ℝ) / (4 * (L : ℝ))) <=
       Real.exp (-9 * z ^ 2) := by
   intro i j hij
   have hmono : ν.prob (fun S => ¬ (((S i).1 ∩ (S j).1).card : ℝ) < (f : ℝ) / (4 * (L : ℝ))) <=
       ν.prob (fun S => r <= ((S i).1 ∩ (S j).1).card) := by
     apply ν.q4
     intro S hS
     exact Nat.ceil_le.mpr (le_of_not_gt hS)
   have hstep := qft μ hij (fun A B : Ω => r <= (A.1 ∩ B.1).card)
   have hq : (Nat.choose f r : ℝ) * ((f : ℝ) / (d : ℝ)) ^ r <= Real.exp (-9 * z ^ 2) := by
     calc (Nat.choose f r : ℝ) * ((f : ℝ) / (d : ℝ)) ^ r
         <= (Real.exp 1 * (f : ℝ) / (r : ℝ)) ^ r * ((f : ℝ) / (d : ℝ)) ^ r :=
           mul_le_mul_of_nonneg_right (qcq f r hr_pos) (by positivity)
       _ = ((Real.exp 1 * (f : ℝ) / (r : ℝ)) * ((f : ℝ) / (d : ℝ))) ^ r := (mul_pow _ _ _).symm
       _ <= (Real.exp (-1)) ^ r := pow_le_pow_left₀ (by positivity) hbase r
       _ = Real.exp (-(r : ℝ)) := by rw [<- Real.exp_nat_mul]; congr 1; ring
       _ <= Real.exp (-9 * z ^ 2) := Real.exp_le_exp.mpr (by linarith)
   calc ν.prob (fun S => ¬ (((S i).1 ∩ (S j).1).card : ℝ) < (f : ℝ) / (4 * (L : ℝ)))
       <= ν.prob (fun S => r <= ((S i).1 ∩ (S j).1).card) := hmono
     _ <= μ.qj (fun A => μ.prob (fun B => r <= (A.1 ∩ B.1).card)) := hstep
     _ <= μ.qj (fun _ => Real.exp (-9 * z ^ 2)) := by
         apply μ.qcx
         intro A
         exact (qdv hd_pos hfd A.1 A.2).trans hq
     _ = Real.exp (-9 * z ^ 2) := μ.qb5 _
 let badPairs : Finset (Fin t × Fin t) := Finset.univ.filter fun p => p.1 ≠ p.2
 have htotal : ν.prob (fun S => ∃ p ∈ badPairs,
     ¬ (((S p.1).1 ∩ (S p.2).1).card : ℝ) < (f : ℝ) / (4 * (L : ℝ))) < 1 := by
   have hsum := qz ν badPairs
     (fun p S => ¬ (((S p.1).1 ∩ (S p.2).1).card : ℝ) < (f : ℝ) / (4 * (L : ℝ)))
   have hcard : (badPairs.card : ℝ) <= (t : ℝ) ^ 2 := by
     exact_mod_cast (by
       calc badPairs.card <= Fintype.card (Fin t × Fin t) := Finset.card_le_univ _
         _ = t ^ 2 := by simp [sq])
   have ht_le : (t : ℝ) <= 2 * Real.exp (z ^ 2) := by
     have hceil : (t : ℝ) < Real.exp (z ^ 2) + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
     have hexp1 : (1 : ℝ) <= Real.exp (z ^ 2) := Real.one_le_exp (by positivity)
     linarith
   have ht2 : (t : ℝ) ^ 2 <= 4 * Real.exp (2 * z ^ 2) := by
     calc (t : ℝ) ^ 2 <= (2 * Real.exp (z ^ 2)) ^ 2 :=
           pow_le_pow_left₀ (Nat.cast_nonneg _) ht_le 2
       _ = 4 * Real.exp (2 * z ^ 2) := by rw [mul_pow, <- Real.exp_nat_mul]; ring
   have hexp_lt : 4 * Real.exp (2 * z ^ 2) * Real.exp (-9 * z ^ 2) < 1 := by
     rw [mul_assoc, <- Real.exp_add]
     have hz2 : (4 : ℝ) <= z ^ 2 := by nlinarith
     have hle : Real.exp (2 * z ^ 2 + -9 * z ^ 2) <= Real.exp (-2) :=
       Real.exp_le_exp.mpr (by linarith)
     have he2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
     have h4e : 4 * Real.exp (-2) < 1 := by
       rw [Real.exp_neg, show Real.exp 2 = (Real.exp 1) ^ 2 by rw [<- Real.exp_nat_mul]; norm_num]
       have hsq : (4 : ℝ) < (Real.exp 1) ^ 2 := by nlinarith
       rw [mul_inv_lt_iff₀ (by positivity), one_mul]
       exact hsq
     linarith
   calc ν.prob (fun S => ∃ p ∈ badPairs,
           ¬ (((S p.1).1 ∩ (S p.2).1).card : ℝ) < (f : ℝ) / (4 * (L : ℝ)))
       <= ∑ p ∈ badPairs, ν.prob (fun S =>
           ¬ (((S p.1).1 ∩ (S p.2).1).card : ℝ) < (f : ℝ) / (4 * (L : ℝ))) := hsum
     _ <= ∑ _p ∈ badPairs, Real.exp (-9 * z ^ 2) :=
         Finset.sum_le_sum fun p hp => hpair_bound p.1 p.2 (Finset.mem_filter.mp hp).2
     _ = (badPairs.card : ℝ) * Real.exp (-9 * z ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
     _ <= 4 * Real.exp (2 * z ^ 2) * Real.exp (-9 * z ^ 2) :=
         mul_le_mul_of_nonneg_right (hcard.trans ht2) (Real.exp_pos _).le
     _ < 1 := hexp_lt
 obtain ⟨S, hS⟩ := qa9 ν htotal
 refine ⟨fun i => (S i).1, fun i => (S i).2, fun i j hij => ?_⟩
 by_contra hbad
 exact hS ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, hbad⟩

end

end JSP496

end

section

namespace JSP496

open scoped BigOperators
open Filter

open scoped Classical

structure qg where
 b : ℕ
 L : ℕ
 f : ℕ
 d : ℕ
 t : ℕ
 S : Fin t -> Finset (Fin d)
 hb : 4 <= b
 hL : L = b ^ 2
 hf : 0 < f
 hScard : ∀ p, (S p).card = f
 hSinter : ∀ p q, p ≠ q -> 4 * L * (S p ∩ S q).card < f

namespace qg

variable (g : qg)

def Q : ℕ := g.L * g.f

theorem qb1 : 4 * g.b <= g.L := by
 rw [g.hL]
 have := g.hb
 nlinarith

theorem qhs : 16 <= g.L := by
 have := g.hb
 have := g.qb1
 omega

theorem L_pos : 0 < g.L := by have := g.qhs; omega

theorem Q_pos : 0 < g.Q := Nat.mul_pos g.L_pos g.hf

instance instNeZeroQ : NeZero g.Q := ⟨g.Q_pos.ne'⟩

abbrev Pt := Fin g.d -> ZMod g.Q

def M : ℕ := g.Q ^ g.d

theorem card_Pt : Fintype.card g.Pt = g.M := by
 simp [Pt, M, ZMod.card]

theorem M_pos : 0 < g.M := Nat.pow_pos g.Q_pos

def indVec (A : Finset (Fin g.d)) : g.Pt :=
 fun r => if r ∈ A then 1 else 0

def subsetSum (A : Finset (Fin g.d)) (x : g.Pt) : ZMod g.Q :=
 ∑ r ∈ A, x r

def binOf (u : ZMod g.Q) : ℕ := u.val / g.f

theorem qju (u : ZMod g.Q) : g.binOf u < g.L := by
 rw [binOf, Nat.div_lt_iff_lt_mul g.hf]
 have hu : u.val < g.Q := u.val_lt
 simpa [Q] using hu

def bin (p : Fin g.t) (x : g.Pt) : ℕ := g.binOf (g.subsetSum (g.S p) x)

theorem bin_lt (p : Fin g.t) (x : g.Pt) : g.bin p x < g.L := g.qju _

def binFin (p : Fin g.t) (x : g.Pt) : Fin g.L := ⟨g.bin p x, g.bin_lt p x⟩

def qeh (k : ℕ) : Prop := 2 * g.b + 2 <= k ∧ k <= g.L - 2

theorem qib (k : ℕ) (hk : g.qeh k) : k < g.L := by
 have := g.qhs; rcases hk with ⟨_, _⟩; omega

def qat : ℕ := g.L - 2 * g.b - 3

noncomputable def qdf : Finset (Fin g.L) :=
 Finset.univ.filter fun k => g.qeh k.val

theorem qjc : g.qdf.card = g.qat := by
 have h1 : g.qdf.card = (Finset.Icc (2 * g.b + 2) (g.L - 2)).card := by
   refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
   · intro k hk
     rw [qdf, Finset.mem_filter] at hk
     exact Finset.mem_Icc.mpr hk.2
   · intro a _ b _ hab; exact Fin.ext hab
   · intro n hn
     have hnb : g.qeh n := Finset.mem_Icc.mp hn
     refine ⟨⟨n, g.qib n hnb⟩, ?_, rfl⟩
     rw [qdf, Finset.mem_filter]
     exact ⟨Finset.mem_univ _, hnb⟩
 rw [h1, Nat.card_Icc, qat]
 have := g.hb; have := g.qb1
 omega

def isBlock (p : Fin g.t) (x : g.Pt) : Prop := g.qeh (g.bin p x)

noncomputable def blocks (p : Fin g.t) : Finset g.Pt :=
 Finset.univ.filter fun x => g.isBlock p x

def qa : ℕ := (g.M / g.L) * g.qat

theorem qfi (A : Finset (Fin g.d)) (x : g.Pt) {r₀ : Fin g.d} (hr₀ : r₀ ∈ A)
   (δ : ZMod g.Q) :
   g.subsetSum A (Function.update x r₀ (x r₀ + δ)) = g.subsetSum A x + δ := by
 unfold subsetSum
 rw [<- Finset.add_sum_erase _ _ hr₀, <- Finset.add_sum_erase A x hr₀]
 have hrest : ∑ r ∈ A.erase r₀, Function.update x r₀ (x r₀ + δ) r =
     ∑ r ∈ A.erase r₀, x r := by
   apply Finset.sum_congr rfl
   intro r hr
   exact Function.update_of_ne (Finset.ne_of_mem_erase hr) _ _
 rw [hrest, Function.update_self]
 ring

theorem qhx (p : Fin g.t) (u : ZMod g.Q) :
   (Finset.univ.filter fun x : g.Pt => g.subsetSum (g.S p) x = u).card =
   (Finset.univ.filter fun x : g.Pt => g.subsetSum (g.S p) x = 0).card := by
 have hne : (g.S p).Nonempty := Finset.card_pos.mp (by rw [g.hScard p]; exact g.hf)
 obtain ⟨r₀, hr₀⟩ := hne
 refine Finset.card_bij (fun x _ => Function.update x r₀ (x r₀ - u)) ?_ ?_ ?_
 · intro x hx
   rw [Finset.mem_filter] at hx ⊢
   refine ⟨Finset.mem_univ _, ?_⟩
   rw [show x r₀ - u = x r₀ + (-u) by ring, g.qfi _ _ hr₀, hx.2]
   ring
 · intro x _ y _ hxy
   funext r
   by_cases hr : r = r₀
   · subst hr
     have := congrFun hxy r
     simp only [Function.update_self] at this
     exact sub_left_injective this
   · have := congrFun hxy r
     simpa [Function.update_of_ne hr] using this
 · intro y hy
   rw [Finset.mem_filter] at hy
   refine ⟨Function.update y r₀ (y r₀ + u), ?_, ?_⟩
   · rw [Finset.mem_filter]
     exact ⟨Finset.mem_univ _, by rw [g.qfi _ _ hr₀, hy.2, zero_add]⟩
   · funext r
     by_cases hr : r = r₀
     · subst hr; simp
     · simp [Function.update_of_ne hr]

theorem qe2 (p : Fin g.t) :
   (g.blocks p).card * g.L = g.M * g.qat := by
 let fiber : ZMod g.Q -> Finset g.Pt := fun u =>
   Finset.univ.filter fun x : g.Pt => g.subsetSum (g.S p) x = u
 have hfib : ∀ u, (fiber u).card = (fiber 0).card := g.qhx p
 have hfib_disj : ∀ u v : ZMod g.Q, u ≠ v -> Disjoint (fiber u) (fiber v) := by
   intro u v huv
   rw [Finset.disjoint_left]
   intro x hxu hxv
   rw [Finset.mem_filter] at hxu hxv
   exact huv (hxu.2.symm.trans hxv.2)
 have hM : g.M = g.Q * (fiber 0).card := by
   rw [<- g.card_Pt]
   have hpart : (Finset.univ : Finset g.Pt) = Finset.univ.biUnion fiber := by
     ext x
     simp only [fiber, Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
     exact ⟨g.subsetSum (g.S p) x, rfl⟩
   have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (ZMod g.Q)) fiber :=
     fun u _ v _ huv => hfib_disj u v huv
   rw [<- Finset.card_univ, hpart, Finset.card_biUnion hdisj]
   simp only [hfib, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
 let validU : Finset (ZMod g.Q) := Finset.univ.filter fun u => g.qeh (g.binOf u)
 have hvalidU : validU.card = g.qat * g.f := by
   rw [<- g.qjc, <- Fintype.card_fin g.f, <- Finset.card_univ (α := Fin g.f),
     <- Finset.card_product]
   refine Finset.card_bij
     (fun u _ => (⟨g.binOf u, g.qju u⟩, ⟨u.val % g.f, Nat.mod_lt _ g.hf⟩)) ?_ ?_ ?_
   · intro u hu
     rw [Finset.mem_filter] at hu
     refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩
     rw [qdf, Finset.mem_filter]
     exact ⟨Finset.mem_univ _, hu.2⟩
   · intro u₁ _ u₂ _ h
     have h1 : u₁.val / g.f = u₂.val / g.f := congrArg (fun x => x.1.val) h
     have h2 : u₁.val % g.f = u₂.val % g.f := congrArg (fun x => x.2.val) h
     apply ZMod.val_injective
     have e1 := Nat.div_add_mod u₁.val g.f
     have e2 := Nat.div_add_mod u₂.val g.f
     rw [h1, h2] at e1
     omega
   · intro kr hkr
     rcases kr with ⟨k, r⟩
     have hk : k ∈ g.qdf := (Finset.mem_product.mp hkr).1
     rw [qdf, Finset.mem_filter] at hk
     let n : ℕ := g.f * k.val + r.val
     have hn : n < g.Q := by
       dsimp [n, Q]
       have hk1 : k.val + 1 <= g.L := k.isLt
       nlinarith [r.isLt, Nat.mul_le_mul_right g.f hk1]
     have hdiv : n / g.f = k.val := by
       dsimp [n]
       rw [Nat.mul_add_div g.hf, Nat.div_eq_of_lt r.isLt, add_zero]
     have hmod : n % g.f = r.val := by
       dsimp [n]
       rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
     refine ⟨(n : ZMod g.Q), ?_, ?_⟩
     · rw [Finset.mem_filter]
       exact ⟨Finset.mem_univ _, by simpa [binOf, ZMod.val_natCast_of_lt hn, hdiv] using hk.2⟩
     · apply Prod.ext
       · exact Fin.ext (by simp [binOf, ZMod.val_natCast_of_lt hn, hdiv])
       · exact Fin.ext (by simp [ZMod.val_natCast_of_lt hn, hmod])
 have hblocks : (g.blocks p).card = validU.card * (fiber 0).card := by
   have hpart : g.blocks p = validU.biUnion fiber := by
     ext x
     rw [blocks, Finset.mem_filter, Finset.mem_biUnion]
     constructor
     · intro hx
       refine ⟨g.subsetSum (g.S p) x, ?_, ?_⟩
       · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2⟩
       · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
     · rintro ⟨u, hu, hxu⟩
       rw [Finset.mem_filter] at hu hxu
       exact ⟨Finset.mem_univ _, by simpa [isBlock, bin, hxu.2] using hu.2⟩
   have hdisj : Set.PairwiseDisjoint (validU : Set (ZMod g.Q)) fiber :=
     fun u _ v _ huv => hfib_disj u v huv
   rw [hpart, Finset.card_biUnion hdisj]
   simp only [hfib, Finset.sum_const, smul_eq_mul]
 set fc := (fiber 0).card
 rw [hblocks, hvalidU, hM]
 change g.qat * g.f * fc * g.L = g.L * g.f * fc * g.qat
 ring

theorem L_dvd_M (ht : 0 < g.t) : g.L ∣ g.M := by
 have hd : 0 < g.d := by
   have hne : (g.S ⟨0, ht⟩).Nonempty := Finset.card_pos.mp (by rw [g.hScard]; exact g.hf)
   exact Fin.pos hne.choose
 obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
 rw [M, hd', pow_succ, Q]
 exact ⟨g.f * (g.L * g.f) ^ d', by ring⟩

theorem qby (p : Fin g.t) : (g.blocks p).card = g.qa := by
 have hdvd := g.L_dvd_M (Fin.pos p)
 apply Nat.eq_of_mul_eq_mul_right g.L_pos
 rw [g.qe2 p, qa, mul_right_comm, Nat.div_mul_cancel hdvd]

theorem qee (p : Fin g.t) :
   (1 - 4 / (g.b : ℝ)) * (g.M : ℝ) <= ((g.blocks p).card : ℝ) := by
 have hbR : (4 : ℝ) <= (g.b : ℝ) := by exact_mod_cast g.hb
 have hbpos : (0 : ℝ) < (g.b : ℝ) := by linarith
 have hLpos : (0 : ℝ) < (g.L : ℝ) := by exact_mod_cast g.L_pos
 have hLR : (g.L : ℝ) = (g.b : ℝ) ^ 2 := by rw [g.hL]; push_cast; ring
 have hKge : (g.L : ℝ) - 4 * (g.b : ℝ) <= (g.qat : ℝ) := by
   have h4 := g.qb1
   have hb := g.hb
   have hnat : g.L - 4 * g.b <= g.qat := by dsimp [qat]; omega
   have := Nat.cast_le (α := ℝ).mpr hnat
   rwa [Nat.cast_sub h4, Nat.cast_mul, Nat.cast_ofNat] at this
 have heq : ((g.blocks p).card : ℝ) * (g.L : ℝ) = (g.M : ℝ) * (g.qat : ℝ) := by
   exact_mod_cast g.qe2 p
 have hmul : (1 - 4 / (g.b : ℝ)) * (g.M : ℝ) * (g.L : ℝ) <=
     ((g.blocks p).card : ℝ) * (g.L : ℝ) := by
   rw [heq]
   have h1 : (1 - 4 / (g.b : ℝ)) * (g.L : ℝ) = (g.L : ℝ) - 4 * (g.b : ℝ) := by
     rw [hLR]; field_simp
   calc (1 - 4 / (g.b : ℝ)) * (g.M : ℝ) * (g.L : ℝ)
       = (g.M : ℝ) * ((1 - 4 / (g.b : ℝ)) * (g.L : ℝ)) := by ring
     _ = (g.M : ℝ) * ((g.L : ℝ) - 4 * (g.b : ℝ)) := by rw [h1]
     _ <= (g.M : ℝ) * (g.qat : ℝ) :=
         mul_le_mul_of_nonneg_left hKge (Nat.cast_nonneg _)
 exact le_of_mul_le_mul_right hmul hLpos

theorem qjp (ht : 0 < g.t) : 0 < g.qa := by
 have hdvd := g.L_dvd_M ht
 have hq : 0 < g.M / g.L := Nat.div_pos (Nat.le_of_dvd g.M_pos hdvd) g.L_pos
 have hk : 0 < g.qat := by
   dsimp [qat]; have := g.hb; have := g.qb1; omega
 exact Nat.mul_pos hq hk

def guardPt (p : Fin g.t) (x : g.Pt) (c : Fin g.b) : g.Pt :=
 let shift : ℕ := g.bin p x - 2 * (c.val + 1)
 fun r => x r - (shift : ZMod g.Q) * g.indVec (g.S p) r

abbrev qhj := Fin g.b × g.Pt × Fin g.L

def qaz (p : Fin g.t) (x : g.Pt) (c : Fin g.b) : g.qhj :=
 (c, g.guardPt p x c, g.binFin p x)

theorem qif (A B : Finset (Fin g.d)) :
   g.subsetSum B (g.indVec A) = ((A ∩ B).card : ZMod g.Q) := by
 unfold subsetSum indVec
 rw [Finset.sum_boole]
 congr 1
 apply congrArg Finset.card
 ext r
 simp [and_comm]

theorem qe4 (p q : Fin g.t) (x : g.Pt) (c : Fin g.b) :
   g.subsetSum (g.S q) (g.guardPt p x c) =
     g.subsetSum (g.S q) x -
       ((g.bin p x - 2 * (c.val + 1) : ℕ) : ZMod g.Q) * ((g.S p ∩ g.S q).card : ZMod g.Q) := by
 unfold subsetSum guardPt
 simp only [Finset.sum_sub_distrib, <- Finset.mul_sum]
 rw [show ∑ r ∈ g.S q, g.indVec (g.S p) r = g.subsetSum (g.S q) (g.indVec (g.S p)) from rfl,
   g.qif]

theorem qjw (p : Fin g.t) (x : g.Pt) (hx : g.isBlock p x) (c : Fin g.b) :
   g.bin p (g.guardPt p x c) = 2 * (c.val + 1) := by
 unfold bin
 rw [g.qe4, Finset.inter_self, g.hScard p]
 set s := g.subsetSum (g.S p) x
 set k := s.val / g.f
 set rem := s.val % g.f
 have hk_eq : g.bin p x = k := rfl
 rw [hk_eq]
 have h2c : 2 * (c.val + 1) <= k := by
   have := hx.1; have := c.isLt; omega
 have hrem_lt : rem < g.f := Nat.mod_lt _ g.hf
 have hdiv : g.f * k + rem = s.val := Nat.div_add_mod s.val g.f
 have htarget_lt : g.f * (2 * (c.val + 1)) + rem < g.Q := by
   have hQ : g.Q = g.L * g.f := rfl
   have hle : 2 * (c.val + 1) + 1 <= g.L := by
     have := c.isLt; have := g.hb; have := g.qb1; omega
   nlinarith [Nat.mul_le_mul_right g.f hle]
 have hcast : s - ((k - 2 * (c.val + 1) : ℕ) : ZMod g.Q) * (g.f : ZMod g.Q) =
     ((g.f * (2 * (c.val + 1)) + rem : ℕ) : ZMod g.Q) := by
   apply sub_eq_iff_eq_add.mpr
   have hnat : s.val = g.f * (2 * (c.val + 1)) + rem + (k - 2 * (c.val + 1)) * g.f := by
     have hsub : (k - 2 * (c.val + 1)) * g.f + 2 * (c.val + 1) * g.f = k * g.f := by
       rw [<- Nat.add_mul, Nat.sub_add_cancel h2c]
     nlinarith
   conv_lhs => rw [<- ZMod.natCast_zmod_val s]
   rw [<- Nat.cast_mul, <- Nat.cast_add]
   exact congrArg (Nat.cast (R := ZMod g.Q)) hnat
 rw [hcast, binOf, ZMod.val_natCast_of_lt htarget_lt,
   Nat.mul_add_div g.hf, Nat.div_eq_of_lt hrem_lt, add_zero]

theorem qg5 {p : Fin g.t} {x x' : g.Pt} {c c' : Fin g.b}
   (heq : g.qaz p x c = g.qaz p x' c') : c = c' ∧ x = x' := by
 have hc : c = c' := congrArg Prod.fst heq
 subst hc
 have hk : g.bin p x = g.bin p x' := congrArg (fun a => a.2.2.val) heq
 have hy : g.guardPt p x c = g.guardPt p x' c := congrArg (fun a => a.2.1) heq
 refine ⟨rfl, ?_⟩
 funext r
 have hr := congrFun hy r
 simp only [guardPt, hk] at hr
 exact sub_left_injective hr

def qa2 (q : Fin g.t) (a : g.qhj) : Prop :=
 ∃ x : g.Pt, g.isBlock q x ∧ g.qaz q x a.1 = a

theorem qcf {q : Fin g.t} {a : g.qhj}
   (ha : g.qa2 q a) : g.bin q a.2.1 = 2 * (a.1.val + 1) := by
 obtain ⟨x, hx, hax⟩ := ha
 have hy : g.guardPt q x a.1 = a.2.1 := congrArg (fun z => z.2.1) hax
 rw [<- hy]
 exact g.qjw q x hx a.1

def qcg (k₁ k₂ : ℕ) : Prop :=
 k₁ < g.L ∧ k₂ < g.L ∧
   ((k₁ + 2 <= k₂ ∧ k₂ + 2 <= k₁ + g.L) ∨ (k₂ + 2 <= k₁ ∧ k₁ + 2 <= k₂ + g.L))

theorem qfc {c₁ c₂ : Fin g.b} (hne : c₁ ≠ c₂) :
   g.qcg (2 * (c₁.val + 1)) (2 * (c₂.val + 1)) := by
 have hb := g.hb; have hL4 := g.qb1
 have h1 := c₁.isLt; have h2 := c₂.isLt
 have hv : c₁.val ≠ c₂.val := fun h => hne (Fin.ext h)
 refine ⟨by omega, by omega, ?_⟩
 omega

theorem qfa (c : Fin g.b) {k : ℕ} (hk : g.qeh k) :
   g.qcg (2 * (c.val + 1)) k := by
 have h1 := c.isLt
 have h2 := g.qib k hk
 rcases hk with ⟨_, _⟩
 exact ⟨by omega, h2, Or.inl ⟨by omega, by omega⟩⟩

private theorem qgp (a b : ZMod g.Q) :
   (a - b).val = if b.val <= a.val then a.val - b.val else g.Q + a.val - b.val := by
 split_ifs with hba
 · have heq : a - b = ((a.val - b.val : ℕ) : ZMod g.Q) := by
     rw [Nat.cast_sub hba, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
   rw [heq, ZMod.val_natCast_of_lt (by have := a.val_lt; omega)]
 · have heq : a - b = ((g.Q + a.val - b.val : ℕ) : ZMod g.Q) := by
     have hle : b.val <= g.Q + a.val := by have := b.val_lt; omega
     rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, zero_add,
       ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
   rw [heq, ZMod.val_natCast_of_lt (by have := a.val_lt; omega)]

private theorem qd9 {u v : ZMod g.Q}
   (hsep : g.qcg (g.binOf u) (g.binOf v)) :
   g.f < (u - v).val ∧ g.f < (v - u).val := by
 rcases hsep with ⟨_, _, hcase⟩
 have hf := g.hf
 have hQ : g.Q = g.L * g.f := rfl
 have hu_lo : g.binOf u * g.f <= u.val := by
   rw [mul_comm]; exact Nat.mul_div_le u.val g.f
 have hu_hi : u.val < (g.binOf u + 1) * g.f := by
   rw [mul_comm]; exact Nat.lt_mul_div_succ u.val hf
 have hv_lo : g.binOf v * g.f <= v.val := by
   rw [mul_comm]; exact Nat.mul_div_le v.val g.f
 have hv_hi : v.val < (g.binOf v + 1) * g.f := by
   rw [mul_comm]; exact Nat.lt_mul_div_succ v.val hf
 rw [g.qgp u v, g.qgp v u]
 rcases hcase with ⟨hgap1, hgap2⟩ | ⟨hgap1, hgap2⟩
 · have h1 : u.val + g.f < v.val := by nlinarith
   have h2 : v.val + g.f < g.Q + u.val := by nlinarith
   have hvu : u.val < v.val := by omega
   have hnot : ¬ v.val <= u.val := by omega
   simp only [hnot, hvu.le, ↓reduceIte]
   omega
 · have h1 : v.val + g.f < u.val := by nlinarith
   have h2 : u.val + g.f < g.Q + v.val := by nlinarith
   have huv : v.val < u.val := by omega
   have hnot : ¬ u.val <= v.val := by omega
   simp only [hnot, huv.le, ↓reduceIte]
   omega

theorem qb2 {u v : ZMod g.Q} {δ : ℤ}
   (hsep : g.qcg (g.binOf u) (g.binOf v))
   (hδ : δ.natAbs < g.f) (heq : u - v = (δ : ZMod g.Q)) : False := by
 have ⟨h1, h2⟩ := g.qd9 hsep
 have hfQ : g.f <= g.Q := Nat.le_mul_of_pos_left g.f g.L_pos
 rcases Int.natAbs_eq δ with hpos | hneg
 · have hcast : (δ : ZMod g.Q) = (δ.natAbs : ZMod g.Q) := by
     have := congrArg (Int.cast (R := ZMod g.Q)) hpos
     simpa using this
   rw [heq, hcast, ZMod.val_natCast_of_lt (lt_of_lt_of_le hδ hfQ)] at h1
   omega
 · have hcast : -(δ : ZMod g.Q) = (δ.natAbs : ZMod g.Q) := by
     have := congrArg (Int.cast (R := ZMod g.Q)) hneg
     simp only [Int.cast_neg, Int.cast_natCast] at this
     rw [this, neg_neg]
   have hvu : v - u = (δ.natAbs : ZMod g.Q) := by
     calc v - u = -(u - v) := by ring
       _ = -(δ : ZMod g.Q) := by rw [heq]
       _ = (δ.natAbs : ZMod g.Q) := hcast
   rw [hvu, ZMod.val_natCast_of_lt (lt_of_lt_of_le hδ hfQ)] at h2
   omega

theorem qbo {p q : Fin g.t} (hpq : p ≠ q) (x : g.Pt) (c : Fin g.b) :
   ∃ δ : ℤ, 4 * δ.natAbs < g.f ∧
     g.subsetSum (g.S q) (g.guardPt p x c) - g.subsetSum (g.S q) x = (δ : ZMod g.Q) := by
 let shift : ℕ := g.bin p x - 2 * (c.val + 1)
 refine ⟨-((shift * (g.S p ∩ g.S q).card : ℕ) : ℤ), ?_, ?_⟩
 · simp only [Int.natAbs_neg, Int.natAbs_natCast]
   have hshift : shift <= g.L := by
     have := g.bin_lt p x; dsimp [shift]; omega
   have h1 : 4 * (shift * (g.S p ∩ g.S q).card) <= 4 * g.L * (g.S p ∩ g.S q).card := by
     have := Nat.mul_le_mul_right (g.S p ∩ g.S q).card hshift
     linarith
   exact lt_of_le_of_lt h1 (g.hSinter p q hpq)
 · rw [g.qe4]
   push_cast
   ring

theorem qbl {p q : Fin g.t} (hpq : p ≠ q) {x : g.Pt} {c : Fin g.b}
   (hxq : g.isBlock q x) (hgq : g.qa2 q (g.qaz p x c)) : False := by
 obtain ⟨δ, hδ, heq⟩ := g.qbo hpq x c
 have hbg : g.binOf (g.subsetSum (g.S q) (g.guardPt p x c)) = 2 * (c.val + 1) :=
   g.qcf hgq
 have hsep : g.qcg (g.binOf (g.subsetSum (g.S q) (g.guardPt p x c)))
     (g.binOf (g.subsetSum (g.S q) x)) := by
   rw [hbg]
   exact g.qfa c hxq
 exact g.qb2 hsep (by omega) heq

theorem qd1 {p₁ p₂ q : Fin g.t} (h1 : p₁ ≠ q) (h2 : p₂ ≠ q)
   {x : g.Pt} {c₁ c₂ : Fin g.b} (hc : c₁ ≠ c₂)
   (hg1 : g.qa2 q (g.qaz p₁ x c₁))
   (hg2 : g.qa2 q (g.qaz p₂ x c₂)) : False := by
 obtain ⟨δ₁, hδ₁, heq₁⟩ := g.qbo h1 x c₁
 obtain ⟨δ₂, hδ₂, heq₂⟩ := g.qbo h2 x c₂
 have hdiff : g.subsetSum (g.S q) (g.guardPt p₁ x c₁) -
     g.subsetSum (g.S q) (g.guardPt p₂ x c₂) = ((δ₁ - δ₂ : ℤ) : ZMod g.Q) := by
   rw [Int.cast_sub, <- heq₁, <- heq₂]; ring
 have habs : (δ₁ - δ₂).natAbs < g.f := by
   have htri := Int.natAbs_sub_le δ₁ δ₂
   omega
 have hb1 : g.binOf (g.subsetSum (g.S q) (g.guardPt p₁ x c₁)) = 2 * (c₁.val + 1) :=
   g.qcf hg1
 have hb2 : g.binOf (g.subsetSum (g.S q) (g.guardPt p₂ x c₂)) = 2 * (c₂.val + 1) :=
   g.qcf hg2
 have hsep : g.qcg (g.binOf (g.subsetSum (g.S q) (g.guardPt p₁ x c₁)))
     (g.binOf (g.subsetSum (g.S q) (g.guardPt p₂ x c₂))) := by
   rw [hb1, hb2]
   exact g.qfc hc
 exact g.qb2 hsep habs hdiff

abbrev qi (b lc : ℕ) (gc : Fin b -> ℕ) :=
 (Fin b × Fin lc) ⊕ (Σ c : Fin b, Fin (gc c))

def qi.color {b lc : ℕ} {gc : Fin b -> ℕ} : qi b lc gc -> Fin b
 | Sum.inl (c, _) => c
 | Sum.inr ⟨c, _⟩ => c

def qu {b lc : ℕ} {gc : Fin b -> ℕ} (H : SimpleGraph (qi b lc gc)) : Prop :=
 (∀ c₁ i₁ c₂ i₂, ¬ H.Adj (Sum.inl (c₁, i₁)) (Sum.inl (c₂, i₂))) ∧
 (∀ c i₁ i₂, ¬ H.Adj (Sum.inr ⟨c, i₁⟩) (Sum.inr ⟨c, i₂⟩)) ∧
 (∀ c₁ i₁ c₂ i₂, H.Adj (Sum.inl (c₁, i₁)) (Sum.inr ⟨c₂, i₂⟩) -> c₁ = c₂)

structure ql (b lc : ℕ) (gc : Fin b -> ℕ) where
 leaf : Fin b -> Equiv.Perm (Fin lc)
 guard : (c : Fin b) -> Equiv.Perm (Fin (gc c))

inductive qh (lc : ℕ) (gc : Fin g.b -> ℕ) where
 | leaf (x : g.Pt) (c : Fin g.b) (idx : Fin lc)
 | guard (c : Fin g.b) (y : g.Pt) (k : Fin g.L) (idx : Fin (gc c))
 deriving DecidableEq

def qf4 (lc : ℕ) (gc : Fin g.b -> ℕ) :
   g.qh lc gc ≃
     (g.Pt × Fin g.b × Fin lc) ⊕ (Σ c : Fin g.b, g.Pt × Fin g.L × Fin (gc c)) where
 toFun
   | .leaf x c idx => Sum.inl (x, c, idx)
   | .guard c y k idx => Sum.inr ⟨c, y, k, idx⟩
 invFun
   | Sum.inl (x, c, idx) => .leaf x c idx
   | Sum.inr ⟨c, y, k, idx⟩ => .guard c y k idx
 left_inv v := by cases v <;> rfl
 right_inv v := by rcases v with ⟨x, c, idx⟩ | ⟨c, y, k, idx⟩ <;> rfl

instance instFintypeGridVertex (lc : ℕ) (gc : Fin g.b -> ℕ) : Fintype (g.qh lc gc) :=
 Fintype.ofEquiv _ (g.qf4 lc gc).symm

theorem qiu (lc : ℕ) (gc : Fin g.b -> ℕ) :
   Fintype.card (g.qh lc gc) =
     g.M * (g.b * lc + g.L * ∑ c : Fin g.b, gc c) := by
 rw [Fintype.card_congr (g.qf4 lc gc), Fintype.card_sum,
   Fintype.card_prod, Fintype.card_prod, Fintype.card_sigma]
 simp only [Fintype.card_prod, Fintype.card_fin, g.card_Pt]
 rw [show (∑ c : Fin g.b, g.M * (g.L * gc c)) = g.M * (g.L * ∑ c : Fin g.b, gc c) by
   rw [Finset.mul_sum, Finset.mul_sum]]
 ring

def qm {lc : ℕ} {gc : Fin g.b -> ℕ} (p : Fin g.t) (x : g.Pt)
   (π : ql g.b lc gc) : qi g.b lc gc -> g.qh lc gc
 | Sum.inl (c, idx) => .leaf x c (π.leaf c idx)
 | Sum.inr ⟨c, idx⟩ => .guard c (g.guardPt p x c) (g.binFin p x) (π.guard c idx)

theorem qcv {lc : ℕ} {gc : Fin g.b -> ℕ} (p : Fin g.t) (x : g.Pt)
   (π : ql g.b lc gc) : Function.Injective (g.qm p x π) := by
 rintro (⟨c₁, i₁⟩ | ⟨c₁, i₁⟩) (⟨c₂, i₂⟩ | ⟨c₂, i₂⟩) h
 · simp only [qm, qh.leaf.injEq] at h
   rcases h with ⟨_, rfl, hi⟩
   simp [(π.leaf c₁).injective hi]
 · cases h
 · cases h
 · simp only [qm, qh.guard.injEq] at h
   rcases h with ⟨rfl, _, _, hi⟩
   have hi' : π.guard c₁ i₁ = π.guard c₁ i₂ := eq_of_heq hi
   simp [(π.guard c₁).injective hi']

def inBlock {lc : ℕ} {gc : Fin g.b -> ℕ} (p : Fin g.t) (x : g.Pt) : g.qh lc gc -> Prop
 | .leaf x' _ _ => g.isBlock p x ∧ x' = x
 | .guard c y k _ => g.isBlock p x ∧ g.qaz p x c = (c, y, k)

def qa4 {lc : ℕ} {gc : Fin g.b -> ℕ} (p : Fin g.t) : g.qh lc gc -> Prop
 | .leaf x _ _ => g.isBlock p x
 | .guard c y k _ => g.qa2 p (c, y, k)

theorem qah {lc : ℕ} {gc : Fin g.b -> ℕ}
   (p : Fin g.t) (v : g.qh lc gc) :
   g.qa4 p v ↔ ∃ x : g.Pt, g.inBlock p x v := by
 cases v with
 | leaf x c idx => simp [qa4, inBlock]
 | guard c y k idx => simp [qa4, inBlock, qa2]

theorem qcr {lc : ℕ} {gc : Fin g.b -> ℕ} {p : Fin g.t} {x x' : g.Pt}
   {v : g.qh lc gc} (h : g.inBlock p x v) (h' : g.inBlock p x' v) : x = x' := by
 cases v with
 | leaf y c idx => exact h.2.symm.trans h'.2
 | guard c y k idx => exact (g.qg5 (h.2.trans h'.2.symm)).2

theorem qag {lc : ℕ} {gc : Fin g.b -> ℕ} {p : Fin g.t} {x : g.Pt}
   (hx : g.isBlock p x) (π : ql g.b lc gc) (w : qi g.b lc gc) :
   g.inBlock p x (g.qm p x π w) := by
 rcases w with ⟨c, i⟩ | ⟨c, i⟩
 · exact ⟨hx, rfl⟩
 · exact ⟨hx, rfl⟩

theorem qdl {lc : ℕ} {gc : Fin g.b -> ℕ} {p : Fin g.t} {x : g.Pt}
   (π : ql g.b lc gc) {v : g.qh lc gc} (hv : g.inBlock p x v) :
   ∃ w : qi g.b lc gc, g.qm p x π w = v := by
 cases v with
 | leaf x' c idx =>
   rcases hv with ⟨_, rfl⟩
   exact ⟨Sum.inl (c, (π.leaf c).symm idx), by simp [qm]⟩
 | guard c y k idx =>
   rcases hv with ⟨_, haddr⟩
   have hy : g.guardPt p x c = y := congrArg (fun a => a.2.1) haddr
   have hk : g.binFin p x = k := congrArg (fun a => a.2.2) haddr
   exact ⟨Sum.inr ⟨c, (π.guard c).symm idx⟩, by simp [qm, hy, hk]⟩

def qj9 {lc : ℕ} {gc : Fin g.b -> ℕ} (H : SimpleGraph (qi g.b lc gc))
   (π : ql g.b lc gc) (p : Fin g.t) (x : g.Pt) (u v : g.qh lc gc) : Prop :=
 g.isBlock p x ∧ ∃ w₁ w₂ : qi g.b lc gc,
   H.Adj w₁ w₂ ∧ g.qm p x π w₁ = u ∧ g.qm p x π w₂ = v

def qhu {lc : ℕ} {gc : Fin g.b -> ℕ} (H : SimpleGraph (qi g.b lc gc))
   (π : Fin g.t -> g.Pt -> ql g.b lc gc) : SimpleGraph (g.qh lc gc) where
 Adj u v := ∃ p : Fin g.t, ∃ x : g.Pt, g.qj9 H (π p x) p x u v
 symm := ⟨by
   rintro u v ⟨p, x, hx, w₁, w₂, hadj, rfl, rfl⟩
   exact ⟨p, x, hx, w₂, w₁, hadj.symm, rfl, rfl⟩⟩
 loopless := ⟨by
   rintro u ⟨p, x, _, w₁, w₂, hadj, hu1, hu2⟩
   have : w₁ = w₂ := g.qcv p x (π p x) (hu1.trans hu2.symm)
   subst this
   exact H.loopless.irrefl w₁ hadj⟩

theorem qfq {lc : ℕ} {gc : Fin g.b -> ℕ}
   {H : SimpleGraph (qi g.b lc gc)} (hH : qu H)
   (π : Fin g.t -> g.Pt -> ql g.b lc gc)
   {q : Fin g.t} {x₁ x₂ : g.Pt} (hx₁ : g.isBlock q x₁) (hx₂ : g.isBlock q x₂)
   (w₁ w₂ : qi g.b lc gc) :
   (g.qhu H π).Adj (g.qm q x₁ (π q x₁) w₁) (g.qm q x₂ (π q x₂) w₂) ↔
     x₁ = x₂ ∧ H.Adj w₁ w₂ := by
 constructor
 · rintro ⟨p, x, hxp, a₁, a₂, hadj, he₁, he₂⟩
   have hin₁ : g.qa4 q (g.qm p x (π p x) a₁) := by
     rw [he₁]; exact (g.qah q _).mpr ⟨x₁, g.qag hx₁ _ _⟩
   have hin₂ : g.qa4 q (g.qm p x (π p x) a₂) := by
     rw [he₂]; exact (g.qah q _).mpr ⟨x₂, g.qag hx₂ _ _⟩
   have hpq : p = q := by
     by_contra hne
     rcases a₁ with ⟨c₁, i₁⟩ | ⟨c₁, i₁⟩ <;> rcases a₂ with ⟨c₂, i₂⟩ | ⟨c₂, i₂⟩
     · exact hH.1 c₁ i₁ c₂ i₂ hadj
     · exact g.qbl hne hin₁ hin₂
     · exact g.qbl hne hin₂ hin₁
     · have hc : c₁ ≠ c₂ := fun h => by subst h; exact hH.2.1 c₁ i₁ i₂ hadj
       exact g.qd1 hne hne hc hin₁ hin₂
   subst hpq
   have hb₁ : g.inBlock p x (g.qm p x₁ (π p x₁) w₁) := by
     rw [<- he₁]; exact g.qag hxp _ _
   have hb₂ : g.inBlock p x (g.qm p x₂ (π p x₂) w₂) := by
     rw [<- he₂]; exact g.qag hxp _ _
   have ex₁ : x = x₁ := g.qcr hb₁ (g.qag hx₁ _ _)
   have ex₂ : x = x₂ := g.qcr hb₂ (g.qag hx₂ _ _)
   subst ex₁; subst ex₂
   have ew₁ : a₁ = w₁ := g.qcv p x (π p x) he₁
   have ew₂ : a₂ = w₂ := g.qcv p x (π p x) he₂
   subst ew₁; subst ew₂
   exact ⟨rfl, hadj⟩
 · rintro ⟨rfl, hadj⟩
   exact ⟨q, x₁, hx₁, w₁, w₂, hadj, rfl, rfl⟩

theorem qg2 :
   ∀ᶠ b : ℕ in atTop, ∀ᶠ z : ℝ in atTop,
     ∃ g : qg,
       g.b = b ∧ g.L = b ^ 2 ∧
       g.f = ⌈(b : ℝ) ^ 4 * z ^ 2⌉₊ ∧
       g.d = g.L ^ 2 * g.f ∧
       g.t = ⌈Real.exp (z ^ 2)⌉₊ ∧
       0 < g.t := by
 filter_upwards [qgl, eventually_ge_atTop (4 : ℕ)] with b hG01 hb
 filter_upwards [hG01, eventually_ge_atTop (1 : ℝ)] with z hz hz1
 obtain ⟨S, hScard, hSinter⟩ := hz
 have hbR : (4 : ℝ) <= (b : ℝ) := by exact_mod_cast hb
 have hf : 0 < ⌈(b : ℝ) ^ 4 * z ^ 2⌉₊ := Nat.ceil_pos.mpr (by positivity)
 have ht : 0 < ⌈Real.exp (z ^ 2)⌉₊ := Nat.ceil_pos.mpr (Real.exp_pos _)
 have hLposR : (0 : ℝ) < 4 * ((b ^ 2 : ℕ) : ℝ) := by
   have : 0 < b ^ 2 := by positivity
   positivity
 refine ⟨⟨b, b ^ 2, ⌈(b : ℝ) ^ 4 * z ^ 2⌉₊, (b ^ 2) ^ 2 * ⌈(b : ℝ) ^ 4 * z ^ 2⌉₊,
     ⌈Real.exp (z ^ 2)⌉₊, S, hb, rfl, hf, hScard, fun p q hpq => ?_⟩,
   rfl, rfl, rfl, rfl, rfl, ht⟩
 have hR := (lt_div_iff₀ hLposR).mp (hSinter p q hpq)
 have hR' : ((4 * b ^ 2 * (S p ∩ S q).card : ℕ) : ℝ) < (⌈(b : ℝ) ^ 4 * z ^ 2⌉₊ : ℝ) := by
   push_cast at hR ⊢
   linarith
 exact_mod_cast hR'

end qg

end JSP496

end

section

namespace JSP496

namespace qg

variable (g : qg)

def qfs {lc : ℕ} {gc : Fin g.b -> ℕ} :
   g.qh lc gc -> g.qh lc gc -> Prop
 | .guard c₁ y₁ k₁ _, .guard c₂ y₂ k₂ _ =>
     c₁ ≠ c₂ ∧ ∃ p₁ p₂ : Fin g.t, p₁ ≠ p₂ ∧ ∃ x : g.Pt,
       g.isBlock p₁ x ∧ g.isBlock p₂ x ∧
       g.qaz p₁ x c₁ = (c₁, y₁, k₁) ∧
       g.qaz p₂ x c₂ = (c₂, y₂, k₂)
 | _, _ => False

theorem qjj {lc : ℕ} {gc : Fin g.b -> ℕ} {u v : g.qh lc gc}
   (h : g.qfs u v) : g.qfs v u := by
 cases u with
 | leaf _ _ _ => cases h
 | guard c₁ y₁ k₁ i₁ =>
   cases v with
   | leaf _ _ _ => cases h
   | guard c₂ y₂ k₂ i₂ =>
     rcases h with ⟨hc, p₁, p₂, hp, x, hx₁, hx₂, ha₁, ha₂⟩
     exact ⟨hc.symm, p₂, p₁, hp.symm, x, hx₂, hx₁, ha₂, ha₁⟩

theorem qil {lc : ℕ} {gc : Fin g.b -> ℕ} (u : g.qh lc gc) :
   ¬ g.qfs u u := by
 cases u with
 | leaf _ _ _ => intro h; exact h
 | guard c y k i => rintro ⟨hc, _⟩; exact hc rfl

theorem qeu {lc : ℕ} {gc : Fin g.b -> ℕ} {q : Fin g.t}
   {u v : g.qh lc gc} (hu : g.qa4 q u) (hv : g.qa4 q v)
   (hadj : g.qfs u v) : False := by
 cases u with
 | leaf _ _ _ => cases hadj
 | guard c₁ y₁ k₁ i₁ =>
   cases v with
   | leaf _ _ _ => cases hadj
   | guard c₂ y₂ k₂ i₂ =>
     rcases hadj with ⟨hc, p₁, p₂, hp, x, hx₁, hx₂, ha₁, ha₂⟩
     have hg₁ : g.qa2 q (g.qaz p₁ x c₁) := ha₁.symm ▸ hu
     have hg₂ : g.qa2 q (g.qaz p₂ x c₂) := ha₂.symm ▸ hv
     by_cases h1 : p₁ = q
     · subst h1
       exact g.qbl hp.symm hx₁ hg₂
     · by_cases h2 : p₂ = q
       · subst h2
         exact g.qbl hp hx₂ hg₁
       · exact g.qd1 h1 h2 hc hg₁ hg₂

def qa0 {lc : ℕ} {gc : Fin g.b -> ℕ} (H : SimpleGraph (qi g.b lc gc))
   (π : Fin g.t -> g.Pt -> ql g.b lc gc) : SimpleGraph (g.qh lc gc) where
 Adj u v := (g.qhu H π).Adj u v ∨ g.qfs u v
 symm := ⟨fun _ _ h => h.elim (fun h1 => Or.inl h1.symm) (fun h2 => Or.inr (g.qjj h2))⟩
 loopless := ⟨fun u h => h.elim (fun h1 => (g.qhu H π).loopless.irrefl u h1)
   (g.qil u)⟩

theorem qdo {lc : ℕ} {gc : Fin g.b -> ℕ}
   {H : SimpleGraph (qi g.b lc gc)} (hH : qu H)
   (π : Fin g.t -> g.Pt -> ql g.b lc gc)
   {q : Fin g.t} {x₁ x₂ : g.Pt} (hx₁ : g.isBlock q x₁) (hx₂ : g.isBlock q x₂)
   (w₁ w₂ : qi g.b lc gc) :
   (g.qa0 H π).Adj (g.qm q x₁ (π q x₁) w₁) (g.qm q x₂ (π q x₂) w₂) ↔
     x₁ = x₂ ∧ H.Adj w₁ w₂ := by
 constructor
 · rintro (hbase | hextra)
   · exact (g.qfq hH π hx₁ hx₂ w₁ w₂).mp hbase
   · have hu : g.qa4 q (g.qm q x₁ (π q x₁) w₁) :=
       (g.qah q _).mpr ⟨x₁, g.qag hx₁ _ _⟩
     have hv : g.qa4 q (g.qm q x₂ (π q x₂) w₂) :=
       (g.qah q _).mpr ⟨x₂, g.qag hx₂ _ _⟩
     exact (g.qeu hu hv hextra).elim
 · intro h
   exact Or.inl ((g.qfq hH π hx₁ hx₂ w₁ w₂).mpr h)

theorem qda {lc : ℕ} {gc : Fin g.b -> ℕ}
   {H : SimpleGraph (qi g.b lc gc)} (hH : qu H)
   (π : Fin g.t -> g.Pt -> ql g.b lc gc)
   {q : Fin g.t} {x : g.Pt} (hx : g.isBlock q x) (w₁ w₂ : qi g.b lc gc) :
   (g.qa0 H π).Adj (g.qm q x (π q x) w₁) (g.qm q x (π q x) w₂) ↔
     H.Adj w₁ w₂ := by
 simpa using g.qdo hH π hx hx w₁ w₂

theorem qdy {lc : ℕ} {gc : Fin g.b -> ℕ}
   (H : SimpleGraph (qi g.b lc gc))
   (π : Fin g.t -> g.Pt -> ql g.b lc gc)
   {p₁ p₂ : Fin g.t} (hp : p₁ ≠ p₂) {x : g.Pt} (hx₁ : g.isBlock p₁ x) (hx₂ : g.isBlock p₂ x)
   {c₁ c₂ : Fin g.b} (hc : c₁ ≠ c₂) {y₁ y₂ : g.Pt} {k₁ k₂ : Fin g.L}
   (ha₁ : g.qaz p₁ x c₁ = (c₁, y₁, k₁))
   (ha₂ : g.qaz p₂ x c₂ = (c₂, y₂, k₂))
   (i₁ : Fin (gc c₁)) (i₂ : Fin (gc c₂)) :
   (g.qa0 H π).Adj (.guard c₁ y₁ k₁ i₁) (.guard c₂ y₂ k₂ i₂) :=
 Or.inr ⟨hc, p₁, p₂, hp, x, hx₁, hx₂, ha₁, ha₂⟩

def qh.isLeaf {lc : ℕ} {gc : Fin g.b -> ℕ} : g.qh lc gc -> Prop
 | .leaf _ _ _ => True
 | .guard _ _ _ _ => False

def qh.color {lc : ℕ} {gc : Fin g.b -> ℕ} : g.qh lc gc -> Fin g.b
 | .leaf _ c _ => c
 | .guard c _ _ _ => c

theorem qdr {lc : ℕ} {gc : Fin g.b -> ℕ}
   {H : SimpleGraph (qi g.b lc gc)} (hH : qu H)
   (π : Fin g.t -> g.Pt -> ql g.b lc gc)
   (x₁ x₂ : g.Pt) (c₁ c₂ : Fin g.b) (i₁ i₂ : Fin lc) :
   ¬ (g.qa0 H π).Adj (.leaf x₁ c₁ i₁) (.leaf x₂ c₂ i₂) := by
 rintro (⟨p, x, _, w₁, w₂, hadj, he₁, he₂⟩ | hextra)
 · rcases w₁ with ⟨a₁, j₁⟩ | ⟨a₁, j₁⟩ <;> rcases w₂ with ⟨a₂, j₂⟩ | ⟨a₂, j₂⟩
   · exact hH.1 a₁ j₁ a₂ j₂ hadj
   · cases he₂
   · cases he₁
   · cases he₁
 · exact hextra

theorem qct {lc : ℕ} {gc : Fin g.b -> ℕ}
   {H : SimpleGraph (qi g.b lc gc)} (hH : qu H)
   (π : Fin g.t -> g.Pt -> ql g.b lc gc)
   (c : Fin g.b) (y₁ y₂ : g.Pt) (k₁ k₂ : Fin g.L) (i₁ i₂ : Fin (gc c)) :
   ¬ (g.qa0 H π).Adj (.guard c y₁ k₁ i₁) (.guard c y₂ k₂ i₂) := by
 rintro (⟨p, x, _, w₁, w₂, hadj, he₁, he₂⟩ | ⟨hc, _⟩)
 · rcases w₁ with ⟨a₁, j₁⟩ | ⟨a₁, j₁⟩ <;> rcases w₂ with ⟨a₂, j₂⟩ | ⟨a₂, j₂⟩
   · cases he₁
   · cases he₁
   · cases he₂
   · simp only [qm, qh.guard.injEq] at he₁ he₂
     rcases he₁ with ⟨rfl, _, _, _⟩
     rcases he₂ with ⟨rfl, _, _, _⟩
     exact hH.2.1 _ j₁ j₂ hadj
 · exact hc rfl

theorem qa7 {lc : ℕ} {gc : Fin g.b -> ℕ}
   {H : SimpleGraph (qi g.b lc gc)} (hH : qu H)
   (π : Fin g.t -> g.Pt -> ql g.b lc gc)
   (x : g.Pt) (c : Fin g.b) (i : Fin lc)
   (c' : Fin g.b) (y : g.Pt) (k : Fin g.L) (j : Fin (gc c')) :
   (g.qa0 H π).Adj (.leaf x c i) (.guard c' y k j) ↔
     c = c' ∧ ∃ p : Fin g.t, g.isBlock p x ∧
       g.qaz p x c' = (c', y, k) ∧
       H.Adj (Sum.inl (c, (π p x).leaf c |>.symm i))
             (Sum.inr ⟨c', (π p x).guard c' |>.symm j⟩) := by
 constructor
 · rintro (⟨p, x', hxp, w₁, w₂, hadj, he₁, he₂⟩ | hextra)
   · rcases w₁ with ⟨a₁, r₁⟩ | ⟨a₁, r₁⟩ <;> rcases w₂ with ⟨a₂, r₂⟩ | ⟨a₂, r₂⟩
     · cases he₂
     · simp only [qm, qh.leaf.injEq] at he₁
       simp only [qm, qh.guard.injEq] at he₂
       rcases he₁ with ⟨rfl, rfl, rfl⟩
       rcases he₂ with ⟨rfl, rfl, rfl, hj⟩
       have hj' : (π p x').guard a₂ r₂ = j := eq_of_heq hj
       subst hj'
       exact ⟨hH.2.2 a₁ r₁ a₂ r₂ hadj, p, hxp, rfl, by simpa using hadj⟩
     · cases he₁
     · cases he₁
   · exact hextra.elim
 · rintro ⟨_, p, hxp, haddr, hadj⟩
   have hy : g.guardPt p x c' = y := congrArg (fun a => a.2.1) haddr
   have hk : g.binFin p x = k := congrArg (fun a => a.2.2) haddr
   refine Or.inl ⟨p, x, hxp, Sum.inl (c, ((π p x).leaf c).symm i),
     Sum.inr ⟨c', ((π p x).guard c').symm j⟩, hadj, ?_, ?_⟩
   · simp [qm]
   · simp [qm, hy, hk]

theorem qdz {lc : ℕ} {gc : Fin g.b -> ℕ}
   {H : SimpleGraph (qi g.b lc gc)} (hH : qu H)
   (π : Fin g.t -> g.Pt -> ql g.b lc gc)
   {x : g.Pt} {c c' : Fin g.b} {i : Fin lc} {y : g.Pt} {k : Fin g.L} {j : Fin (gc c')}
   (hadj : (g.qa0 H π).Adj (.leaf x c i) (.guard c' y k j)) : c = c' :=
 ((g.qa7 hH π x c i c' y k j).mp hadj).1

end qg

end JSP496

end

section

namespace JSP496

open scoped BigOperators
open OAI.LeanBlast.SecondKahnKalai

open scoped Classical
open qg (qi qu)

def qcj {b lc : ℕ} {gc : Fin b -> ℕ}
   (H : SimpleGraph (qi b lc gc)) (r : ℝ) : Prop :=
 ∀ I : Finset (qi b lc gc), Indep H I ->
   (∀ u ∈ I, ∃ c i, u = Sum.inr ⟨c, i⟩) ->
   ((Finset.univ.filter fun ci : Fin b × Fin lc =>
     ∃ u ∈ I, H.Adj (Sum.inl ci) u).card : ℝ) <= r

namespace qg

variable (g : qg)

noncomputable def qab {lc : ℕ} {gc : Fin g.b -> ℕ}
   (H : SimpleGraph (qi g.b lc gc))
   (π : Fin g.t -> g.Pt -> ql g.b lc gc)
   (I : Finset (g.qh lc gc)) (x : g.Pt) : Finset (Fin g.b × Fin lc) :=
 Finset.univ.filter fun ci => ∃ u ∈ I, (g.qa0 H π).Adj (.leaf x ci.1 ci.2) u

theorem qeb {lc : ℕ} {gc : Fin g.b -> ℕ}
   {H : SimpleGraph (qi g.b lc gc)} (hH : qu H)
   {r : ℝ} (hcov : qcj H r)
   (π : Fin g.t -> g.Pt -> ql g.b lc gc)
   {I : Finset (g.qh lc gc)}
   (hI : Indep (g.qa0 H π) I)
   (hIg : ∀ u ∈ I, ¬ u.isLeaf)
   (x : g.Pt) :
   ((g.qab H π I x).card : ℝ) <= max (lc : ℝ) r := by
 let active : Fin g.t × Fin g.b -> Prop := fun pc =>
   g.isBlock pc.1 x ∧ ∃ j : Fin (gc pc.2),
     qh.guard pc.2 (g.guardPt pc.1 x pc.2) (g.binFin pc.1 x) j ∈ I
 have hlock : ∀ a₁ a₂ : Fin g.t × Fin g.b,
     active a₁ -> active a₂ -> a₁.2 ≠ a₂.2 -> a₁.1 = a₂.1 := by
   rintro ⟨p₁, c₁⟩ ⟨p₂, c₂⟩ ⟨hx₁, j₁, hj₁⟩ ⟨hx₂, j₂, hj₂⟩ hc
   by_contra hp
   exact hI _ hj₁ _ hj₂
     (g.qdy H π hp hx₁ hx₂ hc rfl rfl j₁ j₂)
 by_cases hmulti : ∃ a₁ a₂ : Fin g.t × Fin g.b, active a₁ ∧ active a₂ ∧ a₁.2 ≠ a₂.2
 · obtain ⟨p₀, hp₀⟩ := qcs Prod.fst Prod.snd active hlock hmulti
   obtain ⟨a₁, _, ha₁, _, _⟩ := hmulti
   have hp₀x : g.isBlock p₀ x := by
     have : a₁.1 = p₀ := hp₀ a₁ ha₁
     exact this ▸ ha₁.1
   let Iloc : Finset (qi g.b lc gc) :=
     Finset.univ.filter fun w =>
       (∃ c i, w = Sum.inr ⟨c, i⟩) ∧ g.qm p₀ x (π p₀ x) w ∈ I
   have hIloc_indep : Indep H Iloc := by
     intro w₁ hw₁ w₂ hw₂ hadj
     have h1 := (Finset.mem_filter.mp hw₁).2.2
     have h2 := (Finset.mem_filter.mp hw₂).2.2
     exact hI _ h1 _ h2 ((g.qda hH π hp₀x w₁ w₂).mpr hadj)
   have hIloc_guard : ∀ w ∈ Iloc, ∃ c i, w = Sum.inr ⟨c, i⟩ :=
     fun w hw => (Finset.mem_filter.mp hw).2.1
   let f : Fin g.b × Fin lc -> Fin g.b × Fin lc := fun ci =>
     (ci.1, ((π p₀ x).leaf ci.1).symm ci.2)
   have hf_inj : Function.Injective f := by
     rintro ⟨c₁, i₁⟩ ⟨c₂, i₂⟩ heq
     simp only [f, Prod.mk.injEq] at heq
     rcases heq with ⟨rfl, hi⟩
     exact Prod.ext rfl (((π p₀ x).leaf c₁).symm.injective hi)
   have hcard_le : (g.qab H π I x).card <=
       (Finset.univ.filter fun ci : Fin g.b × Fin lc => ∃ u ∈ Iloc, H.Adj (Sum.inl ci) u).card := by
     refine Finset.card_le_card_of_injOn f (fun ci hci => ?_) (fun a _ b _ h => hf_inj h)
     rcases ci with ⟨c, i⟩
     rw [Finset.mem_coe, qab, Finset.mem_filter] at hci
     obtain ⟨u, huI, hadj⟩ := hci.2
     cases u with
     | leaf _ _ _ => exact (hIg _ huI trivial).elim
     | guard c' y k j =>
       obtain ⟨rfl, p, hpx, haddr, hadjH⟩ :=
         (g.qa7 hH π x c i c' y k j).mp hadj
       have hy : g.guardPt p x c = y := congrArg (fun a => a.2.1) haddr
       have hk : g.binFin p x = k := congrArg (fun a => a.2.2) haddr
       subst hy; subst hk
       have hact : active (p, c) := ⟨hpx, j, huI⟩
       have hpp₀ : p = p₀ := hp₀ (p, c) hact
       subst hpp₀
       refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
         Sum.inr ⟨c, ((π p x).guard c).symm j⟩, ?_, hadjH⟩)
       refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨c, _, rfl⟩, ?_⟩
       simpa [qm] using huI
   exact (Nat.cast_le.mpr hcard_le).trans ((hcov Iloc hIloc_indep hIloc_guard).trans (le_max_right _ _))
 · push Not at hmulti
   by_cases hsome : ∃ a₀ : Fin g.t × Fin g.b, active a₀
   · obtain ⟨⟨p₀, c₀⟩, ha₀⟩ := hsome
     have hsub : g.qab H π I x ⊆
         (Finset.univ : Finset (Fin lc)).image (fun i => (c₀, i)) := by
       rintro ⟨c, i⟩ hci
       rw [qab, Finset.mem_filter] at hci
       obtain ⟨u, huI, hadj⟩ := hci.2
       cases u with
       | leaf _ _ _ => exact (hIg _ huI trivial).elim
       | guard c' y k j =>
         obtain ⟨rfl, p, hpx, haddr, _⟩ :=
           (g.qa7 hH π x c i c' y k j).mp hadj
         have hy : g.guardPt p x c = y := congrArg (fun a => a.2.1) haddr
         have hk : g.binFin p x = k := congrArg (fun a => a.2.2) haddr
         subst hy; subst hk
         have hcc₀ : c = c₀ := hmulti (p, c) (p₀, c₀) ⟨hpx, j, huI⟩ ha₀
         subst hcc₀
         exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
     have hcard_le : (g.qab H π I x).card <= lc := by
       calc (g.qab H π I x).card
           <= ((Finset.univ : Finset (Fin lc)).image (fun i => (c₀, i))).card :=
             Finset.card_le_card hsub
         _ <= (Finset.univ : Finset (Fin lc)).card := Finset.card_image_le
         _ = lc := Fintype.card_fin lc
     exact (Nat.cast_le.mpr hcard_le).trans (le_max_left _ _)
   · push Not at hsome
     have hemp : g.qab H π I x = ∅ := by
       rw [Finset.eq_empty_iff_forall_notMem]
       rintro ⟨c, i⟩ hci
       rw [qab, Finset.mem_filter] at hci
       obtain ⟨u, huI, hadj⟩ := hci.2
       cases u with
       | leaf _ _ _ => exact hIg _ huI trivial
       | guard c' y k j =>
         obtain ⟨rfl, p, hpx, haddr, _⟩ :=
           (g.qa7 hH π x c i c' y k j).mp hadj
         have hy : g.guardPt p x c = y := congrArg (fun a => a.2.1) haddr
         have hk : g.binFin p x = k := congrArg (fun a => a.2.2) haddr
         subst hy; subst hk
         exact hsome (p, c) ⟨hpx, j, huI⟩
     rw [hemp, Finset.card_empty, Nat.cast_zero]
     exact le_trans (Nat.cast_nonneg lc) (le_max_left _ _)

end qg

theorem qes {b n lc : ℕ} {gc : Fin b -> ℕ}
   (F : q9 b n) (hV : F.Valid)
   (hlc : ∀ j, (F.qae j).card = lc)
   (hgc : ∀ j, (F.qac j).card = gc j)
   {r : ℝ} (hcov : F.qbx r) :
   ∃ (H : SimpleGraph (qi b lc gc)),
     qu H ∧
     qcj H r ∧
     (∀ p : ℝ, qb p (Hits H) = qbr F.graph p) := by
 let eL : ∀ j : Fin b, Fin lc ≃ {v : Fin n // v ∈ F.qae j} := fun j =>
   Fintype.equivOfCardEq (by simp [hlc j])
 let eG : ∀ j : Fin b, Fin (gc j) ≃ {v : Fin n // v ∈ F.qac j} := fun j =>
   Fintype.equivOfCardEq (by simp [hgc j])
 let e : qi b lc gc ≃ Fin n :=
   { toFun
       | Sum.inl (c, i) => (eL c i).1
       | Sum.inr ⟨c, i⟩ => (eG c i).1
     invFun := fun v =>
       if hv : v ∈ F.leaves then
         Sum.inl (F.color v, (eL (F.color v)).symm ⟨v, Finset.mem_filter.mpr ⟨hv, rfl⟩⟩)
       else
         Sum.inr ⟨F.color v, (eG (F.color v)).symm ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, rfl⟩⟩⟩
     left_inv := by
       rintro (⟨c, i⟩ | ⟨c, i⟩)
       · have hm := Finset.mem_filter.mp (eL c i).2
         have hv : (eL c i).1 ∈ F.leaves := hm.1
         have hc : F.color (eL c i).1 = c := hm.2
         simp only [hv, ↓reduceDIte]
         have auxL : ∀ (c' : Fin b) (_ : c' = c) (hp : (eL c i).1 ∈ F.qae c'),
             (c', (eL c').symm ⟨(eL c i).1, hp⟩) = (c, i) := by
           rintro _ rfl hp; simp
         exact congrArg Sum.inl (auxL _ hc _)
       · have hm := Finset.mem_filter.mp (eG c i).2
         have hv : (eG c i).1 ∉ F.leaves := hm.2.1
         have hc : F.color (eG c i).1 = c := hm.2.2
         simp only [hv, ↓reduceDIte]
         have auxG : ∀ (c' : Fin b) (_ : c' = c) (hp : (eG c i).1 ∈ F.qac c'),
             (⟨c', (eG c').symm ⟨(eG c i).1, hp⟩⟩ : Σ j, Fin (gc j)) = ⟨c, i⟩ := by
           rintro _ rfl hp; simp
         exact congrArg Sum.inr (auxG _ hc _)
     right_inv := fun v => by
       by_cases hv : v ∈ F.leaves <;> simp [hv] }
 let H : SimpleGraph (qi b lc gc) :=
   { Adj := fun u v => F.graph.Adj (e u) (e v)
     symm := ⟨fun _ _ h => h.symm⟩
     loopless := ⟨fun u h => F.graph.loopless.irrefl (e u) h⟩ }
 refine ⟨H, ?_, ?_, ?_⟩
 · refine ⟨?_, ?_, ?_⟩
   · intro c₁ i₁ c₂ i₂ hadj
     exact hV.1 _ (Finset.mem_filter.mp (eL c₁ i₁).2).1
       _ (Finset.mem_filter.mp (eL c₂ i₂).2).1 hadj
   · intro c i₁ i₂ hadj
     exact hV.2.1 c _ (eG c i₁).2 _ (eG c i₂).2 hadj
   · intro c₁ i₁ c₂ i₂ hadj
     have h1 := Finset.mem_filter.mp (eL c₁ i₁).2
     have h2 := Finset.mem_filter.mp (eG c₂ i₂).2
     exact (h1.2.symm.trans (hV.2.2 _ _ h2.2.1 h1.1 hadj.symm).symm).trans h2.2.2
 · intro I hI hIg
   let I' : Finset (Fin n) := I.map e.toEmbedding
   have hI'_indep : Indep F.graph I' := by
     intro x hx y hy
     obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
     obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
     exact hI u hu v hv
   have hI'_guard : ∀ x ∈ I', x ∉ F.leaves := by
     intro x hx
     obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
     obtain ⟨c, i, rfl⟩ := hIg u hu
     exact (Finset.mem_filter.mp (eG c i).2).2.1
   have hcard : (Finset.univ.filter fun ci : Fin b × Fin lc =>
       ∃ u ∈ I, H.Adj (Sum.inl ci) u).card <= (F.qep I').card := by
     refine Finset.card_le_card_of_injOn (fun ci => e (Sum.inl ci)) (fun ci hci => ?_)
       (fun a _ b _ h => by
         have := e.injective h
         exact Sum.inl.inj this)
     rw [Finset.mem_coe, Finset.mem_filter] at hci
     obtain ⟨u, huI, hadj⟩ := hci.2
     exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
       ⟨(Finset.mem_filter.mp (eL ci.1 ci.2).2).1, e u, Finset.mem_map_of_mem _ huI, hadj.symm⟩)
   exact (Nat.cast_le.mpr hcard).trans (hcov I' hI'_indep hI'_guard)
 · intro p
   rw [qbh]
   unfold qb
   refine Finset.sum_equiv (Equiv.finsetCongr e) (fun _ => by simp) (fun T _ => ?_)
   have hcard_T : (Equiv.finsetCongr e T).card = T.card := Finset.card_map _
   have hcard_X : Fintype.card (qi b lc gc) = Fintype.card (Fin n) := Fintype.card_congr e
   have hw : qc p T = qc p (Equiv.finsetCongr e T) := by
     rw [qy, qy, hcard_T, hcard_X]
   have hhits : Hits H T ↔ Hits F.graph (Equiv.finsetCongr e T) := by
     constructor
     · intro hT S' hS'
       let S : Finset (qi b lc gc) := S'.map e.symm.toEmbedding
       have hS : MIS H S := by
         refine (qb3 H e F.graph (fun _ _ => Iff.rfl) S).mpr ?_
         convert hS' using 1
         ext x; simp [S]
       obtain ⟨u, huS, huT⟩ := hT S hS
       obtain ⟨x, hxS', hux⟩ := Finset.mem_map.mp huS
       have hxe : e u = x := by rw [<- hux]; simp
       exact ⟨x, hxS', hxe ▸ Finset.mem_map_of_mem e.toEmbedding huT⟩
     · intro hT S hS
       have hS' : MIS F.graph (S.map e.toEmbedding) :=
         (qb3 H e F.graph (fun _ _ => Iff.rfl) S).mp hS
       obtain ⟨x, hxS', hxT⟩ := hT _ hS'
       obtain ⟨u, huS, rfl⟩ := Finset.mem_map.mp hxS'
       obtain ⟨v, hvT, huv⟩ := Finset.mem_map.mp hxT
       exact ⟨u, huS, e.injective huv ▸ hvT⟩
   by_cases h : Hits H T
   · rw [qad h, qad (hhits.mp h), hw]
   · rw [q8 h, q8 (mt hhits.mpr h)]

end JSP496

end

section

namespace JSP496

open scoped BigOperators
open OAI.LeanBlast.SecondKahnKalai
open qg (qi qu ql)

open scoped Classical

noncomputable section

structure qa5 (g : qg) where
 pt : Fin g.t -> Fin g.qa -> g.Pt
 isBlock : ∀ p j, g.isBlock p (pt p j)
 inj : ∀ p j₁ j₂, pt p j₁ = pt p j₂ -> j₁ = j₂
 surj : ∀ p x, g.isBlock p x -> ∃ j, pt p j = x

theorem qh4 (g : qg) : Nonempty (qa5 g) := by
 have hex : ∀ p : Fin g.t, ∃ e : Fin g.qa ≃ {x : g.Pt // g.isBlock p x}, True := by
   intro p
   refine ⟨Fintype.equivOfCardEq ?_, trivial⟩
   rw [Fintype.card_fin, <- g.qby p, Fintype.card_subtype]
   rfl
 choose e _ using hex
 refine ⟨⟨fun p j => (e p j).1, fun p j => (e p j).2, ?_, ?_⟩⟩
 · intro p j₁ j₂ h
   exact (e p).injective (Subtype.ext h)
 · intro p x hx
   exact ⟨(e p).symm ⟨x, hx⟩, congrArg Subtype.val ((e p).apply_symm_apply ⟨x, hx⟩)⟩

inductive qbz (t a w : ℕ) where
 | priv (p : Fin t) (j : Fin a) (copy : Fin w)
 | sel (p : Fin t) (idx : Fin a) (copy : Fin w)
 deriving DecidableEq

def qgf (t a w : ℕ) :
   qbz t a w ≃ (Fin t × Fin a × Fin w) ⊕ (Fin t × Fin a × Fin w) where
 toFun
   | .priv p j k => Sum.inl (p, j, k)
   | .sel p i k => Sum.inr (p, i, k)
 invFun
   | Sum.inl (p, j, k) => .priv p j k
   | Sum.inr (p, i, k) => .sel p i k
 left_inv nm := by cases nm <;> rfl
 right_inv x := by rcases x with ⟨p, j, k⟩ | ⟨p, i, k⟩ <;> rfl

instance instFintypeInnerName (t a w : ℕ) : Fintype (qbz t a w) :=
 Fintype.ofEquiv _ (qgf t a w).symm

theorem qi5 (t a w : ℕ) :
   Fintype.card (qbz t a w) = 2 * t * a * w := by
 rw [Fintype.card_congr (qgf t a w)]
 simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
 ring

abbrev qe (g : qg) (m gsz w : ℕ) :=
 g.qh m (fun _ => gsz) ⊕ (qbz g.t g.qa w × Fin g.b)

def qe.isLeaf {g : qg} {m gsz w : ℕ} : qe g m gsz w -> Prop
 | Sum.inl (.leaf _ _ _) => True
 | _ => False

def qe.color {g : qg} {m gsz w : ℕ} : qe g m gsz w -> Fin g.b
 | Sum.inl (.leaf _ c _) => c
 | Sum.inl (.guard c _ _ _) => c
 | Sum.inr (_, c) => c

def qfr {t a w : ℕ} (Hidx : SimpleGraph (Fin a)) :
   qbz t a w -> qbz t a w -> Prop
 | .priv p₁ j₁ k₁, .priv p₂ j₂ k₂ =>
     p₁ ≠ p₂ ∨ (j₁ = j₂ ∧ k₁ ≠ k₂) ∨ Hidx.Adj j₁ j₂
 | .sel p₁ i₁ k₁, .sel p₂ i₂ k₂ =>
     (p₁, i₁, k₁) ≠ (p₂, i₂, k₂)
 | .sel p₁ _ _, .priv p₂ _ _ => p₁ ≠ p₂
 | .priv p₁ _ _, .sel p₂ _ _ => p₁ ≠ p₂

theorem qhz {t a w : ℕ} {Hidx : SimpleGraph (Fin a)}
   {n₁ n₂ : qbz t a w} (h : qfr Hidx n₁ n₂) : qfr Hidx n₂ n₁ := by
 cases n₁ <;> cases n₂
 · rcases h with hp | ⟨hj, hk⟩ | ha
   · exact Or.inl hp.symm
   · exact Or.inr (Or.inl ⟨hj.symm, hk.symm⟩)
   · exact Or.inr (Or.inr ha.symm)
 · exact h.symm
 · exact h.symm
 · exact h.symm

def qdw {g : qg} {m gsz w : ℕ}
   (idx : qa5 g) (Hidx : SimpleGraph (Fin g.qa))
   (v : g.qh m (fun _ => gsz)) : qbz g.t g.qa w -> Prop
 | .priv p j _ => ∃ j' : Fin g.qa, Hidx.Adj j j' ∧ g.inBlock p (idx.pt p j') v
 | .sel p _ _ => ¬ g.qa4 p v

def qfo {g : qg} {m gsz w : ℕ}
   (idx : qa5 g) (Hidx : SimpleGraph (Fin g.qa))
   (v : g.qh m (fun _ => gsz)) (nc : qbz g.t g.qa w × Fin g.b) : Prop :=
 match v with
 | .leaf _ c _ => c = nc.2 ∧ qdw idx Hidx v nc.1
 | .guard c _ _ _ => c ≠ nc.2 ∧ qdw idx Hidx v nc.1

def qas {g : qg} {m gsz w : ℕ}
   (F : SimpleGraph (qi g.b m (fun _ => gsz)))
   (π : Fin g.t -> g.Pt -> ql g.b m (fun _ => gsz))
   (idx : qa5 g) (Hidx : SimpleGraph (Fin g.qa)) :
   SimpleGraph (qe g m gsz w) where
 Adj u v := match u, v with
   | Sum.inl a, Sum.inl b => (g.qa0 F π).Adj a b
   | Sum.inl a, Sum.inr b => qfo idx Hidx a b
   | Sum.inr a, Sum.inl b => qfo idx Hidx b a
   | Sum.inr (n₁, c₁), Sum.inr (n₂, c₂) => c₁ ≠ c₂ ∧ qfr Hidx n₁ n₂
 symm := ⟨by
   rintro (a | ⟨n₁, c₁⟩) (b | ⟨n₂, c₂⟩) h
   · exact h.symm
   · exact h
   · exact h
   · exact ⟨h.1.symm, qhz h.2⟩⟩
 loopless := ⟨by
   rintro (a | ⟨n, c⟩) h
   · exact (g.qa0 F π).loopless.irrefl a h
   · exact h.1 rfl⟩

theorem qfx {g : qg} {m gsz w : ℕ}
   {F : SimpleGraph (qi g.b m (fun _ => gsz))} (hF : qu F)
   (π : Fin g.t -> g.Pt -> ql g.b m (fun _ => gsz))
   (idx : qa5 g) (Hidx : SimpleGraph (Fin g.qa))
   {rcov : ℝ}
   (hcov : ∀ I : Finset (qe g m gsz w), Indep (qas F π idx Hidx) I ->
     (∀ u ∈ I, ¬ u.isLeaf) ->
     ((Finset.univ.filter fun u : qe g m gsz w =>
         u.isLeaf ∧ ∃ v ∈ I, (qas F π idx Hidx).Adj v u).card : ℝ) <= rcov) :
   let N : ℕ := Fintype.card (qe g m gsz w)
   ∃ LG : q9 g.b N,
     LG.Valid ∧
     LG.leaves.card = g.b * (m * g.M) ∧
     (∀ j, (LG.qae j).card = m * g.M ∧
       (LG.qac j).card = g.L * g.M * gsz + 2 * g.t * g.qa * w) ∧
     LG.qbx rcov ∧
     (∀ p : ℝ, qbr LG.graph p = qb p (Hits (qas (w := w) F π idx Hidx))) := by
 intro N
 let e : qe g m gsz w ≃ Fin N := Fintype.equivFin (qe g m gsz w)
 let G : SimpleGraph (qe g m gsz w) := qas (w := w) F π idx Hidx
 let LG : q9 g.b N :=
   { graph :=
       { Adj := fun u v => G.Adj (e.symm u) (e.symm v)
         symm := ⟨fun _ _ h => h.symm⟩
         loopless := ⟨fun u h => G.loopless.irrefl (e.symm u) h⟩ }
     leaves := Finset.univ.filter fun u => (e.symm u).isLeaf
     color := fun u => (e.symm u).color }
 have hmem_leaf : ∀ u : Fin N, u ∈ LG.leaves ↔ (e.symm u).isLeaf := fun u => by
   simp [LG]
 have hval : LG.Valid := by
   refine ⟨?_, ?_, ?_⟩
   · intro u hu v hv hadj
     have hul := (hmem_leaf u).mp hu
     have hvl := (hmem_leaf v).mp hv
     cases hu' : e.symm u with
     | inr _ => rw [hu'] at hul; exact hul
     | inl a =>
       cases a with
       | guard _ _ _ _ => rw [hu'] at hul; exact hul
       | leaf x₁ c₁ i₁ =>
         cases hv' : e.symm v with
         | inr _ => rw [hv'] at hvl; exact hvl
         | inl b =>
           cases b with
           | guard _ _ _ _ => rw [hv'] at hvl; exact hvl
           | leaf x₂ c₂ i₂ =>
             exact g.qdr hF π x₁ x₂ c₁ c₂ i₁ i₂
               (by simpa [LG, G, qas, hu', hv'] using hadj)
   · intro j u hu v hv hadj
     rcases Finset.mem_filter.mp hu with ⟨_, hunl, huc⟩
     rcases Finset.mem_filter.mp hv with ⟨_, hvnl, hvc⟩
     rw [hmem_leaf] at hunl hvnl
     cases hu' : e.symm u with
     | inl a =>
       cases a with
       | leaf _ _ _ => exact hunl (by simp [hu', qe.isLeaf])
       | guard c₁ y₁ k₁ i₁ =>
         have ec₁ : c₁ = j := by simpa [LG, hu', qe.color] using huc
         cases hv' : e.symm v with
         | inl b =>
           cases b with
           | leaf _ _ _ => exact hvnl (by simp [hv', qe.isLeaf])
           | guard c₂ y₂ k₂ i₂ =>
             have ec₂ : c₂ = j := by simpa [LG, hv', qe.color] using hvc
             have hfg : (g.qa0 F π).Adj (.guard c₁ y₁ k₁ i₁) (.guard c₂ y₂ k₂ i₂) := by
               simpa [LG, G, qas, hu', hv'] using hadj
             rw [ec₁, ec₂] at hfg
             exact g.qct hF π j y₁ y₂ k₁ k₂ i₁ i₂ hfg
         | inr nb =>
           have ec₂ : nb.2 = j := by simpa [LG, hv', qe.color] using hvc
           dsimp only [LG, G] at hadj; rw [hu', hv'] at hadj; exact hadj.1 (ec₁.trans ec₂.symm)
     | inr na =>
       have ec₁ : na.2 = j := by simpa [LG, hu', qe.color] using huc
       cases hv' : e.symm v with
       | inl b =>
         cases b with
         | leaf _ _ _ => exact hvnl (by simp [hv', qe.isLeaf])
         | guard c₂ y₂ k₂ i₂ =>
           have ec₂ : c₂ = j := by simpa [LG, hv', qe.color] using hvc
           dsimp only [LG, G] at hadj; rw [hu', hv'] at hadj; exact hadj.1 (ec₂.trans ec₁.symm)
       | inr nb =>
         have ec₂ : nb.2 = j := by simpa [LG, hv', qe.color] using hvc
         dsimp only [LG, G] at hadj; rw [hu', hv'] at hadj; exact hadj.1 (ec₁.trans ec₂.symm)
   · intro u v hunl hvl hadj
     rw [hmem_leaf] at hunl hvl
     cases hv' : e.symm v with
     | inr _ => rw [hv'] at hvl; exact hvl.elim
     | inl b =>
       cases b with
       | guard _ _ _ _ => rw [hv'] at hvl; exact hvl.elim
       | leaf x₂ c₂ i₂ =>
         cases hu' : e.symm u with
         | inl a =>
           cases a with
           | leaf _ _ _ => exact (hunl (by simp [hu', qe.isLeaf])).elim
           | guard c₁ y₁ k₁ i₁ =>
             have hfg : (g.qa0 F π).Adj (.leaf x₂ c₂ i₂) (.guard c₁ y₁ k₁ i₁) :=
               (by simpa [LG, G, qas, hu', hv'] using hadj :
                 (g.qa0 F π).Adj _ _).symm
             simpa [LG, hu', hv', qe.color] using
               (g.qdz hF π hfg).symm
         | inr na =>
           dsimp only [LG, G] at hadj; rw [hu', hv'] at hadj; simpa [LG, hu', hv', qe.color] using hadj.1.symm
 have hlc : ∀ j : Fin g.b, (LG.qae j).card = m * g.M := by
   intro j
   rw [show m * g.M = (Finset.univ : Finset (g.Pt × Fin m)).card by
     simp [Fintype.card_prod, g.card_Pt, mul_comm]]
   refine (Finset.card_bij (fun xi _ => e (Sum.inl (.leaf xi.1 j xi.2))) ?_ ?_ ?_).symm
   · intro xi _
     exact Finset.mem_filter.mpr ⟨(hmem_leaf _).mpr (by simp [qe.isLeaf]),
       by simp [LG, qe.color]⟩
   · intro xi₁ _ xi₂ _ h
     have h' := e.injective h
     injection h' with h''
     injection h'' with hx _ hi
     exact Prod.ext hx hi
   · intro u hu
     have hc : (e.symm u).color = j := (Finset.mem_filter.mp hu).2
     have hl : (e.symm u).isLeaf := (hmem_leaf u).mp (Finset.mem_filter.mp hu).1
     cases h : e.symm u with
     | inl a =>
       cases a with
       | leaf x c i =>
         have hcj : c = j := by simpa [h, qe.color] using hc
         refine ⟨(x, i), Finset.mem_univ _, ?_⟩
         rw [<- hcj, <- h]; exact e.apply_symm_apply u
       | guard _ _ _ _ => rw [h] at hl; exact hl.elim
     | inr _ => rw [h] at hl; exact hl.elim
 have hleaves_card : LG.leaves.card = g.b * (m * g.M) := by
   have hpart : LG.leaves = Finset.univ.biUnion LG.qae := by
     ext u
     simp [q9.qae]
   have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin g.b)) LG.qae := by
     intro j₁ _ j₂ _ hne
     change Disjoint _ _
     rw [Finset.disjoint_left]
     intro u h₁ h₂
     exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
   rw [hpart, Finset.card_biUnion hdisj, Finset.sum_congr rfl fun j _ => hlc j,
     Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
 have hgc : ∀ j : Fin g.b,
     (LG.qac j).card = g.L * g.M * gsz + 2 * g.t * g.qa * w := by
   intro j
   rw [show g.L * g.M * gsz + 2 * g.t * g.qa * w =
       (Finset.univ : Finset ((g.Pt × Fin g.L × Fin gsz) ⊕ qbz g.t g.qa w)).card by
     simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, g.card_Pt,
       Fintype.card_fin, qi5]
     ring]
   let f : (g.Pt × Fin g.L × Fin gsz) ⊕ qbz g.t g.qa w -> Fin N :=
     fun x => match x with
       | Sum.inl (y, k, i) => e (Sum.inl (.guard j y k i))
       | Sum.inr nm => e (Sum.inr (nm, j))
   refine (Finset.card_bij (fun x _ => f x) ?_ ?_ ?_).symm
   · rintro (⟨y, k, i⟩ | nm) _
     · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, by simp [f, LG, qe.color]⟩
       intro hl; exact (by simpa [f, qe.isLeaf] using (hmem_leaf _).mp hl : False)
     · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, by simp [f, LG, qe.color]⟩
       intro hl; exact (by simpa [f, qe.isLeaf] using (hmem_leaf _).mp hl : False)
   · rintro (⟨y₁, k₁, i₁⟩ | nm₁) _ (⟨y₂, k₂, i₂⟩ | nm₂) _ h
     · have h' := e.injective h; injection h' with h''; injection h'' with _ hy hk hi
       subst hy; subst hk; subst hi; rfl
     · exact nomatch e.injective h
     · exact nomatch e.injective h
     · have h' := e.injective h; injection h' with h''; injection h'' with hnm _; subst hnm; rfl
   · intro u hu
     rcases Finset.mem_filter.mp hu with ⟨_, hunl, huc⟩
     cases h : e.symm u with
     | inl a =>
       cases a with
       | guard c y k i =>
         have hcj : c = j := by simpa [LG, h, qe.color] using huc
         refine ⟨Sum.inl (y, k, i), Finset.mem_univ _, ?_⟩
         dsimp only [f]; rw [<- hcj, <- h]; exact e.apply_symm_apply u
       | leaf _ _ _ => exact (hunl ((hmem_leaf u).mpr (by simp [h, qe.isLeaf]))).elim
     | inr nc =>
       rcases nc with ⟨nm, c⟩
       have hcj : c = j := by simpa [LG, h, qe.color] using huc
       refine ⟨Sum.inr nm, Finset.mem_univ _, ?_⟩
       dsimp only [f]; rw [<- hcj, <- h]; exact e.apply_symm_apply u
 refine ⟨LG, hval, hleaves_card, fun j => ⟨hlc j, hgc j⟩, ?_, ?_⟩
 · intro I hI hIg
   let I' : Finset (qe g m gsz w) := I.map e.symm.toEmbedding
   have hI'_ind : Indep G I' := by
     intro x hx y hy
     obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
     obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
     exact hI u hu v hv
   have hI'_nl : ∀ x ∈ I', ¬ x.isLeaf := by
     intro x hx
     obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
     exact fun hl => hIg u hu ((hmem_leaf u).mpr hl)
   have hle : (LG.qep I).card <=
       (Finset.univ.filter fun u : qe g m gsz w =>
         u.isLeaf ∧ ∃ v ∈ I', G.Adj v u).card := by
     refine Finset.card_le_card_of_injOn (fun u => e.symm u) (fun u hu => ?_)
       (fun a _ b _ h => e.symm.injective h)
     rw [Finset.mem_coe, q9.qep, Finset.mem_filter] at hu
     obtain ⟨hul, v, hvI, hadj⟩ := hu
     exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
       ⟨Finset.mem_univ _, (hmem_leaf u).mp hul, e.symm v, Finset.mem_map_of_mem _ hvI, hadj⟩)
   exact (Nat.cast_le.mpr hle).trans (hcov I' hI'_ind hI'_nl)
 · intro p
   rw [qbh]
   unfold qb
   refine Finset.sum_equiv (Equiv.finsetCongr e.symm) (fun _ => by simp) (fun T _ => ?_)
   have hcard_T : (Equiv.finsetCongr e.symm T).card = T.card := Finset.card_map _
   have hcard_X : Fintype.card (Fin N) = Fintype.card (qe g m gsz w) :=
     Fintype.card_congr e.symm
   have hw : qc p T = qc p (Equiv.finsetCongr e.symm T) := by
     rw [qy, qy, hcard_T, hcard_X]
   have hhits : Hits LG.graph T ↔ Hits G (Equiv.finsetCongr e.symm T) := by
     constructor
     · intro hT S' hS'
       let S : Finset (Fin N) := S'.map e.toEmbedding
       have hS : MIS LG.graph S := by
         refine (qb3 LG.graph e.symm G (fun _ _ => Iff.rfl) S).mpr ?_
         convert hS' using 1
         ext x; simp [S]
       obtain ⟨u, huS, huT⟩ := hT S hS
       obtain ⟨x, hxS', rfl⟩ := Finset.mem_map.mp huS
       refine ⟨x, hxS', ?_⟩
       simpa using Finset.mem_map_of_mem e.symm.toEmbedding huT
     · intro hT S hS
       have hS' : MIS G (S.map e.symm.toEmbedding) :=
         (qb3 LG.graph e.symm G (fun _ _ => Iff.rfl) S).mp hS
       obtain ⟨x, hxS', hxT⟩ := hT _ hS'
       obtain ⟨u, huS, rfl⟩ := Finset.mem_map.mp hxS'
       exact ⟨u, huS, by
         obtain ⟨v, hvT, huv⟩ := Finset.mem_map.mp hxT
         exact e.symm.injective huv ▸ hvT⟩
   by_cases h : Hits LG.graph T
   · rw [qad h, qad (hhits.mp h), hw]
   · rw [q8 h, q8 (mt hhits.mpr h)]

end

end JSP496

end

section

namespace JSP496

open scoped BigOperators
open qg (qi qu ql)

open scoped Classical

noncomputable section

private theorem qex {n : ℕ} (hn : 2 <= n) (c : Fin n) : ∃ c' : Fin n, c' ≠ c := by
 by_cases h0 : c.val = 0
 · refine ⟨⟨1, by omega⟩, fun h => ?_⟩
   have := congrArg Fin.val h; dsimp at this; omega
 · refine ⟨⟨0, by omega⟩, fun h => ?_⟩
   have := congrArg Fin.val h; dsimp at this; omega

private theorem qd2 (g : qg) (p : Fin g.t) :
   ((Finset.univ \ g.blocks p).card : ℝ) <= 4 * (g.M : ℝ) / (g.b : ℝ) := by
 have hsub : g.blocks p ⊆ Finset.univ := Finset.subset_univ _
 rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, g.card_Pt]
 have hle : (g.blocks p).card <= g.M := by simpa [g.card_Pt] using Finset.card_le_univ (g.blocks p)
 rw [Nat.cast_sub hle]
 have hge := g.qee p
 linarith [show (1 - 4 / (g.b : ℝ)) * (g.M : ℝ) = (g.M : ℝ) - 4 * (g.M : ℝ) / (g.b : ℝ) by ring]

theorem qgj {g : qg} {m gsz w : ℕ}
   {F : SimpleGraph (qi g.b m (fun _ => gsz))} (hF : qu F)
   (hFcov : qcj F (2 * (m : ℝ)))
   (π : Fin g.t -> g.Pt -> ql g.b m (fun _ => gsz))
   (idx : qa5 g) (Hidx : SimpleGraph (Fin g.qa))
   (P : Finset (Fin g.qa))
   (hPcard : (1 - 2 / (g.b : ℝ)) * (g.qa : ℝ) <= (P.card : ℝ))
   (hPclique : ∀ v ∈ P, ∀ x y, x ≠ y -> Hidx.Adj v x -> Hidx.Adj v y -> Hidx.Adj x y)
   (hPcov : ∀ J : Finset (Fin g.qa), Indep Hidx J ->
     ((P.filter fun v => ∃ u ∈ J, Hidx.Adj u v).card : ℝ) <=
       2 * (g.qa : ℝ) / (g.b : ℝ))
   (I : Finset (qe g m gsz w)) (hI : Indep (qas F π idx Hidx) I)
   (hInl : ∀ u ∈ I, ¬ u.isLeaf) :
   ((Finset.univ.filter fun u : qe g m gsz w =>
       u.isLeaf ∧ ∃ v ∈ I, (qas F π idx Hidx).Adj v u).card : ℝ) <=
     16 * (m : ℝ) * (g.M : ℝ) := by
 have hb4 : 4 <= g.b := g.hb
 have hb_pos : (0 : ℝ) < (g.b : ℝ) := by exact_mod_cast (by omega : 0 < g.b)
 have hm_nn : 0 <= (m : ℝ) := Nat.cast_nonneg m
 let G : SimpleGraph (qe g m gsz w) := qas (w := w) F π idx Hidx

 let I_grid : Finset (g.qh m (fun _ => gsz)) :=
   Finset.univ.filter fun v => Sum.inl v ∈ I
 have hIg_ind : Indep (g.qa0 F π) I_grid := fun u hu v hv huv =>
   hI _ (Finset.mem_filter.mp hu).2 _ (Finset.mem_filter.mp hv).2 huv
 have hIg_nl : ∀ v ∈ I_grid, ¬ v.isLeaf := fun v hv hl => by
   cases v with
   | leaf _ _ _ => exact hInl _ (Finset.mem_filter.mp hv).2 trivial
   | guard _ _ _ _ => exact hl
 let I_sel : Finset ((Fin g.t × Fin g.qa × Fin w) × Fin g.b) :=
   Finset.univ.filter fun z => Sum.inr (.sel z.1.1 z.1.2.1 z.1.2.2, z.2) ∈ I
 let I_priv : Finset ((Fin g.t × Fin g.qa × Fin w) × Fin g.b) :=
   Finset.univ.filter fun z => Sum.inr (.priv z.1.1 z.1.2.1 z.1.2.2, z.2) ∈ I

 have hsel' : ∃ badSel : Finset g.Pt,
     (badSel.card : ℝ) <= 4 * (g.M : ℝ) / (g.b : ℝ) ∧
     ∀ x : g.Pt, x ∉ badSel -> ∃ c : Fin g.b,
       ∀ z ∈ I_sel, ¬ g.isBlock z.1.1 x -> z.2 = c := by
   by_cases hms : ∃ z₁ z₂, z₁ ∈ I_sel ∧ z₂ ∈ I_sel ∧ z₁.2 ≠ z₂.2
   · obtain ⟨nm₀, hnm₀⟩ := qcs Prod.fst Prod.snd (fun z => z ∈ I_sel)
       (fun a b ha hb hc => by
         by_contra hne
         exact hI _ (Finset.mem_filter.mp ha).2 _ (Finset.mem_filter.mp hb).2 ⟨hc, hne⟩)
       hms
     refine ⟨Finset.univ \ g.blocks nm₀.1, qd2 g nm₀.1, fun x hx => ?_⟩
     have hblk : g.isBlock nm₀.1 x := by
       by_contra hnb
       exact hx (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => hnb (Finset.mem_filter.mp hm).2⟩)
     refine ⟨⟨0, by omega⟩, fun z hz hnb => ?_⟩
     have hp : z.1.1 = nm₀.1 := congrArg Prod.fst (hnm₀ z hz)
     exact (hnb (hp.symm ▸ hblk)).elim
   · refine ⟨∅, by simp; positivity, fun x _ => ?_⟩
     by_cases hex : I_sel.Nonempty
     · obtain ⟨z₀, hz₀⟩ := hex
       refine ⟨z₀.2, fun z hz _ => ?_⟩
       by_contra hc
       exact hms ⟨z, z₀, hz, hz₀, hc⟩
     · exact ⟨⟨0, by omega⟩, fun z hz _ => (hex ⟨z, hz⟩).elim⟩
 obtain ⟨badSel, hbadSel_card, hbadSel_prop⟩ := hsel'

 have hpriv : ∃ badPriv : Finset g.Pt,
     (badPriv.card : ℝ) <= 8 * (g.M : ℝ) / (g.b : ℝ) ∧
     ∀ x : g.Pt, x ∉ badPriv -> ∃ c : Fin g.b,
       ∀ z ∈ I_priv, (∃ j' : Fin g.qa, Hidx.Adj z.1.2.1 j' ∧ idx.pt z.1.1 j' = x) ->
         z.2 = c := by
   by_cases hmp : ∃ z₁ z₂, z₁ ∈ I_priv ∧ z₂ ∈ I_priv ∧ z₁.2 ≠ z₂.2
   · obtain ⟨p_r, hp_r⟩ := qcs (fun z => z.1.1) Prod.snd (fun z => z ∈ I_priv)
       (fun a b ha hb hc => by
         by_contra hnp
         exact hI _ (Finset.mem_filter.mp ha).2 _ (Finset.mem_filter.mp hb).2
           ⟨hc, Or.inl hnp⟩)
       hmp
     let multiJK : Finset (Fin g.qa × Fin w) :=
       Finset.univ.filter fun jk =>
         ∃ c₁ c₂ : Fin g.b, ((p_r, jk.1, jk.2), c₁) ∈ I_priv ∧
           ((p_r, jk.1, jk.2), c₂) ∈ I_priv ∧ c₁ ≠ c₂
     let J : Finset (Fin g.qa) := multiJK.image Prod.fst
     have hJ_ind : Indep Hidx J := by
       intro j₁ hj₁ j₂ hj₂ hadj
       obtain ⟨⟨j₁', k₁⟩, hm₁, rfl⟩ := Finset.mem_image.mp hj₁
       obtain ⟨⟨j₂', k₂⟩, hm₂, rfl⟩ := Finset.mem_image.mp hj₂
       obtain ⟨c₁, c₂, h1, h2, hc₁₂⟩ := (Finset.mem_filter.mp hm₁).2
       obtain ⟨c₃, _, h3, _, _⟩ := (Finset.mem_filter.mp hm₂).2
       by_cases he : c₃ = c₁
       · exact hI _ (Finset.mem_filter.mp h2).2 _ (Finset.mem_filter.mp h3).2
           ⟨fun h => hc₁₂ (he ▸ h.symm), Or.inr (Or.inr hadj)⟩
       · exact hI _ (Finset.mem_filter.mp h1).2 _ (Finset.mem_filter.mp h3).2
           ⟨fun h => he h.symm, Or.inr (Or.inr hadj)⟩
     let E₁ : Finset g.Pt := Finset.univ \ g.blocks p_r
     let E₂ : Finset g.Pt := (Finset.univ \ P).image (idx.pt p_r)
     let E₃ : Finset g.Pt := (P.filter fun v => ∃ u ∈ J, Hidx.Adj u v).image (idx.pt p_r)
     have ha_le_M : (g.qa : ℝ) <= (g.M : ℝ) := by
       rw [<- g.qby p_r, <- g.card_Pt]
       exact_mod_cast Finset.card_le_univ (g.blocks p_r)
     have hE₁ : (E₁.card : ℝ) <= 4 * (g.M : ℝ) / (g.b : ℝ) := qd2 g p_r
     have hE₂ : (E₂.card : ℝ) <= 2 * (g.M : ℝ) / (g.b : ℝ) := by
       have h1 : E₂.card <= (Finset.univ \ P).card := Finset.card_image_le
       have h2 : (Finset.univ \ P).card = g.qa - P.card := by
         rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
       have hPl : P.card <= g.qa := by simpa using Finset.card_le_univ P
       have h3 : (E₂.card : ℝ) <= (g.qa : ℝ) - (P.card : ℝ) := by
         have := Nat.cast_le (α := ℝ).mpr (h1.trans_eq h2)
         rwa [Nat.cast_sub hPl] at this
       have h4 : 2 * (g.qa : ℝ) / (g.b : ℝ) <= 2 * (g.M : ℝ) / (g.b : ℝ) :=
         div_le_div_of_nonneg_right (by linarith) hb_pos.le
       linarith [show (1 - 2 / (g.b : ℝ)) * (g.qa : ℝ) = (g.qa : ℝ) - 2 * (g.qa : ℝ) / (g.b : ℝ) by ring]
     have hE₃ : (E₃.card : ℝ) <= 2 * (g.M : ℝ) / (g.b : ℝ) := by
       have h1 : (E₃.card : ℝ) <= ((P.filter fun v => ∃ u ∈ J, Hidx.Adj u v).card : ℝ) :=
         Nat.cast_le.mpr Finset.card_image_le
       have h2 := hPcov J hJ_ind
       have h3 : 2 * (g.qa : ℝ) / (g.b : ℝ) <= 2 * (g.M : ℝ) / (g.b : ℝ) :=
         div_le_div_of_nonneg_right (by linarith) hb_pos.le
       linarith
     refine ⟨E₁ ∪ (E₂ ∪ E₃), ?_, fun x hx => ?_⟩
     · have hu : ((E₁ ∪ (E₂ ∪ E₃)).card : ℝ) <= (E₁.card : ℝ) + (E₂.card : ℝ) + (E₃.card : ℝ) := by
         have : (E₁ ∪ (E₂ ∪ E₃)).card <= E₁.card + (E₂.card + E₃.card) :=
           (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
         have := Nat.cast_le (α := ℝ).mpr this
         push_cast at this; linarith
       linarith [show 4 * (g.M : ℝ) / (g.b : ℝ) + 2 * (g.M : ℝ) / (g.b : ℝ) + 2 * (g.M : ℝ) / (g.b : ℝ) = 8 * (g.M : ℝ) / (g.b : ℝ) by ring]
     · have hx1 : x ∉ E₁ := fun h => hx (Finset.mem_union_left _ h)
       have hx2 : x ∉ E₂ := fun h => hx (Finset.mem_union_right _ (Finset.mem_union_left _ h))
       have hx3 : x ∉ E₃ := fun h => hx (Finset.mem_union_right _ (Finset.mem_union_right _ h))
       have hblk : g.isBlock p_r x := by
         by_contra hnb
         exact hx1 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => hnb (Finset.mem_filter.mp hm).2⟩)
       obtain ⟨v, rfl⟩ := idx.surj p_r x hblk
       have hvP : v ∈ P := by
         by_contra hnv
         exact hx2 (Finset.mem_image.mpr ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnv⟩, rfl⟩)
       have hvJ : ∀ u ∈ J, ¬ Hidx.Adj u v := fun u huJ huv =>
         hx3 (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hvP, u, huJ, huv⟩, rfl⟩)
       let activeX := I_priv.filter fun z =>
         ∃ j' : Fin g.qa, Hidx.Adj z.1.2.1 j' ∧ idx.pt z.1.1 j' = idx.pt p_r v
       by_cases hax : activeX.Nonempty
       · obtain ⟨z₀, hz₀⟩ := hax
         rcases Finset.mem_filter.mp hz₀ with ⟨hz₀I, j₀', hj₀', heq₀⟩
         have hp₀ : z₀.1.1 = p_r := hp_r z₀ hz₀I
         have ej₀ : j₀' = v := idx.inj p_r j₀' v (by simpa [hp₀] using heq₀)
         rw [ej₀] at hj₀'
         refine ⟨z₀.2, fun z hz ⟨j', hj', heq⟩ => ?_⟩
         have hpz : z.1.1 = p_r := hp_r z hz
         have ej' : j' = v := idx.inj p_r j' v (by simpa [hpz] using heq)
         rw [ej'] at hj'
         by_contra hc
         rcases z with ⟨⟨pz, jz, kz⟩, cz⟩
         rcases z₀ with ⟨⟨p₀, j₀, k₀⟩, c₀⟩
         dsimp at hpz hp₀ hj' hj₀' hc
         subst hpz; subst hp₀
         by_cases hjj : jz = j₀
         · subst hjj
           by_cases hkk : kz = k₀
           · subst hkk
             have hjzJ : jz ∈ J := Finset.mem_image.mpr
               ⟨(jz, kz), Finset.mem_filter.mpr ⟨Finset.mem_univ _, cz, c₀, hz, hz₀I, hc⟩, rfl⟩
             exact hvJ jz hjzJ hj'
           · exact hI _ (Finset.mem_filter.mp hz).2 _ (Finset.mem_filter.mp hz₀I).2
               ⟨hc, Or.inr (Or.inl ⟨rfl, hkk⟩)⟩
         · exact hI _ (Finset.mem_filter.mp hz).2 _ (Finset.mem_filter.mp hz₀I).2
             ⟨hc, Or.inr (Or.inr (hPclique v hvP jz j₀ hjj hj'.symm hj₀'.symm))⟩
       · refine ⟨⟨0, by omega⟩, fun z hz hex => ?_⟩
         exact (hax ⟨z, Finset.mem_filter.mpr ⟨hz, hex⟩⟩).elim
   · refine ⟨∅, by simp; positivity, fun x _ => ?_⟩
     by_cases hex : I_priv.Nonempty
     · obtain ⟨z₀, hz₀⟩ := hex
       refine ⟨z₀.2, fun z hz _ => ?_⟩
       by_contra hc
       exact hmp ⟨z, z₀, hz, hz₀, hc⟩
     · exact ⟨⟨0, by omega⟩, fun z hz _ => (hex ⟨z, hz⟩).elim⟩
 obtain ⟨badPriv, hbadPriv_card, hbadPriv_prop⟩ := hpriv

 let bad : Finset g.Pt := badSel ∪ badPriv
 have hbad_card : (bad.card : ℝ) <= 12 * (g.M : ℝ) / (g.b : ℝ) := by
   have h := Nat.cast_le (α := ℝ).mpr (Finset.card_union_le badSel badPriv)
   push_cast at h
   linarith [show 4 * (g.M : ℝ) / (g.b : ℝ) + 8 * (g.M : ℝ) / (g.b : ℝ) = 12 * (g.M : ℝ) / (g.b : ℝ) by ring]
 let domAt (x : g.Pt) : Finset (Fin g.b × Fin m) :=
   Finset.univ.filter fun ci => ∃ v ∈ I, G.Adj v (Sum.inl (.leaf x ci.1 ci.2))
 have htot_eq : (Finset.univ.filter fun u : qe g m gsz w =>
     u.isLeaf ∧ ∃ v ∈ I, G.Adj v u).card = ∑ x : g.Pt, (domAt x).card := by
   rw [<- Finset.card_sigma]
   refine Finset.card_bij
     (fun u hu =>
       match h : u with
       | Sum.inl (.leaf x c i) => ⟨x, (c, i)⟩
       | Sum.inl (.guard _ _ _ _) =>
           False.elim (by have := (Finset.mem_filter.mp hu).2.1; exact this)
       | Sum.inr _ =>
           False.elim (by have := (Finset.mem_filter.mp hu).2.1; exact this))
     ?_ ?_ ?_
   · intro u hu
     rcases Finset.mem_filter.mp hu with ⟨_, hul, v, hvI, hadj⟩
     cases u with
     | inl a =>
       cases a with
       | leaf x c i =>
         exact Finset.mem_sigma.mpr ⟨Finset.mem_univ x,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hvI, hadj⟩⟩
       | guard _ _ _ _ => exact hul.elim
     | inr _ => exact hul.elim
   · intro u₁ hu₁ u₂ hu₂ heq
     have hl₁ := (Finset.mem_filter.mp hu₁).2.1
     have hl₂ := (Finset.mem_filter.mp hu₂).2.1
     cases u₁ with
     | inl a =>
       cases a with
       | leaf x₁ c₁ i₁ =>
         cases u₂ with
         | inl b =>
           cases b with
           | leaf x₂ c₂ i₂ =>
             dsimp at heq
             have hx : x₁ = x₂ := congrArg Sigma.fst heq
             subst hx
             have hci : (c₁, i₁) = (c₂, i₂) := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
             rw [Prod.mk.injEq] at hci
             rcases hci with ⟨rfl, rfl⟩
             rfl
           | guard _ _ _ _ => exact hl₂.elim
         | inr _ => exact hl₂.elim
       | guard _ _ _ _ => exact hl₁.elim
     | inr _ => exact hl₁.elim
   · rintro ⟨x, ⟨c, i⟩⟩ h
     have h' := (Finset.mem_filter.mp (Finset.mem_sigma.mp h).2).2
     exact ⟨Sum.inl (.leaf x c i),
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial, h'⟩, rfl⟩
 have hgood_bound : ∀ x : g.Pt, x ∉ bad -> ((domAt x).card : ℝ) <= 4 * (m : ℝ) := by
   intro x hx
   obtain ⟨cs, hcs⟩ := hbadSel_prop x (fun h => hx (Finset.mem_union_left _ h))
   obtain ⟨cp, hcp⟩ := hbadPriv_prop x (fun h => hx (Finset.mem_union_right _ h))
   let Dg := g.qab F π I_grid x
   let Ds : Finset (Fin g.b × Fin m) := Finset.univ.image fun i => (cs, i)
   let Dp : Finset (Fin g.b × Fin m) := Finset.univ.image fun i => (cp, i)
   have hsub : domAt x ⊆ Dg ∪ (Ds ∪ Dp) := by
     rintro ⟨c, i⟩ hci
     obtain ⟨v, hvI, hadj⟩ := (Finset.mem_filter.mp hci).2
     rcases v with gv | ⟨nm, cn⟩
     · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
         ⟨Finset.mem_univ _, gv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvI⟩, hadj.symm⟩)
     · rcases hadj with ⟨hcc, hna⟩
       subst hcc
       cases nm with
       | sel p si sk =>
         have hnb : ¬ g.isBlock p x := fun hb => hna hb
         have hec : c = cs := hcs ((p, si, sk), c)
           (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvI⟩) hnb
         subst hec
         exact Finset.mem_union_right _ (Finset.mem_union_left _
           (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
       | priv p pj pk =>
         obtain ⟨j', hj', hin⟩ := hna
         have hec : c = cp := hcp ((p, pj, pk), c)
           (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvI⟩) ⟨j', hj', hin.2.symm⟩
         subst hec
         exact Finset.mem_union_right _ (Finset.mem_union_right _
           (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
   have hDg : (Dg.card : ℝ) <= 2 * (m : ℝ) := by
     have h := g.qeb hF hFcov π hIg_ind hIg_nl x
     exact h.trans (max_le (by linarith) le_rfl)
   have hDs : Ds.card <= m := (Finset.card_image_le).trans_eq (by simp)
   have hDp : Dp.card <= m := (Finset.card_image_le).trans_eq (by simp)
   have hc : (domAt x).card <= Dg.card + (Ds.card + Dp.card) :=
     (Finset.card_le_card hsub).trans
       ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
   have hcR : ((domAt x).card : ℝ) <= (Dg.card : ℝ) + (Ds.card : ℝ) + (Dp.card : ℝ) := by
     have := Nat.cast_le (α := ℝ).mpr hc; push_cast at this; linarith
   have hDsR : (Ds.card : ℝ) <= (m : ℝ) := Nat.cast_le.mpr hDs
   have hDpR : (Dp.card : ℝ) <= (m : ℝ) := Nat.cast_le.mpr hDp
   linarith
 have hbad_bound : ∀ x : g.Pt, ((domAt x).card : ℝ) <= (g.b : ℝ) * (m : ℝ) := fun x => by
   have : (domAt x).card <= g.b * m := by simpa using Finset.card_le_univ (domAt x)
   exact_mod_cast this
 have hsplit : ∑ x : g.Pt, ((domAt x).card : ℝ) =
     ∑ x ∈ bad, ((domAt x).card : ℝ) + ∑ x ∈ Finset.univ \ bad, ((domAt x).card : ℝ) := by
   rw [<- Finset.sum_union (Finset.disjoint_sdiff)]
   congr 1; ext x; by_cases hx : x ∈ bad <;> simp [hx]
 rw [htot_eq, Nat.cast_sum, hsplit]
 have hs1 : ∑ x ∈ bad, ((domAt x).card : ℝ) <= (bad.card : ℝ) * ((g.b : ℝ) * (m : ℝ)) := by
   calc _ <= ∑ _x ∈ bad, ((g.b : ℝ) * (m : ℝ)) := Finset.sum_le_sum fun x _ => hbad_bound x
     _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
 have hs2 : ∑ x ∈ Finset.univ \ bad, ((domAt x).card : ℝ) <= (g.M : ℝ) * (4 * (m : ℝ)) := by
   calc _ <= ∑ _x ∈ Finset.univ \ bad, (4 * (m : ℝ)) :=
         Finset.sum_le_sum fun x hx => hgood_bound x (Finset.mem_sdiff.mp hx).2
     _ = ((Finset.univ \ bad).card : ℝ) * (4 * (m : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
     _ <= (g.M : ℝ) * (4 * (m : ℝ)) := by
         apply mul_le_mul_of_nonneg_right _ (by linarith)
         have : (Finset.univ \ bad).card <= g.M := by
           simpa [g.card_Pt] using Finset.card_le_univ (Finset.univ \ bad)
         exact_mod_cast this
 have hs1' : (bad.card : ℝ) * ((g.b : ℝ) * (m : ℝ)) <= 12 * (m : ℝ) * (g.M : ℝ) := by
   calc _ <= (12 * (g.M : ℝ) / (g.b : ℝ)) * ((g.b : ℝ) * (m : ℝ)) :=
         mul_le_mul_of_nonneg_right hbad_card (by positivity)
     _ = 12 * (m : ℝ) * (g.M : ℝ) := by field_simp
 linarith

theorem qd5 {g : qg} {m gsz w : ℕ}
   {F : SimpleGraph (qi g.b m (fun _ => gsz))} (hF : qu F)
   (π : Fin g.t -> g.Pt -> ql g.b m (fun _ => gsz))
   (idx : qa5 g) (Hidx : SimpleGraph (Fin g.qa))
   (T : Finset (qe g m gsz w))
   (p : Fin g.t) (i₀ : Fin g.qa) (k₀ : Fin w)
   (hsel : ∀ c : Fin g.b, (Sum.inr (.sel p i₀ k₀, c) : qe g m gsz w) ∉ T)
   (J : Finset (Fin g.qa)) (hJ : MIS Hidx J)
   (hpriv : ∀ j ∈ J, ∃ k : Fin w,
     ∀ c : Fin g.b, (Sum.inr (.priv p j k, c) : qe g m gsz w) ∉ T)
   (hblk : ∀ j ∈ J, ∃ M : Finset (qi g.b m (fun _ => gsz)),
     MIS F M ∧ ∀ u ∈ M,
       (Sum.inl (g.qm p (idx.pt p j) (π p (idx.pt p j)) u) : qe g m gsz w) ∉ T) :
   ∃ S : Finset (qe g m gsz w),
     MIS (qas F π idx Hidx) S ∧ Disjoint S T := by
 have hb2 : 2 <= g.b := by have := g.hb; omega
 choose kOf hkOf using fun j : {j // j ∈ J} => hpriv j.1 j.2
 choose MOf hMOf_mis hMOf_notT using fun j : {j // j ∈ J} => hblk j.1 j.2
 let Sel : Finset (qe g m gsz w) :=
   Finset.univ.image fun c : Fin g.b => Sum.inr (.sel p i₀ k₀, c)
 let Priv : Finset (qe g m gsz w) :=
   Finset.univ.biUnion fun j : {j // j ∈ J} =>
     Finset.univ.image fun c : Fin g.b => Sum.inr (.priv p j.1 (kOf j), c)
 let GSel : Finset (qe g m gsz w) :=
   Finset.univ.biUnion fun j : {j // j ∈ J} =>
     (MOf j).image fun u => Sum.inl (g.qm p (idx.pt p j.1) (π p (idx.pt p j.1)) u)
 let G : SimpleGraph (qe g m gsz w) := qas (w := w) F π idx Hidx
 refine ⟨Sel ∪ (Priv ∪ GSel), ⟨?_, ?_⟩, ?_⟩
 · 
   have hSS : ∀ a ∈ Sel, ∀ b ∈ Sel, ¬ G.Adj a b := by
     intro a ha b hb hadj
     obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp ha
     obtain ⟨c₂, _, rfl⟩ := Finset.mem_image.mp hb
     exact hadj.2 rfl
   have hSP : ∀ a ∈ Sel, ∀ b ∈ Priv, ¬ G.Adj a b := by
     intro a ha b hb hadj
     obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp ha
     obtain ⟨j, _, hb'⟩ := Finset.mem_biUnion.mp hb
     obtain ⟨c₂, _, rfl⟩ := Finset.mem_image.mp hb'
     exact hadj.2 rfl
   have hSG : ∀ a ∈ Sel, ∀ b ∈ GSel, ¬ G.Adj a b := by
     intro a ha b hb hadj
     obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp ha
     obtain ⟨j, _, hb'⟩ := Finset.mem_biUnion.mp hb
     obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hb'
     have hinp : g.qa4 p (g.qm p (idx.pt p j.1) (π p (idx.pt p j.1)) u) :=
       (g.qah p _).mpr
         ⟨idx.pt p j.1, g.qag (idx.isBlock p j.1) _ u⟩
     cases hbe : g.qm p (idx.pt p j.1) (π p (idx.pt p j.1)) u with
     | leaf x cv ix =>
       rw [hbe] at hinp hadj; exact hadj.2 hinp
     | guard cv yv kv ix =>
       rw [hbe] at hinp hadj; exact hadj.2 hinp
   have hPP : ∀ a ∈ Priv, ∀ b ∈ Priv, ¬ G.Adj a b := by
     intro a ha b hb hadj
     obtain ⟨j₁, _, ha'⟩ := Finset.mem_biUnion.mp ha
     obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp ha'
     obtain ⟨j₂, _, hb'⟩ := Finset.mem_biUnion.mp hb
     obtain ⟨c₂, _, rfl⟩ := Finset.mem_image.mp hb'
     rcases hadj.2 with hp | ⟨hj, hk⟩ | haH
     · exact hp rfl
     · have ej : j₁ = j₂ := Subtype.ext hj
       subst ej; exact hk rfl
     · exact hJ.1 j₁.1 j₁.2 j₂.1 j₂.2 haH
   have hPG : ∀ a ∈ Priv, ∀ b ∈ GSel, ¬ G.Adj a b := by
     intro a ha b hb hadj
     obtain ⟨j₁, _, ha'⟩ := Finset.mem_biUnion.mp ha
     obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp ha'
     obtain ⟨j₂, _, hb'⟩ := Finset.mem_biUnion.mp hb
     obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hb'
     have hin₂ := g.qag (idx.isBlock p j₂.1) (π p (idx.pt p j₂.1)) u
     have hna : ∃ j', Hidx.Adj j₁.1 j' ∧
         g.inBlock p (idx.pt p j') (g.qm p (idx.pt p j₂.1) (π p (idx.pt p j₂.1)) u) := by
       cases hbe : g.qm p (idx.pt p j₂.1) (π p (idx.pt p j₂.1)) u with
       | leaf _ _ _ => rw [hbe] at hadj; exact hadj.2
       | guard _ _ _ _ => rw [hbe] at hadj; exact hadj.2
     obtain ⟨j', hj', hin'⟩ := hna
     have ej' : j' = j₂.1 := idx.inj p j' j₂.1 (g.qcr hin' hin₂)
     subst ej'
     exact hJ.1 j₁.1 j₁.2 j₂.1 j₂.2 hj'
   have hGG : ∀ a ∈ GSel, ∀ b ∈ GSel, ¬ G.Adj a b := by
     intro a ha b hb hadj
     obtain ⟨j₁, _, ha'⟩ := Finset.mem_biUnion.mp ha
     obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp ha'
     obtain ⟨j₂, _, hb'⟩ := Finset.mem_biUnion.mp hb
     obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp hb'
     obtain ⟨hpt, hFadj⟩ := (g.qdo hF π
       (idx.isBlock p j₁.1) (idx.isBlock p j₂.1) u₁ u₂).mp hadj
     have ej : j₁ = j₂ := Subtype.ext (idx.inj p j₁.1 j₂.1 hpt)
     subst ej
     exact (hMOf_mis j₁).1 u₁ hu₁ u₂ hu₂ hFadj
   intro a ha b hb hadj
   rcases Finset.mem_union.mp ha with haS | haPG
   · rcases Finset.mem_union.mp hb with hbS | hbPG
     · exact hSS a haS b hbS hadj
     · rcases Finset.mem_union.mp hbPG with hbP | hbG
       · exact hSP a haS b hbP hadj
       · exact hSG a haS b hbG hadj
   · rcases Finset.mem_union.mp haPG with haP | haG
     · rcases Finset.mem_union.mp hb with hbS | hbPG
       · exact hSP b hbS a haP hadj.symm
       · rcases Finset.mem_union.mp hbPG with hbP | hbG
         · exact hPP a haP b hbP hadj
         · exact hPG a haP b hbG hadj
     · rcases Finset.mem_union.mp hb with hbS | hbPG
       · exact hSG b hbS a haG hadj.symm
       · rcases Finset.mem_union.mp hbPG with hbP | hbG
         · exact hPG b hbP a haG hadj.symm
         · exact hGG a haG b hbG hadj
 · 
   intro u hu
   rcases u with v | ⟨nm, c'⟩
   · by_cases hinp : g.qa4 p v
     · obtain ⟨x, hinx⟩ := (g.qah p v).mp hinp
       have hblkx : g.isBlock p x := by
         cases v with
         | leaf _ _ _ => exact hinx.1
         | guard _ _ _ _ => exact hinx.1
       obtain ⟨j', rfl⟩ := idx.surj p x hblkx
       by_cases hj'J : j' ∈ J
       · let j : {j // j ∈ J} := ⟨j', hj'J⟩
         obtain ⟨w, hw_eq⟩ := g.qdl (π p (idx.pt p j')) hinx
         have hw_not : w ∉ MOf j := fun hwM => hu <|
           Finset.mem_union_right _ <| Finset.mem_union_right _ <|
             Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
               Finset.mem_image.mpr ⟨w, hwM, hw_eq ▸ rfl⟩⟩
         obtain ⟨w', hw'M, hFadj⟩ := (hMOf_mis j).2 w hw_not
         refine ⟨Sum.inl (g.qm p (idx.pt p j') (π p (idx.pt p j')) w'),
           Finset.mem_union_right _ <| Finset.mem_union_right _ <|
             Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
               Finset.mem_image.mpr ⟨w', hw'M, rfl⟩⟩, ?_⟩
         rw [<- hw_eq]
         exact (g.qda hF π hblkx w' w).mpr hFadj
       · obtain ⟨j, hjJ, hjj'⟩ := hJ.2 j' hj'J
         let js : {j // j ∈ J} := ⟨j, hjJ⟩
         have hna : qdw idx Hidx v (.priv p j (kOf js)) := ⟨j', hjj', hinx⟩
         cases v with
         | leaf xv cv iv =>
           exact ⟨Sum.inr (.priv p j (kOf js), cv),
             Finset.mem_union_right _ <| Finset.mem_union_left _ <|
               Finset.mem_biUnion.mpr ⟨js, Finset.mem_univ _,
                 Finset.mem_image.mpr ⟨cv, Finset.mem_univ _, rfl⟩⟩,
             rfl, hna⟩
         | guard cv yv kv iv =>
           obtain ⟨c, hc⟩ := qex hb2 cv
           exact ⟨Sum.inr (.priv p j (kOf js), c),
             Finset.mem_union_right _ <| Finset.mem_union_left _ <|
               Finset.mem_biUnion.mpr ⟨js, Finset.mem_univ _,
                 Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩⟩,
             hc.symm, hna⟩
     · cases v with
       | leaf xv cv iv =>
         exact ⟨Sum.inr (.sel p i₀ k₀, cv),
           Finset.mem_union_left _ (Finset.mem_image.mpr ⟨cv, Finset.mem_univ _, rfl⟩),
           rfl, hinp⟩
       | guard cv yv kv iv =>
         obtain ⟨c, hc⟩ := qex hb2 cv
         exact ⟨Sum.inr (.sel p i₀ k₀, c),
           Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩),
           hc.symm, hinp⟩
   · obtain ⟨c, hc⟩ := qex hb2 c'
     cases nm with
     | sel p' i' k' =>
       have hne : (p, i₀, k₀) ≠ (p', i', k') := by
         intro heq
         rcases Prod.mk.inj heq with ⟨rfl, hik⟩
         rcases Prod.mk.inj hik with ⟨rfl, rfl⟩
         exact hu (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c', Finset.mem_univ _, rfl⟩))
       exact ⟨Sum.inr (.sel p i₀ k₀, c),
         Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩),
         hc, hne⟩
     | priv p' j' k' =>
       by_cases hpp : p = p'
       · subst hpp
         by_cases hj'J : j' ∈ J
         · let js : {j // j ∈ J} := ⟨j', hj'J⟩
           have hkne : kOf js ≠ k' := fun hke => hu <|
             Finset.mem_union_right _ <| Finset.mem_union_left _ <|
               Finset.mem_biUnion.mpr ⟨js, Finset.mem_univ _,
                 Finset.mem_image.mpr ⟨c', Finset.mem_univ _, by simp [js, hke]⟩⟩
           exact ⟨Sum.inr (.priv p j' (kOf js), c),
             Finset.mem_union_right _ <| Finset.mem_union_left _ <|
               Finset.mem_biUnion.mpr ⟨js, Finset.mem_univ _,
                 Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩⟩,
             hc, Or.inr (Or.inl ⟨rfl, hkne⟩)⟩
         · obtain ⟨j, hjJ, hjj'⟩ := hJ.2 j' hj'J
           let js : {j // j ∈ J} := ⟨j, hjJ⟩
           exact ⟨Sum.inr (.priv p j (kOf js), c),
             Finset.mem_union_right _ <| Finset.mem_union_left _ <|
               Finset.mem_biUnion.mpr ⟨js, Finset.mem_univ _,
                 Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩⟩,
             hc, Or.inr (Or.inr hjj')⟩
       · exact ⟨Sum.inr (.sel p i₀ k₀, c),
           Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩),
           hc, hpp⟩
 · 
   rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
   refine ⟨Finset.disjoint_left.mpr ?_, Finset.disjoint_left.mpr ?_, Finset.disjoint_left.mpr ?_⟩
   · intro u hu
     obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hu
     exact hsel c
   · intro u hu
     obtain ⟨j, _, hu'⟩ := Finset.mem_biUnion.mp hu
     obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hu'
     exact hkOf j c
   · intro u hu
     obtain ⟨j, _, hu'⟩ := Finset.mem_biUnion.mp hu
     obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu'
     exact hMOf_notT j w hw

end

end JSP496

end

section

namespace JSP496

open scoped BigOperators
open OAI.LeanBlast.SecondKahnKalai
open qg (qi ql qh)

open scoped Classical

noncomputable section

theorem qem {ι : Type*} [Fintype ι] [DecidableEq ι]
   {A : ι -> Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (ω : ∀ i, A i) :
   (qd.pi (fun i => qd.uniform (A i))).weight ω =
     (qd.uniform (∀ i, A i)).weight ω := by
 simp [qd.uniform, Fintype.card_pi]

theorem qfe {ι : Type*} [Fintype ι] [DecidableEq ι]
   {A : ι -> Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
   (P : (∀ i, A i) -> Prop) :
   (qd.pi (fun i => qd.uniform (A i))).prob P =
     (qd.uniform (∀ i, A i)).prob P := by
 unfold qd.prob
 apply Finset.sum_congr rfl
 intro ω _
 rw [qem]

theorem qbg {Ω₁ Ω₂ : Type*}
   [Fintype Ω₁] [Nonempty Ω₁] [Fintype Ω₂] [Nonempty Ω₂]
   (e : Ω₁ ≃ Ω₂) (P : Ω₂ -> Prop) :
   (qd.uniform Ω₁).prob (fun ω => P (e ω)) = (qd.uniform Ω₂).prob P := by
 unfold qd.prob qd.uniform
 dsimp only
 rw [Fintype.card_congr e]
 exact Fintype.sum_equiv e _ _ (fun _ => rfl)

private theorem prod_le_pow_card {ι : Type*} [DecidableEq ι] (T : Finset ι) (f : ι -> ℝ) {q : ℝ}
   (h0 : ∀ i ∈ T, 0 <= f i) (hq : ∀ i ∈ T, f i <= q) :
   ∏ i ∈ T, f i <= q ^ T.card := by
 induction T using Finset.induction_on with
 | empty => simp
 | @insert a s ha ih =>
   rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
   have ha0 := h0 a (Finset.mem_insert_self a s)
   have haq := hq a (Finset.mem_insert_self a s)
   have hs := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
     (fun i hi => hq i (Finset.mem_insert_of_mem hi))
   exact mul_le_mul haq hs (Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (ha0.trans haq)

theorem qd8 {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
   (μ : qd Ω) (ν : qd Γ) (P : Ω -> Γ -> Prop) {B : ℝ}
   (h : ν.qj (fun γ => μ.prob (fun ω => P ω γ)) <= B) :
   ∃ ω : Ω, ν.prob (fun γ => P ω γ) <= B := by
 refine qdp μ (f := fun ω => ν.prob (fun γ => P ω γ)) ?_
 refine le_trans (le_of_eq ?_) h
 simp only [qd.qj, qd.prob, Finset.mul_sum]
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro γ _
 apply Finset.sum_congr rfl
 intro ω _
 by_cases hp : P ω γ <;> simp [hp, mul_comm]

theorem qet {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
   (μ : qd Ω) (ν : qd Γ) (P : Ω -> Γ -> Prop)
   (Bad : Γ -> Prop) {B₁ B₂ : ℝ} (hB2 : 0 <= B₂)
   (h1 : ν.prob Bad <= B₁)
   (h2 : ∀ γ, ¬ Bad γ -> μ.prob (fun ω => P ω γ) <= B₂) :
   ∃ ω : Ω, ν.prob (fun γ => P ω γ) <= B₁ + B₂ := by
 apply qd8 μ ν P
 have hle : ∀ γ, μ.prob (fun ω => P ω γ) <= (if Bad γ then (1 : ℝ) else 0) + B₂ := by
   intro γ
   by_cases hb : Bad γ
   · rw [qad hb]
     linarith [μ.prob_le_one (fun ω => P ω γ)]
   · rw [q8 hb, zero_add]
     exact h2 γ hb
 calc ν.qj (fun γ => μ.prob (fun ω => P ω γ))
     <= ν.qj (fun γ => (if Bad γ then (1 : ℝ) else 0) + B₂) := ν.qcx hle
   _ = ν.prob Bad + B₂ := by
       rw [ν.qiv, ν.qb5, <- ν.qbt]
   _ <= B₁ + B₂ := by linarith

theorem qfn {n : ℕ} {A C : Finset (Fin n)} (hAC : A.card <= C.card) :
   ∃ σ : Equiv.Perm (Fin n), ∀ x ∈ A, σ x ∈ C := by
 obtain ⟨C', hC'sub, hC'card⟩ := Finset.exists_subset_card_eq hAC
 have he1 : Fintype.card {x // x ∈ A} = Fintype.card {x // x ∈ C'} := by simp [hC'card]
 have he2 : Fintype.card {x // x ∉ A} = Fintype.card {x // x ∉ C'} := by
   simp [Fintype.card_subtype_compl, hC'card]
 let f := Fintype.equivOfCardEq he1
 let g := Fintype.equivOfCardEq he2
 refine ⟨{
   toFun := fun x => if hx : x ∈ A then (f ⟨x, hx⟩).1 else (g ⟨x, hx⟩).1
   invFun := fun y => if hy : y ∈ C' then (f.symm ⟨y, hy⟩).1 else (g.symm ⟨y, hy⟩).1
   left_inv := fun x => by
     by_cases hx : x ∈ A
     · simp [hx, (f ⟨x, hx⟩).2]
     · simp [hx, (g ⟨x, hx⟩).2]
   right_inv := fun y => by
     by_cases hy : y ∈ C'
     · simp [hy, (f.symm ⟨y, hy⟩).2]
     · simp [hy, (g.symm ⟨y, hy⟩).2]
 }, fun x hx => by
   simp only [Equiv.coe_fn_mk, hx, ↓reduceDIte]
   exact hC'sub (f ⟨x, hx⟩).2⟩

def qw {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ι -> ℕ}
   (π : ∀ i, Equiv.Perm (Fin (N i))) (A : Finset (Σ i, Fin (N i))) :
   Finset (Σ i, Fin (N i)) :=
 Finset.univ.filter fun x => ⟨x.1, π x.1 x.2⟩ ∈ A

def qo {ι : Type*} [DecidableEq ι] {N : ι -> ℕ} (A : Finset (Σ i, Fin (N i))) (i : ι) :
   Finset (Fin (N i)) :=
 Finset.univ.filter fun j => ⟨i, j⟩ ∈ A

theorem qfz {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ι -> ℕ}
   {E : Finset (Σ i, Fin (N i)) -> Prop}
   (hE : ∀ S T, S ⊆ T -> E S -> E T)
   {A C : Finset (Σ i, Fin (N i))}
   (hAC : ∀ i, (qo A i).card <= (qo C i).card) :
   (qd.uniform (∀ i, Equiv.Perm (Fin (N i)))).prob (fun π => E (qw π A)) <=
     (qd.uniform (∀ i, Equiv.Perm (Fin (N i)))).prob (fun π => E (qw π C)) := by
 choose σ hσ using fun i => qfn (hAC i)
 let shift' : (∀ i, Equiv.Perm (Fin (N i))) ≃ (∀ i, Equiv.Perm (Fin (N i))) :=
   { toFun := fun π i => (π i).trans (σ i).symm
     invFun := fun π i => (π i).trans (σ i)
     left_inv := fun π => by ext i j; simp
     right_inv := fun π => by ext i j; simp }
 rw [<- qbg shift' (fun π => E (qw π A))]
 apply qd.q4
 intro π hπ
 apply hE (qw (shift' π) A) (qw π C) ?_ hπ
 rintro ⟨i, j⟩ hx
 rw [qw, Finset.mem_filter] at hx ⊢
 refine ⟨Finset.mem_univ _, ?_⟩
 have hm : (shift' π i j) ∈ qo A i :=
   Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2⟩
 have hmc : σ i (shift' π i j) ∈ qo C i := hσ i _ hm
 have hmem := (Finset.mem_filter.mp hmc).2
 simpa [shift'] using hmem

theorem qdh {ι : Type*} [Fintype ι] [DecidableEq ι]
   {N : ι -> ℕ} {p : ℝ} (hp0 : 0 <= p) (hp1 : p <= 1)
   {E : Finset (Σ i, Fin (N i)) -> Prop}
   (hE : ∀ S T, S ⊆ T -> E S -> E T)
   (A : Finset (Σ i, Fin (N i))) :
   qb p (fun W : Finset (Σ i, Fin (N i)) =>
       ∀ i, (qo A i).card <= (qo W i).card) *
     (qd.uniform (∀ i, Equiv.Perm (Fin (N i)))).prob (fun π => E (qw π A)) <=
     qb p E := by
 let μ := qd.uniform (∀ i, Equiv.Perm (Fin (N i)))
 let ν := qx (X := Σ i, Fin (N i)) p hp0 hp1
 have hinv : ∀ π : ∀ i, Equiv.Perm (Fin (N i)),
     ν.prob (fun W => E (qw π W)) = qb p E := by
   intro π
   let e : (Σ i, Fin (N i)) ≃ (Σ i, Fin (N i)) :=
     { toFun := fun x => ⟨x.1, (π x.1).symm x.2⟩
       invFun := fun x => ⟨x.1, π x.1 x.2⟩
       left_inv := fun ⟨i, j⟩ => by simp
       right_inv := fun ⟨i, j⟩ => by simp }
   change qb p _ = _
   unfold qb
   refine Finset.sum_equiv (Equiv.finsetCongr e) (fun _ => by simp) (fun W _ => ?_)
   have hw : qc p W = qc p (Equiv.finsetCongr e W) := by
     rw [qy, qy, Equiv.finsetCongr_apply, Finset.card_map]
   have heq : qw π W = Equiv.finsetCongr e W := by
     ext ⟨i, j⟩
     simp only [qw, Finset.mem_filter, Finset.mem_univ, true_and,
       Equiv.finsetCongr_apply, Finset.mem_map, Equiv.toEmbedding_apply, e]
     constructor
     · intro h; exact ⟨⟨i, π i j⟩, h, by simp⟩
     · rintro ⟨⟨i', j'⟩, hm, h⟩
       simp only [Equiv.coe_fn_mk, Sigma.mk.inj_iff] at h
       rcases h with ⟨rfl, hj⟩
       have hj' : (π i').symm j' = j := eq_of_heq hj
       rw [<- hj']
       simpa using hm
   dsimp only
   simp only [heq, hw]
 have hfub : qb p E =
     ν.qj (fun W => μ.prob (fun π => E (qw π W))) := by
   calc qb p E
       = μ.qj (fun _ => qb p E) := (μ.qb5 _).symm
     _ = μ.qj (fun π => ν.prob (fun W => E (qw π W))) := by
         apply Finset.sum_congr rfl; intro π _; dsimp only; rw [hinv π]
     _ = ν.qj (fun W => μ.prob (fun π => E (qw π W))) := by
         simp only [qd.qj, qd.prob, Finset.mul_sum]
         rw [Finset.sum_comm]
         apply Finset.sum_congr rfl; intro W _
         apply Finset.sum_congr rfl; intro π _
         by_cases h : E (qw π W) <;> simp [h, mul_comm]
 rw [hfub]
 let c := μ.prob (fun π => E (qw π A))
 calc ν.prob (fun W => ∀ i, (qo A i).card <= (qo W i).card) * c
     = ν.qj (fun W =>
         c * (if ∀ i, (qo A i).card <= (qo W i).card then (1 : ℝ) else 0)) := by
       rw [mul_comm, ν.qbt, ν.qfl]
       congr 1; unfold qd.qj; apply Finset.sum_congr rfl; intro W _
       congr 1; by_cases h : ∀ i, (qo A i).card <= (qo W i).card <;> simp [h]
   _ <= ν.qj (fun W => μ.prob (fun π => E (qw π W))) := by
       apply ν.qcx
       intro W
       by_cases hW : ∀ i, (qo A i).card <= (qo W i).card
       · rw [qad hW, mul_one]
         exact qfz hE hW
       · rw [q8 hW, mul_zero]
         exact μ.qbf _

def qaa {b lc : ℕ} {gc : Fin b -> ℕ}
   (π : ql b lc gc)
   (Lp : Fin b -> Finset (Fin lc)) (Gp : ∀ c : Fin b, Finset (Fin (gc c))) :
   Finset (qi b lc gc) :=
 Finset.univ.filter fun w => match w with
   | Sum.inl (c, i) => π.leaf c i ∈ Lp c
   | Sum.inr ⟨c, i⟩ => π.guard c i ∈ Gp c

theorem qcd (g : qg) {lc : ℕ} {gc : Fin g.b -> ℕ}
   (p : Fin g.t) (x : g.Pt) (π : ql g.b lc gc)
   (T : Finset (g.qh lc gc)) :
   Finset.univ.filter (fun w => g.qm p x π w ∈ T) =
     qaa π
       (fun c => Finset.univ.filter fun i => qh.leaf x c i ∈ T)
       (fun c => Finset.univ.filter fun i =>
         qh.guard c (g.guardPt p x c) (g.binFin p x) i ∈ T) := by
 ext w
 rw [qaa, Finset.mem_filter, Finset.mem_filter]
 rcases w with ⟨c, i⟩ | ⟨c, i⟩ <;> simp only [qg.qm, Finset.mem_filter, Finset.mem_univ, true_and]

private def qgu (b lc : ℕ) (gc : Fin b -> ℕ) : Fin b ⊕ Fin b -> ℕ
 | Sum.inl _ => lc
 | Sum.inr c => gc c

private def qd0 (b lc : ℕ) (gc : Fin b -> ℕ) :
   qi b lc gc ≃ Σ s : Fin b ⊕ Fin b, Fin (qgu b lc gc s) where
 toFun
   | Sum.inl (c, i) => ⟨Sum.inl c, i⟩
   | Sum.inr ⟨c, i⟩ => ⟨Sum.inr c, i⟩
 invFun
   | ⟨Sum.inl c, i⟩ => Sum.inl (c, i)
   | ⟨Sum.inr c, i⟩ => Sum.inr ⟨c, i⟩
 left_inv := by rintro (⟨c, i⟩ | ⟨c, i⟩) <;> rfl
 right_inv := by rintro ⟨_ | _, _⟩ <;> rfl

private def qcb (b lc : ℕ) (gc : Fin b -> ℕ) :
   ql b lc gc ≃ ∀ s : Fin b ⊕ Fin b, Equiv.Perm (Fin (qgu b lc gc s)) where
 toFun π
   | Sum.inl c => π.leaf c
   | Sum.inr c => π.guard c
 invFun f := ⟨fun c => f (Sum.inl c), fun c => f (Sum.inr c)⟩
 left_inv π := by cases π; rfl
 right_inv f := by funext s; cases s <;> rfl

instance instFintypeBlockPerm (b lc : ℕ) (gc : Fin b -> ℕ) : Fintype (ql b lc gc) :=
 Fintype.ofEquiv _ (qcb b lc gc).symm

instance instNonemptyBlockPerm (b lc : ℕ) (gc : Fin b -> ℕ) : Nonempty (ql b lc gc) :=
 ⟨⟨fun _ => Equiv.refl _, fun _ => Equiv.refl _⟩⟩

theorem qds {b lc : ℕ} {gc : Fin b -> ℕ}
   (H : SimpleGraph (qi b lc gc))
   {p : ℝ} (hp0 : 0 <= p) (hp1 : p <= 1)
   (Lp : Fin b -> Finset (Fin lc)) (Gp : ∀ c : Fin b, Finset (Fin (gc c)))
   (hL : ∀ c, ((Lp c).card : ℝ) < (lc : ℝ) * p / 2)
   (hG : ∀ c, ((Gp c).card : ℝ) < (gc c : ℝ) * p / 2)
   (htail : ∑ _c : Fin b, Real.exp (-((lc : ℝ) * p) / 8) +
            ∑ c : Fin b, Real.exp (-((gc c : ℝ) * p) / 8) <= 1 / 2) :
   (qd.uniform (ql b lc gc)).prob (fun π => Hits H (qaa π Lp Gp)) <=
     2 * qb p (Hits H) := by
 let N := qgu b lc gc
 let eV := qd0 b lc gc
 let eP := qcb b lc gc
 let E : Finset (Σ s, Fin (N s)) -> Prop := fun S => Hits H (S.map eV.symm.toEmbedding)
 have hE : ∀ S T, S ⊆ T -> E S -> E T := fun S T hST hS =>
   qjh hS (Finset.map_subset_map.mpr hST)
 let A : Finset (Σ s, Fin (N s)) :=
   Finset.univ.filter fun x => match x with
     | ⟨Sum.inl c, i⟩ => i ∈ Lp c
     | ⟨Sum.inr c, i⟩ => i ∈ Gp c
 have hAslice : ∀ s : Fin b ⊕ Fin b, ((qo A s).card : ℝ) < (N s : ℝ) * p / 2 := by
   rintro (c | c)
   · have : qo A (Sum.inl c) = Lp c := by ext i; simp [qo, A]; exact Iff.rfl
     rw [this]; exact hL c
   · have : qo A (Sum.inr c) = Gp c := by ext i; simp [qo, A]; exact Iff.rfl
     rw [this]; exact hG c
 have hpull_eq : ∀ π : ql b lc gc,
     Hits H (qaa π Lp Gp) ↔ E (qw (eP π) A) := by
   intro π
   suffices h : qaa π Lp Gp = (qw (eP π) A).map eV.symm.toEmbedding by
     rw [h]
   ext (⟨c, i⟩ | ⟨c, i⟩)
   · simp only [qaa, Finset.mem_filter, Finset.mem_univ, true_and,
       Finset.mem_map, Equiv.toEmbedding_apply, qw, A, eV, qd0,
       eP, qcb]
     constructor
     · intro h; exact ⟨⟨Sum.inl c, i⟩, h, rfl⟩
     · rintro ⟨⟨c' | c', i'⟩, hm, heq⟩
       · cases heq; exact hm
       · cases heq
   · simp only [qaa, Finset.mem_filter, Finset.mem_univ, true_and,
       Finset.mem_map, Equiv.toEmbedding_apply, qw, A, eV, qd0,
       eP, qcb]
     constructor
     · intro h; exact ⟨⟨Sum.inr c, i⟩, h, rfl⟩
     · rintro ⟨⟨c' | c', i'⟩, hm, heq⟩
       · cases heq
       · cases heq; exact hm
 have hbern_eq : qb p E = qb p (Hits H) := by
   unfold qb
   refine Finset.sum_equiv (Equiv.finsetCongr eV.symm) (fun _ => by simp) (fun S _ => ?_)
   have hw : qc p S = qc p (Equiv.finsetCongr eV.symm S) := by
     rw [qy, qy, Equiv.finsetCongr_apply, Finset.card_map,
       Fintype.card_congr eV]
   rw [hw]; rfl
 let ν := qx (X := Σ s, Fin (N s)) p hp0 hp1
 have hgood : 1 / 2 <= ν.prob (fun W => ∀ s, (qo A s).card <= (qo W s).card) := by
   rw [show (fun W => ∀ s, (qo A s).card <= (qo W s).card) =
       (fun W => ¬ ∃ s, (qo W s).card < (qo A s).card) by
       funext W; simp [not_lt]]
   rw [ν.qj0]
   have hbad : ν.prob (fun W => ∃ s, (qo W s).card < (qo A s).card) <= 1 / 2 := by
     calc ν.prob (fun W => ∃ s, (qo W s).card < (qo A s).card)
         <= ∑ s : Fin b ⊕ Fin b, ν.prob (fun W => (qo W s).card < (qo A s).card) :=
           qaf ν _
       _ <= ∑ s : Fin b ⊕ Fin b, Real.exp (-((N s : ℝ) * p) / 8) := by
           apply Finset.sum_le_sum
           intro s _
           let Cs : Finset (Σ t, Fin (N t)) :=
             Finset.univ.image (fun j : Fin (N s) => (⟨s, j⟩ : Σ t, Fin (N t)))
           have hCcard : Cs.card = N s := by
             rw [Finset.card_image_of_injective _ (fun a b h => by cases h; rfl),
               Finset.card_univ, Fintype.card_fin]
           have hWcard : ∀ W, (W ∩ Cs).card = (qo W s).card := by
             intro W
             have heq : W ∩ Cs = (qo W s).image
                 (fun j : Fin (N s) => (⟨s, j⟩ : Σ t, Fin (N t))) := by
               ext ⟨t, j⟩
               simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
                 Cs, qo, Finset.mem_filter]
               constructor
               · rintro ⟨hw, ⟨j', hj'⟩⟩
                 cases hj'
                 exact ⟨j', hw, rfl⟩
               · rintro ⟨j', hw, hj'⟩
                 cases hj'
                 exact ⟨hw, j', rfl⟩
             rw [heq, Finset.card_image_of_injective _ (fun a b h => by cases h; rfl)]
           calc ν.prob (fun W => (qo W s).card < (qo A s).card)
               <= qb p (fun W => ((W ∩ Cs).card : ℝ) <= (Cs.card : ℝ) * p / 2) := by
                 apply ν.q4
                 intro W hW
                 rw [hWcard W, hCcard]
                 have hWr : ((qo W s).card : ℝ) < ((qo A s).card : ℝ) :=
                   Nat.cast_lt.mpr hW
                 linarith [hAslice s]
             _ <= Real.exp (-((Cs.card : ℝ) * p) / 8) :=
                 qdq hp0 hp1 Cs
             _ = Real.exp (-((N s : ℝ) * p) / 8) := by rw [hCcard]
       _ = ∑ c : Fin b, Real.exp (-((lc : ℝ) * p) / 8) +
           ∑ c : Fin b, Real.exp (-((gc c : ℝ) * p) / 8) := Fintype.sum_sum_type _
       _ <= 1 / 2 := htail
   linarith
 have hmain := qdh hp0 hp1 hE A
 rw [hbern_eq] at hmain
 have hgood' : 1 / 2 <= qb p (fun W : Finset (Σ s, Fin (N s)) =>
     ∀ i, (qo A i).card <= (qo W i).card) := hgood
 have hrew : (qd.uniform (ql b lc gc)).prob (fun π => Hits H (qaa π Lp Gp)) =
     (qd.uniform (∀ s, Equiv.Perm (Fin (N s)))).prob (fun π => E (qw π A)) := by
   rw [<- qbg eP]
   unfold qd.prob
   apply Finset.sum_congr rfl
   intro π _
   dsimp only
   by_cases h : Hits H (qaa π Lp Gp)
   · rw [qad h, qad ((hpull_eq π).mp h)]
   · rw [q8 h, q8 (mt (hpull_eq π).mpr h)]
 rw [hrew]
 have hnn : 0 <= (qd.uniform (∀ s, Equiv.Perm (Fin (N s)))).prob
     (fun π => E (qw π A)) := qd.qbf _ _
 nlinarith

theorem qb8 {X : Type*} [Fintype X] [DecidableEq X]
   {p : ℝ} (hp0 : 0 <= p) (hp1 : p <= 1) (S : Finset X) :
   qb p (fun W => 4 * ((S.card : ℝ) * p) <= ((W ∩ S).card : ℝ)) <=
     Real.exp (-((S.card : ℝ) * p)) := by
 let μ := qx (X := X) p hp0 hp1
 let m : ℝ := (S.card : ℝ) * p
 let f : Finset X -> ℝ := fun W => Real.exp ((Real.log 2) * ((W ∩ S).card : ℝ))
 have hf_nn : ∀ W, 0 <= f W := fun _ => (Real.exp_pos _).le
 have ht_pos : 0 < Real.exp ((Real.log 2) * (4 * m)) := Real.exp_pos _
 have hmarkov : μ.prob (fun W => 4 * m <= ((W ∩ S).card : ℝ)) <=
     μ.qj f / Real.exp ((Real.log 2) * (4 * m)) := by
   calc μ.prob (fun W => 4 * m <= ((W ∩ S).card : ℝ))
       <= μ.prob (fun W => Real.exp ((Real.log 2) * (4 * m)) <= f W) := by
         apply μ.q4
         intro W hW
         apply Real.exp_le_exp.mpr
         have hl2 : 0 <= Real.log 2 := Real.log_nonneg (by norm_num)
         nlinarith
     _ <= μ.qj f / Real.exp ((Real.log 2) * (4 * m)) :=
         μ.qc1 f hf_nn ht_pos
 have hf_prod : ∀ W, f W = ∏ x : X,
     if x ∈ S then (if decide (x ∈ W) then (2 : ℝ) else 1) else 1 := by
   intro W
   have hc : ((W ∩ S).card : ℝ) = ∑ x : X, if x ∈ S ∧ x ∈ W then (1 : ℝ) else 0 := by
     simp [Finset.sum_boole]
     congr 1; ext x; simp [and_comm]
   simp only [f, hc, Finset.mul_sum, Real.exp_sum]
   apply Finset.prod_congr rfl
   intro x _
   by_cases hxS : x ∈ S <;> by_cases hxW : x ∈ W <;> simp [hxS, hxW]
   rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
 have hexp_f : μ.qj f <= Real.exp m := by
   change qk p f <= _
   rw [show f = (fun W => ∏ x : X,
       if x ∈ S then (if decide (x ∈ W) then (2 : ℝ) else 1) else 1) by funext W; exact hf_prod W]
   rw [qa6 p (fun x b => if x ∈ S then (if b then (2 : ℝ) else 1) else 1)]
   calc ∏ x : X, (p * (if x ∈ S then (2 : ℝ) else 1) +
           (1 - p) * (if x ∈ S then (1 : ℝ) else 1))
       = ∏ x : X, (if x ∈ S then 1 + p else 1) := by
         apply Finset.prod_congr rfl
         intro x _
         by_cases hx : x ∈ S <;> simp [hx]; ring
     _ = (1 + p) ^ S.card := by
         rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
         congr 2; ext x; simp
     _ <= (Real.exp p) ^ S.card :=
         pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp p]) _
     _ = Real.exp m := by
         rw [<- Real.exp_nat_mul]
 have hlog2 : (1 / 2 : ℝ) <= Real.log 2 := by linarith [Real.log_two_gt_d9]
 have hm_nn : 0 <= m := mul_nonneg (Nat.cast_nonneg _) hp0
 calc qb p (fun W => 4 * m <= ((W ∩ S).card : ℝ))
     <= μ.qj f / Real.exp ((Real.log 2) * (4 * m)) := hmarkov
   _ <= Real.exp m / Real.exp ((Real.log 2) * (4 * m)) :=
       div_le_div_of_nonneg_right hexp_f ht_pos.le
   _ = Real.exp (m - (Real.log 2) * (4 * m)) := (Real.exp_sub _ _).symm
   _ <= Real.exp (-m) := Real.exp_le_exp.mpr (by nlinarith)

private def qca {X : Type*} [Fintype X] [DecidableEq X] (A : Finset X) :
   Finset X ≃ Finset {x : X // x ∈ A} × Finset {x : X // x ∉ A} where
 toFun W := (Finset.univ.filter fun x => x.1 ∈ W, Finset.univ.filter fun x => x.1 ∈ W)
 invFun p := p.1.image Subtype.val ∪ p.2.image Subtype.val
 left_inv W := by
   ext x
   simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
   by_cases hx : x ∈ A
   · constructor
     · rintro (⟨⟨y, _⟩, hy, rfl⟩ | ⟨⟨y, hny⟩, _, rfl⟩)
       · exact hy
       · exact (hny hx).elim
     · intro hw; exact Or.inl ⟨⟨x, hx⟩, hw, rfl⟩
   · constructor
     · rintro (⟨⟨y, hy⟩, _, rfl⟩ | ⟨⟨y, _⟩, hy, rfl⟩)
       · exact (hx hy).elim
       · exact hy
     · intro hw; exact Or.inr ⟨⟨x, hx⟩, hw, rfl⟩
 right_inv p := by
   apply Prod.ext
   · ext ⟨x, hx⟩
     simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
     constructor
     · rintro (⟨⟨y, hy⟩, hm, heq⟩ | ⟨⟨y, hny⟩, _, heq⟩)
       · dsimp at heq; subst heq; exact hm
       · dsimp at heq; subst heq; exact (hny hx).elim
     · intro hm; exact Or.inl ⟨⟨x, hx⟩, hm, rfl⟩
   · ext ⟨x, hx⟩
     simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
     constructor
     · rintro (⟨⟨y, hy⟩, _, heq⟩ | ⟨⟨y, hny⟩, hm, heq⟩)
       · dsimp at heq; subst heq; exact (hx hy).elim
       · dsimp at heq; subst heq; exact hm
     · intro hm; exact Or.inr ⟨⟨x, hx⟩, hm, rfl⟩

theorem qdx {X : Type*} [Fintype X] [DecidableEq X]
   (p : ℝ) (A : Finset X) (P Q : Finset X -> Prop)
   (hP : ∀ W, P W ↔ P (W ∩ A))
   (hQ : ∀ W, Q W ↔ Q (W \ A)) :
   qb p (fun W => P W ∧ Q W) =
     qb p P * qb p Q := by
 let e := qca A
 let P₁ : Finset {x : X // x ∈ A} -> Prop := fun U => P (U.image Subtype.val)
 let Q₂ : Finset {x : X // x ∉ A} -> Prop := fun V => Q (V.image Subtype.val)
 have hPeq : ∀ W, P W ↔ P₁ (e W).1 := by
   intro W
   rw [hP W]
   have : W ∩ A = (e W).1.image Subtype.val := by
     ext x; simp only [Finset.mem_inter, Finset.mem_image, e, qca,
       Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_univ, true_and]
     constructor
     · rintro ⟨hw, ha⟩; exact ⟨⟨x, ha⟩, hw, rfl⟩
     · rintro ⟨⟨y, ha⟩, hw, rfl⟩; exact ⟨hw, ha⟩
   rw [this]
 have hQeq : ∀ W, Q W ↔ Q₂ (e W).2 := by
   intro W
   rw [hQ W]
   have : W \ A = (e W).2.image Subtype.val := by
     ext x; simp only [Finset.mem_sdiff, Finset.mem_image, e, qca,
       Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_univ, true_and]
     constructor
     · rintro ⟨hw, ha⟩; exact ⟨⟨x, ha⟩, hw, rfl⟩
     · rintro ⟨⟨y, ha⟩, hw, rfl⟩; exact ⟨hw, ha⟩
   rw [this]
 have hwf : ∀ W, qc p W =
     qc p (e W).1 * qc p (e W).2 := by
   intro W
   unfold qc
   have h1 : ∏ x : {x : X // x ∈ A}, (if x ∈ (e W).1 then p else 1 - p) =
       ∏ x ∈ A, (if x ∈ W then p else 1 - p) := by
     rw [<- Finset.prod_coe_sort A]
     apply Finset.prod_congr rfl
     intro x _; simp [e, qca]
   have h2 : ∏ x : {x : X // x ∉ A}, (if x ∈ (e W).2 then p else 1 - p) =
       ∏ x ∈ Finset.univ.filter (· ∉ A), (if x ∈ W then p else 1 - p) := by
     rw [<- Finset.prod_coe_sort (Finset.univ.filter (· ∉ A))]
     refine Finset.prod_equiv
       { toFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
         invFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
         left_inv := fun _ => rfl
         right_inv := fun _ => rfl } (fun _ => by simp) (fun x _ => ?_)
     simp [e, qca]
   rw [h1, h2]
   have hfa : Finset.univ.filter (· ∈ A) = A := by ext x; simp
   rw [<- Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ A), hfa]
 have hsum : ∀ (R₁ : Finset {x : X // x ∈ A} -> ℝ) (R₂ : Finset {x : X // x ∉ A} -> ℝ),
     ∑ W : Finset X, qc p W * (R₁ (e W).1 * R₂ (e W).2) =
       (∑ U, qc p U * R₁ U) * (∑ V, qc p V * R₂ V) := by
   intro R₁ R₂
   rw [show (∑ W : Finset X, qc p W * (R₁ (e W).1 * R₂ (e W).2)) =
       ∑ uv : Finset {x : X // x ∈ A} × Finset {x : X // x ∉ A},
         (qc p uv.1 * R₁ uv.1) * (qc p uv.2 * R₂ uv.2) from
     Fintype.sum_equiv e _ _ (fun W => by rw [hwf W]; ring)]
   rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
 have hp1 := hsum (fun U => if P₁ U then 1 else 0) (fun _ => 1)
 have hp2 := hsum (fun _ => 1) (fun V => if Q₂ V then 1 else 0)
 have hp12 := hsum (fun U => if P₁ U then 1 else 0) (fun V => if Q₂ V then 1 else 0)
 simp only [mul_one, qc4] at hp1 hp2
 have eP : qb p P = ∑ U, qc p U * (if P₁ U then 1 else 0) := by
   rw [<- hp1, q6]; unfold qk
   apply Finset.sum_congr rfl; intro W _
   by_cases h : P W
   · simp [h, (hPeq W).mp h]
   · simp [h, mt (hPeq W).mpr h]
 have eQ : qb p Q = ∑ V, qc p V * (if Q₂ V then 1 else 0) := by
   rw [<- one_mul (∑ V, _), <- hp2, q6]; unfold qk
   apply Finset.sum_congr rfl; intro W _
   by_cases h : Q W
   · simp [h, (hQeq W).mp h]
   · simp [h, mt (hQeq W).mpr h]
 have ePQ : qb p (fun W => P W ∧ Q W) =
     (∑ U, qc p U * (if P₁ U then 1 else 0)) *
     (∑ V, qc p V * (if Q₂ V then 1 else 0)) := by
   rw [<- hp12, q6]; unfold qk
   apply Finset.sum_congr rfl; intro W _
   by_cases h1 : P W <;> by_cases h2 : Q W
   · simp [h1, h2, (hPeq W).mp h1, (hQeq W).mp h2]
   · simp [h1, h2, mt (hQeq W).mpr h2]
   · simp [h1, h2, mt (hPeq W).mpr h1]
   · simp [h1, h2, mt (hPeq W).mpr h1]
 rw [ePQ, eP, eQ]

theorem qa3 {X ι : Type*} [Fintype X] [DecidableEq X]
   [DecidableEq ι] (p : ℝ) (T : Finset ι) (supp : ι -> Finset X)
   (P : ι -> Finset X -> Prop)
   (hdisj : (T : Set ι).PairwiseDisjoint supp)
   (hloc : ∀ i ∈ T, ∀ W, P i W ↔ P i (W ∩ supp i)) :
   qb p (fun W => ∀ i ∈ T, P i W) =
     ∏ i ∈ T, qb p (P i) := by
 induction T using Finset.induction_on with
 | empty =>
   simpa [qb] using qc4 (X := X) p
 | @insert a s ha ih =>
   rw [Finset.prod_insert ha]
   have hdisj_s : (s : Set ι).PairwiseDisjoint supp :=
     hdisj.subset (Finset.subset_insert a s)
   have hloc_s : ∀ i ∈ s, ∀ W, P i W ↔ P i (W ∩ supp i) :=
     fun i hi => hloc i (Finset.mem_insert_of_mem hi)
   rw [<- ih hdisj_s hloc_s]
   have hrew : (fun W => ∀ i ∈ insert a s, P i W) =
       (fun W => P a W ∧ ∀ i ∈ s, P i W) := by
     funext W; exact propext (Finset.forall_mem_insert a s (fun i => P i W))
   rw [hrew]
   refine qdx p (supp a) (P a) (fun W => ∀ i ∈ s, P i W)
     (hloc a (Finset.mem_insert_self a s)) ?_
   intro W
   apply forall₂_congr
   intro i hi
   rw [hloc_s i hi W, hloc_s i hi (W \ supp a)]
   have hda : Disjoint (supp a) (supp i) :=
     hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
       (fun h => ha (h ▸ hi))
   have heq : (W \ supp a) ∩ supp i = W ∩ supp i := by
     ext x
     simp only [Finset.mem_inter, Finset.mem_sdiff]
     exact ⟨fun ⟨⟨hw, _⟩, hi⟩ => ⟨hw, hi⟩,
       fun ⟨hw, hi⟩ => ⟨⟨hw, Finset.disjoint_right.mp hda hi⟩, hi⟩⟩
   rw [heq]

theorem qap {X ι : Type*} [Fintype X] [DecidableEq X]
   [DecidableEq ι] {p : ℝ} (hp0 : 0 <= p) (hp1 : p <= 1)
   (S : Finset ι) (supp : ι -> Finset X) (P : ι -> Finset X -> Prop)
   (hdisj : (S : Set ι).PairwiseDisjoint supp)
   (hloc : ∀ i ∈ S, ∀ W, P i W ↔ P i (W ∩ supp i))
   (r : ℕ) {q : ℝ} (hq0 : 0 <= q) (hq : ∀ i ∈ S, qb p (P i) <= q) :
   qb p (fun W => r <= (S.filter fun i => P i W).card) <=
     (2 : ℝ) ^ S.card * q ^ r := by
 let μ := qx (X := X) p hp0 hp1
 have h1 := qbd μ S P r (q ^ r) (fun T hT => by
   obtain ⟨hTS, hTc⟩ := Finset.mem_powersetCard.mp hT
   change qb p (fun W => ∀ i ∈ T, P i W) <= q ^ r
   rw [qa3 p T supp P (hdisj.subset hTS)
     (fun i hi => hloc i (hTS hi)), <- hTc]
   exact prod_le_pow_card T (fun i => qb p (P i))
     (fun i _ => μ.qbf (P i)) (fun i hi => hq i (hTS hi)))
 exact h1.trans (mul_le_mul_of_nonneg_right (choose_le_two_pow S.card r) (pow_nonneg hq0 r))

theorem qci {ι : Type*} [Fintype ι] [DecidableEq ι]
   {A : ι -> Type*} [∀ i, Fintype (A i)]
   (μ : ∀ i, qd (A i)) (S : Finset ι) (P : ∀ i, A i -> Prop) (r : ℕ)
   {q : ℝ} (hq0 : 0 <= q) (hq : ∀ i ∈ S, (μ i).prob (P i) <= q) :
   (qd.pi μ).prob (fun ω => r <= (S.filter fun i => P i (ω i)).card) <=
     (2 : ℝ) ^ S.card * q ^ r := by
 have h1 := qbd (qd.pi μ) S (fun i ω => P i (ω i)) r (q ^ r)
   (fun T hT => by
     obtain ⟨hTS, hTc⟩ := Finset.mem_powersetCard.mp hT
     rw [qbu μ T P, <- hTc]
     exact prod_le_pow_card T (fun i => (μ i).prob (P i))
       (fun i _ => (μ i).qbf _) (fun i hi => hq i (hTS hi)))
 exact h1.trans (mul_le_mul_of_nonneg_right (choose_le_two_pow S.card r) (pow_nonneg hq0 r))

theorem qcu {t : ℕ} (f : Fin t -> ℕ) {D α : ℝ}
   (hD : 0 < D) (hsum : (∑ p : Fin t, (f p : ℝ)) < α * D) :
   ((Finset.univ.filter fun p : Fin t => D <= (f p : ℝ)).card : ℝ) < α := by
 have h1 : ((Finset.univ.filter fun p : Fin t => D <= (f p : ℝ)).card : ℝ) * D <=
     ∑ p : Fin t, (f p : ℝ) := by
   calc _ = ∑ _p ∈ Finset.univ.filter (fun p : Fin t => D <= (f p : ℝ)), D := by
           simp
     _ <= ∑ p ∈ Finset.univ.filter (fun p : Fin t => D <= (f p : ℝ)), (f p : ℝ) :=
           Finset.sum_le_sum fun p hp => (Finset.mem_filter.mp hp).2
     _ <= ∑ p : Fin t, (f p : ℝ) :=
           Finset.sum_le_univ_sum_of_nonneg fun p => Nat.cast_nonneg _
 nlinarith

theorem qez {t : ℕ} (ht : 0 < t)
   {B₁ B₂ B₃ : Finset (Fin t)}
   (h1 : (B₁.card : ℝ) < (t : ℝ) / 4)
   (h2 : (B₂.card : ℝ) < (t : ℝ) / 4)
   (h3 : (B₃.card : ℝ) < (t : ℝ) / 4) :
   ∃ p : Fin t, p ∉ B₁ ∧ p ∉ B₂ ∧ p ∉ B₃ := by
 have htR : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
 have hu : ((B₁ ∪ B₂ ∪ B₃).card : ℝ) < (t : ℝ) := by
   have hc : (B₁ ∪ B₂ ∪ B₃).card <= B₁.card + B₂.card + B₃.card :=
     (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
   have hcr : ((B₁ ∪ B₂ ∪ B₃).card : ℝ) <= (B₁.card : ℝ) + (B₂.card : ℝ) + (B₃.card : ℝ) := by
     exact_mod_cast hc
   linarith
 have hlt : (B₁ ∪ B₂ ∪ B₃).card < (Finset.univ : Finset (Fin t)).card := by
   rw [Finset.card_univ, Fintype.card_fin]
   exact_mod_cast hu
 obtain ⟨p, _, hp⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
 simp only [Finset.mem_union, not_or] at hp
 exact ⟨p, hp.1.1, hp.1.2, hp.2⟩

theorem qhd {c : ℝ} (hc : 0 <= c) (r : ℝ) :
   Real.exp (-c * (⌈r⌉₊ : ℝ)) <= Real.exp (-c * r) :=
 Real.exp_le_exp.mpr (by nlinarith [Nat.le_ceil r])

end

end JSP496

end

section

namespace JSP496

open scoped BigOperators
open OAI.LeanBlast.SecondKahnKalai
open qg (qi qu ql)

open scoped Classical

noncomputable section

private theorem qcz {Ω : Type*} [Fintype Ω]
   (μ : qd Ω) (P Q : Ω -> Prop) :
   μ.prob (fun ω => P ω ∨ Q ω) <= μ.prob P + μ.prob Q := by
 let f : Bool -> Ω -> Prop := fun b ω => if b then P ω else Q ω
 have hsub : μ.prob (fun ω => P ω ∨ Q ω) <= μ.prob (fun ω => ∃ b : Bool, f b ω) :=
   μ.q4 fun ω h => by
     rcases h with hp | hq
     · exact ⟨true, hp⟩
     · exact ⟨false, hq⟩
 calc μ.prob (fun ω => P ω ∨ Q ω)
     <= μ.prob (fun ω => ∃ b : Bool, f b ω) := hsub
   _ <= ∑ b : Bool, μ.prob (f b) := qaf μ f
   _ = μ.prob P + μ.prob Q := by simp [f]

private theorem qe7 {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι -> ℝ)
   (c : ℝ) (hf0 : ∀ i ∈ s, 0 <= f i) (hfc : ∀ i ∈ s, f i <= c) :
   ∏ i ∈ s, f i <= c ^ s.card := by
 induction s using Finset.induction_on with
 | empty => simp
 | @insert a s ha ih =>
   rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
   have ha0 := hf0 a (Finset.mem_insert_self a s)
   have hac := hfc a (Finset.mem_insert_self a s)
   have hc0 : 0 <= c := ha0.trans hac
   exact mul_le_mul hac
     (ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
         (fun i hi => hfc i (Finset.mem_insert_of_mem hi)))
     (Finset.prod_nonneg fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
     hc0

private theorem qg1 {Ω : Type*} [Fintype Ω] (μ : qd Ω) :
   μ.prob (fun _ => False) = 0 := by
 simp [qd.prob]

private theorem qdk {α β : Type*} [Fintype α] [Fintype β]
   (P : α -> β -> Prop) :
   (Finset.univ.filter fun ab : α × β => P ab.1 ab.2).card =
     ∑ a : α, (Finset.univ.filter fun b : β => P a b).card := by
 rw [<- Finset.card_sigma]
 refine Finset.card_bij (fun ab _ => ⟨ab.1, ab.2⟩) ?_ ?_ ?_
 · intro ab hab
   exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
     Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hab).2⟩⟩
 · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
   injection h with ha hb
   subst ha
   exact Prod.ext rfl hb
 · rintro ⟨a, b⟩ h
   exact ⟨(a, b), Finset.mem_filter.mpr
     ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_sigma.mp h).2).2⟩, rfl⟩

def qan {g : qg} {m gsz w : ℕ}
   (T : Finset (qe g m gsz w)) (x : g.Pt) (c : Fin g.b) : Finset (Fin m) :=
 Finset.univ.filter fun i => Sum.inl (.leaf x c i) ∈ T

def qaj {g : qg} {m gsz w : ℕ}
   (T : Finset (qe g m gsz w)) (p : Fin g.t) (x : g.Pt) (c : Fin g.b) :
   Finset (Fin gsz) :=
 Finset.univ.filter fun i =>
   Sum.inl (.guard c (g.guardPt p x c) (g.binFin p x) i) ∈ T

def qai {g : qg} {m gsz w : ℕ} (p₀ : ℝ)
   (T : Finset (qe g m gsz w)) (p : Fin g.t) (x : g.Pt) : Prop :=
 (∃ c : Fin g.b, 4 * ((m : ℝ) * p₀) <= ((qan T x c).card : ℝ)) ∨
 (∃ c : Fin g.b, 4 * ((gsz : ℝ) * p₀) <= ((qaj T p x c).card : ℝ))

def qbs {g : qg} {m gsz w : ℕ}
   (T : Finset (qe g m gsz w)) (p : Fin g.t) (j : Fin g.qa) (k : Fin w) : Prop :=
 ∃ c : Fin g.b, Sum.inr (.priv p j k, c) ∈ T

def qam {g : qg} {m gsz w : ℕ}
   (T : Finset (qe g m gsz w)) (p : Fin g.t) (j : Fin g.qa) : Prop :=
 ∀ k : Fin w, qbs T p j k

def qb0 {g : qg} {m gsz w : ℕ}
   (T : Finset (qe g m gsz w)) (p : Fin g.t) (ik : Fin g.qa × Fin w) : Prop :=
 ∃ c : Fin g.b, Sum.inr (.sel p ik.1 ik.2, c) ∈ T

def qaq {g : qg} {m gsz w : ℕ}
   (T : Finset (qe g m gsz w)) (p : Fin g.t) : Prop :=
 ∀ ik : Fin g.qa × Fin w, qb0 T p ik

def qbj {g : qg} {m gsz w : ℕ}
   (F : SimpleGraph (qi g.b m (fun _ => gsz))) (p₀ : ℝ)
   (T : Finset (qe g m gsz w)) (p : Fin g.t) (x : g.Pt)
   (σ : ql g.b m (fun _ => gsz)) : Prop :=
 ¬ qai p₀ T p x ∧
   Hits F (qaa σ (qan T x) (qaj T p x))

private def qc8 (g : qg) (m gsz w : ℕ) (x : g.Pt) (c : Fin g.b) :
   Finset (qe g m gsz w) :=
 Finset.univ.image fun i : Fin m => Sum.inl (.leaf x c i)

private def qc0 (g : qg) (m gsz w : ℕ) (p : Fin g.t) (x : g.Pt) (c : Fin g.b) :
   Finset (qe g m gsz w) :=
 Finset.univ.image fun i : Fin gsz =>
   Sum.inl (.guard c (g.guardPt p x c) (g.binFin p x) i)

private def qeq (g : qg) (m gsz w : ℕ) (p : Fin g.t) (x : g.Pt) :
   Finset (qe g m gsz w) :=
 (Finset.univ.biUnion fun c : Fin g.b => qc8 g m gsz w x c) ∪
 (Finset.univ.biUnion fun c : Fin g.b => qc0 g m gsz w p x c)

private theorem qh8 (g : qg) (m gsz w : ℕ) (x : g.Pt) (c : Fin g.b) :
   (qc8 g m gsz w x c).card = m := by
 rw [qc8, Finset.card_image_of_injective]
 · simp
 · intro i₁ i₂ h; injection h with h'; injection h'

private theorem qhk (g : qg) (m gsz w : ℕ)
   (p : Fin g.t) (x : g.Pt) (c : Fin g.b) :
   (qc0 g m gsz w p x c).card = gsz := by
 rw [qc0, Finset.card_image_of_injective]
 · simp
 · intro i₁ i₂ h; injection h with h'; injection h' with _ _ _ hi

private theorem qel {g : qg} {m gsz w : ℕ}
   (T : Finset (qe g m gsz w)) (x : g.Pt) (c : Fin g.b) :
   (qan T x c).card = (T ∩ qc8 g m gsz w x c).card := by
 refine Finset.card_bij (fun i _ => Sum.inl (.leaf x c i)) ?_ ?_ ?_
 · intro i hi
   exact Finset.mem_inter.mpr
     ⟨(Finset.mem_filter.mp hi).2, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
 · intro i₁ _ i₂ _ h; injection h with h'; injection h'
 · intro u hu
   rcases Finset.mem_inter.mp hu with ⟨huT, huS⟩
   obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp huS
   exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, huT⟩, rfl⟩

private theorem qej {g : qg} {m gsz w : ℕ}
   (T : Finset (qe g m gsz w)) (p : Fin g.t) (x : g.Pt) (c : Fin g.b) :
   (qaj T p x c).card = (T ∩ qc0 g m gsz w p x c).card := by
 refine Finset.card_bij (fun i _ => Sum.inl (.guard c (g.guardPt p x c) (g.binFin p x) i))
   ?_ ?_ ?_
 · intro i hi
   exact Finset.mem_inter.mpr
     ⟨(Finset.mem_filter.mp hi).2, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
 · intro i₁ _ i₂ _ h; injection h with h'; injection h' with _ _ _ hi
 · intro u hu
   rcases Finset.mem_inter.mp hu with ⟨huT, huS⟩
   obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp huS
   exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, huT⟩, rfl⟩

private theorem qfh {g : qg} {m gsz w : ℕ}
   {p₀ : ℝ} (hp0 : 0 <= p₀) (hp1 : p₀ <= 1) (p : Fin g.t) (x : g.Pt) :
   qb p₀ (fun T : Finset (qe g m gsz w) => qai p₀ T p x) <=
     (g.b : ℝ) * Real.exp (-((m : ℝ) * p₀)) + (g.b : ℝ) * Real.exp (-((gsz : ℝ) * p₀)) := by
 let μ := qx (X := qe g m gsz w) p₀ hp0 hp1
 change μ.prob (fun T => qai p₀ T p x) <= _
 refine (qcz μ _ _).trans (add_le_add ?_ ?_)
 · refine (qaf μ _).trans ?_
   calc ∑ c : Fin g.b, μ.prob (fun T => 4 * ((m : ℝ) * p₀) <= ((qan T x c).card : ℝ))
       <= ∑ _c : Fin g.b, Real.exp (-((m : ℝ) * p₀)) := by
         refine Finset.sum_le_sum fun c _ => ?_
         have h := qb8 hp0 hp1 (qc8 g m gsz w x c)
         rw [qh8] at h
         refine (μ.q4 fun T hT => ?_).trans h
         rwa [<- qel]
     _ = (g.b : ℝ) * Real.exp (-((m : ℝ) * p₀)) := by simp
 · refine (qaf μ _).trans ?_
   calc ∑ c : Fin g.b, μ.prob (fun T => 4 * ((gsz : ℝ) * p₀) <= ((qaj T p x c).card : ℝ))
       <= ∑ _c : Fin g.b, Real.exp (-((gsz : ℝ) * p₀)) := by
         refine Finset.sum_le_sum fun c _ => ?_
         have h := qb8 hp0 hp1 (qc0 g m gsz w p x c)
         rw [qhk] at h
         refine (μ.q4 fun T hT => ?_).trans h
         rwa [<- qej]
     _ = (g.b : ℝ) * Real.exp (-((gsz : ℝ) * p₀)) := by simp

private theorem qhv {g : qg} {m gsz w : ℕ}
   (idx : qa5 g) (p : Fin g.t) :
   ((Finset.univ : Finset (Fin g.qa)) : Set (Fin g.qa)).PairwiseDisjoint
     (fun j => qeq g m gsz w p (idx.pt p j)) := by
 intro j₁ _ j₂ _ hne
 change Disjoint _ _
 rw [Finset.disjoint_left]
 intro u h₁ h₂
 rcases Finset.mem_union.mp h₁ with hL₁ | hG₁
 · obtain ⟨c₁, _, hL₁⟩ := Finset.mem_biUnion.mp hL₁
   obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hL₁
   rcases Finset.mem_union.mp h₂ with hL₂ | hG₂
   · obtain ⟨c₂, _, hL₂⟩ := Finset.mem_biUnion.mp hL₂
     obtain ⟨i₂, _, heq⟩ := Finset.mem_image.mp hL₂
     injection heq with heq'; injection heq' with hx _ _
     exact hne (idx.inj p j₂ j₁ hx).symm
   · obtain ⟨c₂, _, hG₂⟩ := Finset.mem_biUnion.mp hG₂
     obtain ⟨i₂, _, heq⟩ := Finset.mem_image.mp hG₂
     injection heq with heq'; cases heq'
 · obtain ⟨c₁, _, hG₁⟩ := Finset.mem_biUnion.mp hG₁
   obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hG₁
   rcases Finset.mem_union.mp h₂ with hL₂ | hG₂
   · obtain ⟨c₂, _, hL₂⟩ := Finset.mem_biUnion.mp hL₂
     obtain ⟨i₂, _, heq⟩ := Finset.mem_image.mp hL₂
     injection heq with heq'; cases heq'
   · obtain ⟨c₂, _, hG₂⟩ := Finset.mem_biUnion.mp hG₂
     obtain ⟨i₂, _, heq⟩ := Finset.mem_image.mp hG₂
     injection heq with heq'; injection heq' with hc hy hk _
     have hga : g.qaz p (idx.pt p j₂) c₂ = g.qaz p (idx.pt p j₁) c₁ :=
       Prod.ext hc (Prod.ext hy hk)
     exact hne (idx.inj p j₂ j₁ (g.qg5 hga).2).symm

private theorem qgi {g : qg} {m gsz w : ℕ}
   (p₀ : ℝ) (p : Fin g.t) (x : g.Pt) (T : Finset (qe g m gsz w)) :
   qai p₀ T p x ↔ qai p₀ (T ∩ qeq g m gsz w p x) p x := by
 have hL : ∀ c, qan T x c = qan (T ∩ qeq g m gsz w p x) x c := by
   intro c; ext i
   simp only [qan, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
     iff_self_and]
   intro _
   exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
     ⟨c, Finset.mem_univ c, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
 have hG : ∀ c, qaj T p x c = qaj (T ∩ qeq g m gsz w p x) p x c := by
   intro c; ext i
   simp only [qaj, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
     iff_self_and]
   intro _
   exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
     ⟨c, Finset.mem_univ c, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
 simp only [qai, hL, hG]

theorem qh5 {g : qg} {m gsz w : ℕ}
   (idx : qa5 g) {p₀ qH : ℝ} (hp0 : 0 <= p₀) (hp1 : p₀ <= 1)
   (hqH : (g.b : ℝ) * Real.exp (-((m : ℝ) * p₀)) +
     (g.b : ℝ) * Real.exp (-((gsz : ℝ) * p₀)) <= qH)
   (rH : ℕ) :
   qb p₀ (fun T : Finset (qe g m gsz w) =>
     ∃ p : Fin g.t, rH <= (Finset.univ.filter fun j : Fin g.qa =>
       qai p₀ T p (idx.pt p j)).card) <=
     (g.t : ℝ) * (2 : ℝ) ^ g.qa * qH ^ rH := by
 have hqH0 : 0 <= qH := le_trans (by positivity) hqH
 let μ := qx (X := qe g m gsz w) p₀ hp0 hp1
 change μ.prob _ <= _
 calc μ.prob _
     <= ∑ p : Fin g.t, μ.prob (fun T =>
         rH <= (Finset.univ.filter fun j : Fin g.qa =>
           qai p₀ T p (idx.pt p j)).card) :=
       qaf μ _
   _ <= ∑ _p : Fin g.t, (2 : ℝ) ^ g.qa * qH ^ rH := by
       refine Finset.sum_le_sum fun p _ => ?_
       have h := qap
         (X := qe g m gsz w) hp0 hp1 Finset.univ
         (fun j => qeq g m gsz w p (idx.pt p j))
         (fun j T => qai p₀ T p (idx.pt p j))
         (by simpa using qhv (m := m) (gsz := gsz) (w := w) idx p)
         (fun j _ T => qgi p₀ p (idx.pt p j) T)
         rH hqH0 (fun j _ => (qfh hp0 hp1 p (idx.pt p j)).trans hqH)
       simpa [μ] using h
   _ = (g.t : ℝ) * (2 : ℝ) ^ g.qa * qH ^ rH := by simp [mul_assoc]

theorem qfu {g : qg} {m gsz w : ℕ}
   {p₀ : ℝ} (hp0 : 0 <= p₀) (hp1 : p₀ <= 1) (hbp : (g.b : ℝ) * p₀ <= 1 / 2)
   (rC : ℕ) :
   qb p₀ (fun T : Finset (qe g m gsz w) =>
     rC <= (Finset.univ.filter fun pj : Fin g.t × Fin g.qa =>
       qam T pj.1 pj.2).card) <=
     (2 : ℝ) ^ (g.t * g.qa) * ((1 / 2 : ℝ) ^ w) ^ rC := by
 let copySupp : Fin g.t -> Fin g.qa -> Fin w -> Finset (qe g m gsz w) :=
   fun p j k => Finset.univ.image fun c : Fin g.b => Sum.inr (.priv p j k, c)
 have hcopy_prob : ∀ p j k,
     qb p₀ (fun T : Finset (qe g m gsz w) => qbs T p j k) <=
       1 / 2 := by
   intro p j k
   have h := qb6 hp0 hp1 (copySupp p j k)
   have hcard : (copySupp p j k).card = g.b := by
     rw [Finset.card_image_of_injective]
     · simp
     · intro c₁ c₂ heq; injection heq with h'; exact (Prod.mk.inj h').2
   rw [hcard] at h
   have hev : (fun T : Finset (qe g m gsz w) => qbs T p j k) =
       (fun T => ∃ x ∈ copySupp p j k, x ∈ T) := by
     funext T; apply propext
     constructor
     · rintro ⟨c, hc⟩; exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ c), hc⟩
     · rintro ⟨x, hx, hxT⟩; obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx; exact ⟨c, hxT⟩
   rw [hev]
   exact h.trans hbp
 have hcl_prob : ∀ pj : Fin g.t × Fin g.qa,
     qb p₀ (fun T : Finset (qe g m gsz w) =>
       qam T pj.1 pj.2) <= (1 / 2 : ℝ) ^ w := by
   rintro ⟨p, j⟩
   have h := qa3 p₀ (Finset.univ : Finset (Fin w))
     (fun k => copySupp p j k) (fun k T => qbs T p j k)
     (by
       intro k₁ _ k₂ _ hne
       change Disjoint _ _; rw [Finset.disjoint_left]
       intro u h₁ h₂
       obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp h₁
       obtain ⟨c₂, _, heq⟩ := Finset.mem_image.mp h₂
       injection heq with h'
       have hnm := (Prod.mk.inj h').1
       injection hnm with _ _ hk
       exact hne hk.symm)
     (by
       intro k _ T
       simp only [qbs, Finset.mem_inter]
       constructor
       · rintro ⟨c, hc⟩; exact ⟨c, hc, Finset.mem_image_of_mem _ (Finset.mem_univ c)⟩
       · rintro ⟨c, hc, _⟩; exact ⟨c, hc⟩)
   have hev : (fun T : Finset (qe g m gsz w) => qam T p j) =
       (fun T => ∀ k ∈ (Finset.univ : Finset (Fin w)), qbs T p j k) := by
     funext T; simp [qam]
   rw [hev, h]
   simpa using qe7 Finset.univ
     (fun k => qb p₀ (fun T => qbs T p j k)) (1 / 2)
     (fun k _ => (qx p₀ hp0 hp1).qbf _)
     (fun k _ => hcopy_prob p j k)
 let clSupp : Fin g.t × Fin g.qa -> Finset (qe g m gsz w) :=
   fun pj => Finset.univ.biUnion fun k : Fin w => copySupp pj.1 pj.2 k
 have h := qap
   (X := qe g m gsz w) hp0 hp1
   (Finset.univ : Finset (Fin g.t × Fin g.qa))
   clSupp (fun pj T => qam T pj.1 pj.2)
   (by
     rintro ⟨p₁, j₁⟩ _ ⟨p₂, j₂⟩ _ hne
     change Disjoint _ _; rw [Finset.disjoint_left]
     intro u h₁ h₂
     obtain ⟨k₁, _, h₁⟩ := Finset.mem_biUnion.mp h₁
     obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp h₁
     obtain ⟨k₂, _, h₂⟩ := Finset.mem_biUnion.mp h₂
     obtain ⟨c₂, _, heq⟩ := Finset.mem_image.mp h₂
     injection heq with h'
     have hnm := (Prod.mk.inj h').1
     injection hnm with hp hj _
     exact hne (Prod.ext hp.symm hj.symm))
   (by
     rintro ⟨p, j⟩ _ T
     simp only [qam, qbs, Finset.mem_inter]
     constructor
     · intro h k; obtain ⟨c, hc⟩ := h k
       exact ⟨c, hc, Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k,
         Finset.mem_image_of_mem _ (Finset.mem_univ c)⟩⟩
     · intro h k; obtain ⟨c, hc, _⟩ := h k; exact ⟨c, hc⟩)
   rC (by positivity) (fun pj _ => hcl_prob pj)
 simpa [Fintype.card_prod] using h

theorem qgv {g : qg} {m gsz w : ℕ}
   {p₀ : ℝ} (hp0 : 0 <= p₀) (hp1 : p₀ <= 1) (hbp : (g.b : ℝ) * p₀ <= 1 / 2)
   (rS : ℕ) :
   qb p₀ (fun T : Finset (qe g m gsz w) =>
     rS <= (Finset.univ.filter fun p : Fin g.t => qaq T p).card) <=
     (2 : ℝ) ^ g.t * ((1 / 2 : ℝ) ^ (g.qa * w)) ^ rS := by
 let copySupp : Fin g.t -> Fin g.qa × Fin w -> Finset (qe g m gsz w) :=
   fun p ik => Finset.univ.image fun c : Fin g.b => Sum.inr (.sel p ik.1 ik.2, c)
 have hcopy_prob : ∀ p ik,
     qb p₀ (fun T : Finset (qe g m gsz w) => qb0 T p ik) <=
       1 / 2 := by
   intro p ik
   have h := qb6 hp0 hp1 (copySupp p ik)
   have hcard : (copySupp p ik).card = g.b := by
     rw [Finset.card_image_of_injective]
     · simp
     · intro c₁ c₂ heq; injection heq with h'; exact (Prod.mk.inj h').2
   rw [hcard] at h
   have hev : (fun T : Finset (qe g m gsz w) => qb0 T p ik) =
       (fun T => ∃ x ∈ copySupp p ik, x ∈ T) := by
     funext T; apply propext
     constructor
     · rintro ⟨c, hc⟩; exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ c), hc⟩
     · rintro ⟨x, hx, hxT⟩; obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx; exact ⟨c, hxT⟩
   rw [hev]
   exact h.trans hbp
 have hpl_prob : ∀ p : Fin g.t,
     qb p₀ (fun T : Finset (qe g m gsz w) =>
       qaq T p) <= (1 / 2 : ℝ) ^ (g.qa * w) := by
   intro p
   have h := qa3 p₀
     (Finset.univ : Finset (Fin g.qa × Fin w))
     (fun ik => copySupp p ik) (fun ik T => qb0 T p ik)
     (by
       rintro ⟨i₁, k₁⟩ _ ⟨i₂, k₂⟩ _ hne
       change Disjoint _ _; rw [Finset.disjoint_left]
       intro u h₁ h₂
       obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp h₁
       obtain ⟨c₂, _, heq⟩ := Finset.mem_image.mp h₂
       injection heq with h'
       have hnm := (Prod.mk.inj h').1
       injection hnm with _ hi hk
       exact hne (Prod.ext hi.symm hk.symm))
     (by
       intro ik _ T
       simp only [qb0, Finset.mem_inter]
       constructor
       · rintro ⟨c, hc⟩; exact ⟨c, hc, Finset.mem_image_of_mem _ (Finset.mem_univ c)⟩
       · rintro ⟨c, hc, _⟩; exact ⟨c, hc⟩)
   have hev : (fun T : Finset (qe g m gsz w) => qaq T p) =
       (fun T => ∀ ik ∈ (Finset.univ : Finset (Fin g.qa × Fin w)), qb0 T p ik) := by
     funext T; simp [qaq]
   rw [hev, h]
   simpa [Fintype.card_prod] using qe7 Finset.univ
     (fun ik => qb p₀ (fun T => qb0 T p ik)) (1 / 2)
     (fun ik _ => (qx p₀ hp0 hp1).qbf _)
     (fun ik _ => hcopy_prob p ik)
 let plSupp : Fin g.t -> Finset (qe g m gsz w) :=
   fun p => Finset.univ.biUnion fun ik : Fin g.qa × Fin w => copySupp p ik
 have h := qap
   (X := qe g m gsz w) hp0 hp1
   (Finset.univ : Finset (Fin g.t))
   plSupp (fun p T => qaq T p)
   (by
     intro p₁ _ p₂ _ hne
     change Disjoint _ _; rw [Finset.disjoint_left]
     intro u h₁ h₂
     obtain ⟨ik₁, _, h₁⟩ := Finset.mem_biUnion.mp h₁
     obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp h₁
     obtain ⟨ik₂, _, h₂⟩ := Finset.mem_biUnion.mp h₂
     obtain ⟨c₂, _, heq⟩ := Finset.mem_image.mp h₂
     injection heq with h'
     have hnm := (Prod.mk.inj h').1
     injection hnm with hp _ _
     exact hne hp.symm)
   (by
     intro p _ T
     simp only [qaq, qb0, Finset.mem_inter]
     constructor
     · intro h ik; obtain ⟨c, hc⟩ := h ik
       exact ⟨c, hc, Finset.mem_biUnion.mpr ⟨ik, Finset.mem_univ ik,
         Finset.mem_image_of_mem _ (Finset.mem_univ c)⟩⟩
     · intro h ik; obtain ⟨c, hc, _⟩ := h ik; exact ⟨c, hc⟩)
   rS (by positivity) (fun p _ => hpl_prob p)
 simpa using h

theorem qfj {g : qg} {m gsz w : ℕ}
   (hm : 0 < m) (hgsz : 0 < gsz)
   (F : SimpleGraph (qi g.b m (fun _ => gsz)))
   (idx : qa5 g) {p qF : ℝ} (hp0 : 0 < p) (hp1 : p <= 1)
   (hqF : qb p (Hits F) <= qF)
   (htail : (g.b : ℝ) * Real.exp (-((m : ℝ) * p) / 8) +
     (g.b : ℝ) * Real.exp (-((gsz : ℝ) * p) / 8) <= 1 / 2)
   (T : Finset (qe g m gsz w)) (rB : ℕ) :
   (qd.pi (fun _ : Fin g.t × Fin g.qa =>
       qd.uniform (ql g.b m (fun _ => gsz)))).prob
     (fun ω => rB <= (Finset.univ.filter fun pj : Fin g.t × Fin g.qa =>
       qbj F (p / 16) T pj.1 (idx.pt pj.1 pj.2) (ω pj)).card) <=
     (2 : ℝ) ^ (g.t * g.qa) * (2 * qF) ^ rB := by
 have hqF0 : 0 <= qF := le_trans ((qx p hp0.le hp1).qbf _) hqF
 have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
 have hgszR : (0 : ℝ) < (gsz : ℝ) := Nat.cast_pos.mpr hgsz
 have h := qci
   (fun _ : Fin g.t × Fin g.qa => qd.uniform (ql g.b m (fun _ => gsz)))
   (Finset.univ : Finset (Fin g.t × Fin g.qa))
   (fun pj σ => qbj F (p / 16) T pj.1 (idx.pt pj.1 pj.2) σ)
   rB (q := 2 * qF) (by positivity) ?_
 · simpa [Fintype.card_prod] using h
 · rintro ⟨q, j⟩ _
   let μσ := qd.uniform (ql g.b m (fun _ => gsz))
   by_cases hhv : qai (p / 16) T q (idx.pt q j)
   · have h0 : μσ.prob (fun σ => qbj F (p / 16) T q (idx.pt q j) σ) <= 0 := by
       refine (μσ.q4 (Q := fun _ => False) fun σ hσ => hσ.1 hhv).trans_eq ?_
       exact qg1 μσ
     linarith
   · have hL : ∀ c : Fin g.b, ((qan T (idx.pt q j) c).card : ℝ) < (m : ℝ) * p / 2 := by
       intro c
       have hnot : ¬ (4 * ((m : ℝ) * (p / 16)) <= ((qan T (idx.pt q j) c).card : ℝ)) :=
         fun hc => hhv (Or.inl ⟨c, hc⟩)
       have hlt : ((qan T (idx.pt q j) c).card : ℝ) < 4 * ((m : ℝ) * (p / 16)) :=
         lt_of_not_ge hnot
       have hmp : 0 < (m : ℝ) * p := mul_pos hmR hp0
       linarith
     have hG : ∀ c : Fin g.b,
         ((qaj T q (idx.pt q j) c).card : ℝ) < (gsz : ℝ) * p / 2 := by
       intro c
       have hnot : ¬ (4 * ((gsz : ℝ) * (p / 16)) <=
           ((qaj T q (idx.pt q j) c).card : ℝ)) :=
         fun hc => hhv (Or.inr ⟨c, hc⟩)
       have hlt : ((qaj T q (idx.pt q j) c).card : ℝ) < 4 * ((gsz : ℝ) * (p / 16)) :=
         lt_of_not_ge hnot
       have hgp : 0 < (gsz : ℝ) * p := mul_pos hgszR hp0
       linarith
     have hb := qds F hp0.le hp1
       (qan T (idx.pt q j)) (qaj T q (idx.pt q j))
       hL hG (by simpa [Finset.sum_const, nsmul_eq_mul] using htail)
     exact (μσ.q4 fun σ hσ => hσ.2).trans (hb.trans (by linarith))

def qbm {g : qg} {m gsz : ℕ} (idx : qa5 g)
   (ω : Fin g.t × Fin g.qa -> ql g.b m (fun _ => gsz))
   (p : Fin g.t) (x : g.Pt) : ql g.b m (fun _ => gsz) :=
 if hx : g.isBlock p x then
   ω (p, Classical.choose (idx.surj p x hx))
 else
   ⟨fun _ => 1, fun _ => 1⟩

private theorem qhm {g : qg} {m gsz : ℕ} (idx : qa5 g)
   (ω : Fin g.t × Fin g.qa -> ql g.b m (fun _ => gsz))
   (p : Fin g.t) (j : Fin g.qa) :
   qbm idx ω p (idx.pt p j) = ω (p, j) := by
 have hx : g.isBlock p (idx.pt p j) := idx.isBlock p j
 simp only [qbm, hx, ↓reduceDIte]
 have heq : Classical.choose (idx.surj p (idx.pt p j) hx) = j :=
   idx.inj p _ j (Classical.choose_spec (idx.surj p (idx.pt p j) hx))
 rw [heq]

theorem qf7 {g : qg} {m gsz w : ℕ}
   (ht : 0 < g.t) (hm : 0 < m) (hgsz : 0 < gsz)
   {F : SimpleGraph (qi g.b m (fun _ => gsz))} (hF : qu F)
   (idx : qa5 g) (Hidx : SimpleGraph (Fin g.qa))
   {Da p qH qF : ℝ} (hDa : 0 < Da) (hTau : qcl Hidx Da)
   (hp0 : 0 < p) (hp1 : p <= 1) (hbp : (g.b : ℝ) * (p / 16) <= 1 / 2)
   (hqH : (g.b : ℝ) * Real.exp (-((m : ℝ) * (p / 16))) +
     (g.b : ℝ) * Real.exp (-((gsz : ℝ) * (p / 16))) <= qH)
   (hqF : qb p (Hits F) <= qF)
   (htail : (g.b : ℝ) * Real.exp (-((m : ℝ) * p) / 8) +
     (g.b : ℝ) * Real.exp (-((gsz : ℝ) * p) / 8) <= 1 / 2) :
   ∃ π : Fin g.t -> g.Pt -> ql g.b m (fun _ => gsz),
     qb (p / 16) (Hits (qas (w := w) F π idx Hidx)) <=
       (g.t : ℝ) * (2 : ℝ) ^ g.qa * qH ^ ⌈Da / 4⌉₊ +
       (2 : ℝ) ^ (g.t * g.qa) * ((1 / 2 : ℝ) ^ w) ^ ⌈(g.t : ℝ) * Da / 16⌉₊ +
       (2 : ℝ) ^ g.t * ((1 / 2 : ℝ) ^ (g.qa * w)) ^ ⌈(g.t : ℝ) / 4⌉₊ +
       (2 : ℝ) ^ (g.t * g.qa) * (2 * qF) ^ ⌈(g.t : ℝ) * Da / 16⌉₊ := by
 have hp₀0 : 0 <= p / 16 := by linarith
 have hp₀1 : p / 16 <= 1 := by linarith
 have hqF0 : 0 <= qF := le_trans ((qx p hp0.le hp1).qbf _) hqF
 let rH := ⌈Da / 4⌉₊
 let rC := ⌈(g.t : ℝ) * Da / 16⌉₊
 let rS := ⌈(g.t : ℝ) / 4⌉₊
 let V := qe g m gsz w
 let Ω := Fin g.t × Fin g.qa -> ql g.b m (fun _ => gsz)
 let μ : qd Ω := qd.pi fun _ => qd.uniform (ql g.b m (fun _ => gsz))
 let ν : qd (Finset V) := qx (X := V) (p / 16) hp₀0 hp₀1
 let E1 : Finset V -> Prop := fun T =>
   ∃ q : Fin g.t, rH <= (Finset.univ.filter fun j : Fin g.qa =>
     qai (p / 16) T q (idx.pt q j)).card
 let E2 : Finset V -> Prop := fun T =>
   rC <= (Finset.univ.filter fun pj : Fin g.t × Fin g.qa =>
     qam T pj.1 pj.2).card
 let E3 : Finset V -> Prop := fun T =>
   rS <= (Finset.univ.filter fun q : Fin g.t => qaq T q).card
 let Bad : Finset V -> Prop := fun T => (E1 T ∨ E2 T) ∨ E3 T
 have hBad : ν.prob Bad <=
     (g.t : ℝ) * (2 : ℝ) ^ g.qa * qH ^ rH +
     (2 : ℝ) ^ (g.t * g.qa) * ((1 / 2 : ℝ) ^ w) ^ rC +
     (2 : ℝ) ^ g.t * ((1 / 2 : ℝ) ^ (g.qa * w)) ^ rS := by
   refine (qcz ν (fun T => E1 T ∨ E2 T) E3).trans ?_
   refine add_le_add ((qcz ν E1 E2).trans ?_) ?_
   · exact add_le_add (qh5 idx hp₀0 hp₀1 hqH rH)
       (qfu hp₀0 hp₀1 hbp rC)
   · exact qgv hp₀0 hp₀1 hbp rS
 have hGood : ∀ T : Finset V, ¬ Bad T ->
     μ.prob (fun ω => Hits (qas (w := w) F (qbm idx ω) idx Hidx) T) <=
       (2 : ℝ) ^ (g.t * g.qa) * (2 * qF) ^ rC := by
   intro T hnBad
   have hn1 : ¬ E1 T := fun h => hnBad (Or.inl (Or.inl h))
   have hn2 : ¬ E2 T := fun h => hnBad (Or.inl (Or.inr h))
   have hn3 : ¬ E3 T := fun h => hnBad (Or.inr h)
   refine (μ.q4 fun ω hhit => ?_).trans
     (qfj hm hgsz F idx hp0 hp1 hqF htail T rC)
   by_contra hn4
   have h4lt : ((Finset.univ.filter fun pj : Fin g.t × Fin g.qa =>
       qbj F (p / 16) T pj.1 (idx.pt pj.1 pj.2) (ω pj)).card : ℝ) <
       (g.t : ℝ) * Da / 16 := Nat.lt_ceil.mp (lt_of_not_ge hn4)
   have h2lt : ((Finset.univ.filter fun pj : Fin g.t × Fin g.qa =>
       qam T pj.1 pj.2).card : ℝ) < (g.t : ℝ) * Da / 16 :=
     Nat.lt_ceil.mp (lt_of_not_ge hn2)
   have h3lt : ((Finset.univ.filter fun q : Fin g.t => qaq T q).card : ℝ) <
       (g.t : ℝ) / 4 := Nat.lt_ceil.mp (lt_of_not_ge hn3)
   have hB1 : ((Finset.univ.filter fun q : Fin g.t =>
       Da / 4 <= ((Finset.univ.filter fun j : Fin g.qa =>
         qbj F (p / 16) T q (idx.pt q j) (ω (q, j))).card : ℝ)).card : ℝ) <
       (g.t : ℝ) / 4 := by
     refine qcu _ (by linarith) ?_
     rw [<- Nat.cast_sum, <- qdk]
     linarith
   have hB2 : ((Finset.univ.filter fun q : Fin g.t =>
       Da / 4 <= ((Finset.univ.filter fun j : Fin g.qa =>
         qam T q j).card : ℝ)).card : ℝ) < (g.t : ℝ) / 4 := by
     refine qcu _ (by linarith) ?_
     rw [<- Nat.cast_sum, <- qdk]
     linarith
   obtain ⟨q₀, hq1, hq2, hq3⟩ := qez ht hB1 hB2 h3lt
   have hq_sel : ¬ qaq T q₀ := fun h =>
     hq3 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
   simp only [qaq, not_forall] at hq_sel
   obtain ⟨⟨i₀, k₀⟩, hik₀⟩ := hq_sel
   have hsel_ok : ∀ c : Fin g.b, (Sum.inr (.sel q₀ i₀ k₀, c) : V) ∉ T := fun c hc =>
     hik₀ ⟨c, hc⟩
   let Hp : Finset (Fin g.qa) :=
     Finset.univ.filter fun j => qai (p / 16) T q₀ (idx.pt q₀ j)
   let Np : Finset (Fin g.qa) :=
     Finset.univ.filter fun j => qbj F (p / 16) T q₀ (idx.pt q₀ j) (ω (q₀, j))
   let Cp : Finset (Fin g.qa) :=
     Finset.univ.filter fun j => qam T q₀ j
   have hHp_lt : (Hp.card : ℝ) < Da / 4 :=
     Nat.lt_ceil.mp (lt_of_not_ge fun h => hn1 ⟨q₀, h⟩)
   have hNp_lt : (Np.card : ℝ) < Da / 4 :=
     lt_of_not_ge fun h => hq1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
   have hCp_lt : (Cp.card : ℝ) < Da / 4 :=
     lt_of_not_ge fun h => hq2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
   let U : Finset (Fin g.qa) := Hp ∪ (Np ∪ Cp)
   have hU_lt : (U.card : ℝ) < Da := by
     have hc : U.card <= Hp.card + (Np.card + Cp.card) :=
       (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
     have hcR := Nat.cast_le (α := ℝ).mpr hc
     push_cast at hcR
     linarith
   have hU_nhit : ¬ Hits Hidx U := fun h => lt_asymm (hTau U h) hU_lt
   simp only [Hits, not_forall] at hU_nhit
   obtain ⟨J, hJ, hJ_not⟩ := hU_nhit
   have hJ_disj : ∀ j ∈ J, j ∉ U := fun j hjJ hjU => hJ_not ⟨j, hjJ, hjU⟩
   have hpriv_ok : ∀ j ∈ J, ∃ k : Fin w, ∀ c : Fin g.b, (Sum.inr (.priv q₀ j k, c) : V) ∉ T := by
     intro j hjJ
     have hnC : ¬ qam T q₀ j := fun hc =>
       hJ_disj j hjJ (Finset.mem_union_right _ (Finset.mem_union_right _
         (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)))
     simp only [qam, not_forall] at hnC
     obtain ⟨k, hk⟩ := hnC
     exact ⟨k, fun c hc => hk ⟨c, hc⟩⟩
   have hblk_ok : ∀ j ∈ J, ∃ M : Finset (qi g.b m (fun _ => gsz)),
       MIS F M ∧ ∀ u ∈ M,
         (Sum.inl (g.qm q₀ (idx.pt q₀ j)
           (qbm idx ω q₀ (idx.pt q₀ j)) u) : V) ∉ T := by
     intro j hjJ
     have hnH : ¬ qai (p / 16) T q₀ (idx.pt q₀ j) := fun hc =>
       hJ_disj j hjJ (Finset.mem_union_left _
         (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩))
     have hnN : ¬ qbj F (p / 16) T q₀ (idx.pt q₀ j) (ω (q₀, j)) := fun hc =>
       hJ_disj j hjJ (Finset.mem_union_right _ (Finset.mem_union_left _
         (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)))
     have hnF : ¬ Hits F (qaa (ω (q₀, j))
         (qan T (idx.pt q₀ j)) (qaj T q₀ (idx.pt q₀ j))) :=
       fun h => hnN ⟨hnH, h⟩
     let Tgrid : Finset (g.qh m (fun _ => gsz)) :=
       Finset.univ.filter fun v => (Sum.inl v : V) ∈ T
     have hpb := qcd g q₀ (idx.pt q₀ j) (ω (q₀, j)) Tgrid
     have hL_eq : (fun c => Finset.univ.filter fun i =>
           qg.qh.leaf (idx.pt q₀ j) c i ∈ Tgrid) =
         qan T (idx.pt q₀ j) := by
       funext c; ext i; simp [Tgrid, qan]
     have hG_eq : (fun c => Finset.univ.filter fun i =>
           qg.qh.guard c (g.guardPt q₀ (idx.pt q₀ j) c)
             (g.binFin q₀ (idx.pt q₀ j)) i ∈ Tgrid) =
         qaj T q₀ (idx.pt q₀ j) := by
       funext c; ext i; simp [Tgrid, qaj]
     rw [hL_eq, hG_eq] at hpb
     rw [<- hpb] at hnF
     simp only [Hits, not_forall] at hnF
     obtain ⟨M, hM_mis, hM_not⟩ := hnF
     refine ⟨M, hM_mis, fun u huM huT => ?_⟩
     rw [qhm] at huT
     exact hM_not ⟨u, huM, Finset.mem_filter.mpr
       ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huT⟩⟩⟩
   obtain ⟨S, hS_mis, hS_disj⟩ := qd5 hF (qbm idx ω)
     idx Hidx T q₀ i₀ k₀ hsel_ok J hJ hpriv_ok hblk_ok
   obtain ⟨v, hvS, hvT⟩ := hhit S hS_mis
   exact Finset.disjoint_left.mp hS_disj hvS hvT
 obtain ⟨ω, hω⟩ := qet μ ν
   (fun ω T => Hits (qas (w := w) F (qbm idx ω) idx Hidx) T)
   Bad (by positivity) hBad hGood
 exact ⟨qbm idx ω, hω⟩

end

end JSP496

end

section

namespace JSP496

open scoped BigOperators
open Filter

def forestW (b : ℕ) : ℕ -> ℕ
 | 0 => 1
 | k + 1 => ((b ^ 6) ^ k + (k + 1) ^ 2 - 1) / (k + 1) ^ 2

private lemma qhe (a q : ℕ) (hq : 0 < q) : a <= ((a + q - 1) / q) * q := by
 have h := Nat.div_add_mod (a + q - 1) q
 have hm := Nat.mod_lt (a + q - 1) hq
 rw [mul_comm] at h
 omega

private lemma qhc (a q : ℕ) (hq : 0 < q) : ((a + q - 1) / q) * q < a + q := by
 have h := Nat.div_add_mod (a + q - 1) q
 rw [mul_comm] at h
 omega

theorem qbw (b k : ℕ) :
   (b ^ 6) ^ k <= forestW b (k + 1) * (k + 1) ^ 2 := by
 simpa [forestW] using qhe ((b ^ 6) ^ k) ((k + 1) ^ 2) (by positivity)

theorem qf5 (b k : ℕ) :
   forestW b (k + 1) * (k + 1) ^ 2 < (b ^ 6) ^ k + (k + 1) ^ 2 := by
 simpa [forestW] using qhc ((b ^ 6) ^ k) ((k + 1) ^ 2) (by positivity)

theorem qia (b j : ℕ) (hb : 1 <= b) : 1 <= forestW b j := by
 cases j with
 | zero => simp [forestW]
 | succ k =>
   have h1 : 1 <= (b ^ 6) ^ k := one_le_pow₀ (one_le_pow₀ hb)
   have h2 : (b ^ 6) ^ k <= forestW b (k + 1) * (k + 1) ^ 2 := qbw b k
   by_contra h0
   have : forestW b (k + 1) = 0 := by omega
   simp [this] at h2
   omega

private lemma qi2 (k : ℕ) : (k + 1) ^ 3 <= 64 ^ k := by
 induction k with
 | zero => norm_num
 | succ k ih =>
   have h1 : (k + 2) <= 2 * (k + 1) := by omega
   calc (k + 1 + 1) ^ 3 <= (2 * (k + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
     _ = 8 * (k + 1) ^ 3 := by ring
     _ <= 64 * (k + 1) ^ 3 := by omega
     _ <= 64 * 64 ^ k := Nat.mul_le_mul_left 64 ih
     _ = 64 ^ (k + 1) := by ring

theorem qie (b j : ℕ) (hb : 2 <= b) : j <= forestW b j := by
 cases j with
 | zero => simp [forestW]
 | succ k =>
   have h64 : 64 <= b ^ 6 := by
     calc 64 = 2 ^ 6 := by norm_num
       _ <= b ^ 6 := Nat.pow_le_pow_left hb 6
   have hcube : (k + 1) * (k + 1) ^ 2 <= (b ^ 6) ^ k := by
     calc (k + 1) * (k + 1) ^ 2 = (k + 1) ^ 3 := by ring
       _ <= 64 ^ k := qi2 k
       _ <= (b ^ 6) ^ k := Nat.pow_le_pow_left h64 k
   have hge := qbw b k
   exact Nat.le_of_mul_le_mul_right (hcube.trans hge) (by positivity)

theorem qi7 (b j : ℕ) (hb : 2 <= b) : max 1 j <= forestW b j :=
 max_le (qia b j (by omega)) (qie b j hb)

theorem qgz (b k : ℕ) :
   (forestW b (k + 1) : ℝ) <=
     (((b ^ 6 : ℕ) : ℝ) ^ k) / (((k + 1 : ℕ) : ℝ) ^ 2) + 1 := by
 have hlt : (forestW b (k + 1) : ℝ) * (((k + 1 : ℕ) : ℝ) ^ 2) <
     (((b ^ 6 : ℕ) : ℝ) ^ k) + (((k + 1 : ℕ) : ℝ) ^ 2) := by
   exact_mod_cast qf5 b k
 have hpos : (0 : ℝ) < (((k + 1 : ℕ) : ℝ) ^ 2) := by positivity
 have hlt2 : (forestW b (k + 1) : ℝ) <
     (((b ^ 6 : ℕ) : ℝ) ^ k) / (((k + 1 : ℕ) : ℝ) ^ 2) + 1 := by
   rw [div_add_one hpos.ne', lt_div_iff₀ hpos]
   exact hlt
 exact hlt2.le

private lemma qgm (n : ℕ) :
   ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / ((j : ℝ) * ((j : ℝ) + 1)) = 1 - 1 / ((n : ℝ) + 1) := by
 induction n with
 | zero => simp
 | succ n ih =>
   have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
     ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
   rw [hIcc, Finset.sum_insert (by simp), ih]
   push_cast
   field_simp
   ring

theorem qdt (n : ℕ) :
   ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / (((j + 1 : ℕ) : ℝ) ^ 2) <= 1 := by
 have h1 : ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / (((j + 1 : ℕ) : ℝ) ^ 2) <=
     ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / ((j : ℝ) * ((j : ℝ) + 1)) := by
   apply Finset.sum_le_sum
   intro j hj
   have hj1 : (1 : ℝ) <= (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
   have hpos : (0 : ℝ) < (j : ℝ) * ((j : ℝ) + 1) := by positivity
   apply one_div_le_one_div_of_le hpos
   push_cast; nlinarith
 refine h1.trans ?_
 rw [qgm]
 have : (0 : ℝ) <= 1 / ((n : ℝ) + 1) := by positivity
 linarith

theorem qh9 (n : ℕ) :
   ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / ((j : ℝ) ^ 2) <= 2 := by
 cases n with
 | zero => norm_num
 | succ n =>
   have hsplit : ∑ j ∈ Finset.Icc 1 (n + 1), (1 : ℝ) / ((j : ℝ) ^ 2) =
       1 + ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / (((j + 1 : ℕ) : ℝ) ^ 2) := by
     have hIcc : Finset.Icc 1 (n + 1) = insert 1 ((Finset.Icc 1 n).image (· + 1)) := by
       ext x
       simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
       constructor
       · intro hx
         by_cases hx1 : x = 1
         · exact Or.inl hx1
         · exact Or.inr ⟨x - 1, by omega, by omega⟩
       · rintro (rfl | ⟨y, hy, rfl⟩) <;> omega
     rw [hIcc, Finset.sum_insert (by simp), Finset.sum_image (by intro a _ b _ h; dsimp at h; omega)]
     norm_num
   rw [hsplit]
   linarith [qdt n]

theorem qgc {D : ℝ} (hD : 2 <= D) (n : ℕ) :
   ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / D ^ j <= 2 / D := by
 have hDpos : 0 < D := by linarith
 have hgeom : (1 - 1 / D) * ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / D ^ j =
     1 / D - 1 / D ^ (n + 1) := by
   induction n with
   | zero => simp
   | succ n ih =>
     have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
       ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
     rw [hIcc, Finset.sum_insert (by simp), mul_add, ih]
     field_simp
     ring
 have hhalf : (1 / 2 : ℝ) <= 1 - 1 / D := by
   have : 1 / D <= 1 / 2 := one_div_le_one_div_of_le (by norm_num) hD
   linarith
 have hnn : 0 <= ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / D ^ j :=
   Finset.sum_nonneg fun _ _ => by positivity
 have h1 : (1 / 2 : ℝ) * ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / D ^ j <= 1 / D := by
   have h2 : (0 : ℝ) <= 1 / D ^ (n + 1) := by positivity
   nlinarith
 have : (2 : ℝ) * (1 / D) = 2 / D := by ring
 linarith

private lemma exp_one_lt_three : Real.exp 1 < 3 := by
 linarith [Real.exp_one_lt_d9]

private lemma qd3 {b : ℕ} (hb : 3 <= b) : Real.exp 1 <= (b : ℝ) := by
 have : (3 : ℝ) <= (b : ℝ) := by exact_mod_cast hb
 linarith [exp_one_lt_three]

structure q3 (b : ℕ) (z : ℝ) where
 hb : 1000 <= b
 hz : (b : ℝ) ^ 100 <= z
 h : ℕ
 R : ℕ
 hh_lo : (b : ℝ) ^ 10 * (((h + 1 : ℕ) : ℝ) ^ 6) * (((b ^ 6 : ℕ) : ℝ) ^ h) <= z
 hh_hi : z < (b : ℝ) ^ 10 * (((h + 2 : ℕ) : ℝ) ^ 6) * (((b ^ 6 : ℕ) : ℝ) ^ (h + 1))
 hR_eq : R = Nat.floor (z / (((b ^ 6 : ℕ) : ℝ) ^ h))

namespace q3

variable {b : ℕ} {z : ℝ} (P : q3 b z)

def m : ℕ := P.R * (b ^ 6) ^ P.h
def r (j : ℕ) : ℕ := P.R * (b ^ 6) ^ (P.h - j)
def K (j : ℕ) : ℕ := P.r j / (b * (j + 1) ^ 2)
def cap (j : ℕ) : ℕ := P.r j / (b ^ 3 * (j + 1) ^ 5)
noncomputable def aReal (j : ℕ) : ℝ := (P.r j : ℝ) / ((b : ℝ) ^ 3 * ((j + 1 : ℕ) : ℝ) ^ 5)
def w (_ : q3 b z) (j : ℕ) : ℕ := forestW b j
def g : ℕ := 16 * ∑ j ∈ Finset.Icc 1 P.h, P.r j * P.w j

theorem qef : 10 <= P.h := by
 by_contra hlt
 have hle : P.h + 1 <= 10 := by omega
 have hb' := P.hb
 have h11 : (11 : ℝ) ^ 6 <= (b : ℝ) ^ 30 := by
   have : (11 : ℕ) ^ 6 <= 1000 ^ 3 := by norm_num
   have h1 : (1000 : ℕ) ^ 3 <= 1000 ^ 30 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
   have h2 : (1000 : ℕ) ^ 30 <= b ^ 30 := Nat.pow_le_pow_left hb' 30
   exact_mod_cast (this.trans h1).trans h2
 have hbd : (b : ℝ) ^ 10 * (((P.h + 2 : ℕ) : ℝ) ^ 6) * (((b ^ 6 : ℕ) : ℝ) ^ (P.h + 1)) <=
     (b : ℝ) ^ 100 := by
   have hp1 : (((P.h + 2 : ℕ) : ℝ) ^ 6) <= (11 : ℝ) ^ 6 := by
     exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show P.h + 2 <= 11 by omega)) 6
   have hD1 : (1 : ℝ) <= ((b ^ 6 : ℕ) : ℝ) := by
     exact_mod_cast one_le_pow₀ (show 1 <= b by omega)
   have hp2 : (((b ^ 6 : ℕ) : ℝ) ^ (P.h + 1)) <= (((b ^ 6 : ℕ) : ℝ) ^ 10) :=
     pow_le_pow_right₀ hD1 hle
   calc (b : ℝ) ^ 10 * (((P.h + 2 : ℕ) : ℝ) ^ 6) * (((b ^ 6 : ℕ) : ℝ) ^ (P.h + 1))
       <= (b : ℝ) ^ 10 * (11 : ℝ) ^ 6 * (((b ^ 6 : ℕ) : ℝ) ^ 10) := by
         gcongr
     _ <= (b : ℝ) ^ 10 * (b : ℝ) ^ 30 * (b : ℝ) ^ 60 := by
         push_cast
         rw [show ((b : ℝ) ^ 6) ^ 10 = (b : ℝ) ^ 60 by ring]
         gcongr
     _ = (b : ℝ) ^ 100 := by ring
 linarith [P.hh_hi, P.hz]

theorem D_pos : (0 : ℝ) < ((b ^ 6 : ℕ) : ℝ) ^ P.h := by
 have hb0 : 0 < b := lt_of_lt_of_le (by norm_num) P.hb; positivity

theorem R_ge : b ^ 10 * (P.h + 1) ^ 6 <= P.R := by
 rw [P.hR_eq]
 apply Nat.le_floor
 rw [le_div_iff₀ P.D_pos]
 exact_mod_cast P.hh_lo

theorem R_lt : P.R < b ^ 16 * (P.h + 2) ^ 6 := by
 rw [P.hR_eq]
 apply (Nat.floor_lt ?_).mpr
 · rw [div_lt_iff₀ P.D_pos]
   calc z < (b : ℝ) ^ 10 * (((P.h + 2 : ℕ) : ℝ) ^ 6) * (((b ^ 6 : ℕ) : ℝ) ^ (P.h + 1)) := P.hh_hi
     _ = ((b ^ 16 * (P.h + 2) ^ 6 : ℕ) : ℝ) * (((b ^ 6 : ℕ) : ℝ) ^ P.h) := by
         push_cast; ring
 · have hb0 : (0 : ℝ) <= (b : ℝ) ^ 100 := by positivity
   exact div_nonneg (hb0.trans P.hz) P.D_pos.le

theorem R_pos : 0 < P.R := by
 have hb0 : 0 < b := lt_of_lt_of_le (by norm_num) P.hb
 exact lt_of_lt_of_le (Nat.mul_pos (pow_pos hb0 10) (pow_pos (Nat.succ_pos P.h) 6)) P.R_ge

theorem m_pos : 0 < P.m := by
 have hb0 : 0 < b := lt_of_lt_of_le (by norm_num) P.hb
 exact Nat.mul_pos P.R_pos (pow_pos (pow_pos hb0 6) P.h)

theorem m_le_z : (P.m : ℝ) <= z := by
 have h1 : (P.R : ℝ) <= z / (((b ^ 6 : ℕ) : ℝ) ^ P.h) := by
   rw [P.hR_eq]
   have hb0 : (0 : ℝ) <= (b : ℝ) ^ 100 := by positivity
   exact Nat.floor_le (div_nonneg (hb0.trans P.hz) P.D_pos.le)
 have h2 := (le_div_iff₀ P.D_pos).mp h1
 simpa [m, Nat.cast_mul, Nat.cast_pow] using h2

theorem m_ge : (1 - 1 / (b : ℝ) ^ 10) * z <= (P.m : ℝ) := by
 have h1 : z / (((b ^ 6 : ℕ) : ℝ) ^ P.h) - 1 < (P.R : ℝ) := by
   rw [P.hR_eq]; exact Nat.sub_one_lt_floor _
 have hDpos := P.D_pos
 have h2 : z - (((b ^ 6 : ℕ) : ℝ) ^ P.h) < (P.m : ℝ) := by
   have hmul := mul_lt_mul_of_pos_right h1 hDpos
   have : (z / (((b ^ 6 : ℕ) : ℝ) ^ P.h) - 1) * (((b ^ 6 : ℕ) : ℝ) ^ P.h) =
       z - (((b ^ 6 : ℕ) : ℝ) ^ P.h) := by field_simp
   rw [this] at hmul
   simpa [m, Nat.cast_mul, Nat.cast_pow] using hmul
 have hbpos : (0 : ℝ) < (b : ℝ) ^ 10 := by have := P.hb; positivity
 have h3 : (b : ℝ) ^ 10 * (((b ^ 6 : ℕ) : ℝ) ^ P.h) <= z := by
   have h1le : (1 : ℝ) <= (((P.h + 1 : ℕ) : ℝ) ^ 6) :=
     one_le_pow₀ (by exact_mod_cast Nat.succ_pos P.h)
   have hmul1 : (b : ℝ) ^ 10 * 1 <= (b : ℝ) ^ 10 * (((P.h + 1 : ℕ) : ℝ) ^ 6) :=
     mul_le_mul_of_nonneg_left h1le hbpos.le
   have hmul2 := mul_le_mul_of_nonneg_right hmul1 hDpos.le
   linarith [P.hh_lo]
 have h4 : (((b ^ 6 : ℕ) : ℝ) ^ P.h) <= z / (b : ℝ) ^ 10 := (le_div_iff₀' hbpos).mpr h3
 have h5 : (1 - 1 / (b : ℝ) ^ 10) * z = z - z / (b : ℝ) ^ 10 := by ring
 linarith

theorem qiy : (P.h : ℝ) <= Real.log (P.m : ℝ) := by
 have hmpos : (0 : ℝ) < (P.m : ℝ) := by exact_mod_cast P.m_pos
 rw [Real.le_log_iff_exp_le hmpos, show Real.exp (P.h : ℝ) = (Real.exp 1) ^ P.h by
   rw [<- Real.exp_nat_mul, mul_one]]
 have he : Real.exp 1 <= ((b ^ 6 : ℕ) : ℝ) := by
   have := P.hb
   calc Real.exp 1 <= (b : ℝ) := qd3 (by omega)
     _ <= ((b ^ 6 : ℕ) : ℝ) := by
         exact_mod_cast Nat.le_self_pow (by norm_num : 6 ≠ 0) b
 calc (Real.exp 1) ^ P.h <= (((b ^ 6 : ℕ) : ℝ) ^ P.h) :=
       pow_le_pow_left₀ (Real.exp_pos 1).le he P.h
   _ <= (P.m : ℝ) := by
       exact_mod_cast Nat.le_mul_of_pos_left _ P.R_pos

theorem r_zero : P.r 0 = P.m := rfl
theorem r_top : P.r P.h = P.R := by simp [r]

theorem qcm {j : ℕ} (hj : j <= P.h) : P.r j * (b ^ 6) ^ j = P.m := by
 simp only [r, m, mul_assoc, <- pow_add, Nat.sub_add_cancel hj]

theorem qjr {j : ℕ} (hj : j < P.h) : P.r j = P.r (j + 1) * b ^ 6 := by
 simp only [r, mul_assoc, <- pow_succ, show P.h - (j + 1) + 1 = P.h - j by omega]

theorem r_ge_R (j : ℕ) : P.R <= P.r j := by
 have hb0 : 0 < b := lt_of_lt_of_le (by norm_num) P.hb
 exact Nat.le_mul_of_pos_right _ (pow_pos (pow_pos hb0 6) _)

theorem r_pos (j : ℕ) : 0 < P.r j := lt_of_lt_of_le P.R_pos (P.r_ge_R j)

theorem qj7 {j : ℕ} (hjh : j <= P.h) : b ^ 9 * (j + 1) ^ 4 <= P.K j := by
 unfold K
 have hden : 0 < b * (j + 1) ^ 2 := by have := P.hb; positivity
 rw [Nat.le_div_iff_mul_le hden]
 calc b ^ 9 * (j + 1) ^ 4 * (b * (j + 1) ^ 2) = b ^ 10 * (j + 1) ^ 6 := by ring
   _ <= b ^ 10 * (P.h + 1) ^ 6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 6)
   _ <= P.R := P.R_ge
   _ <= P.r j := P.r_ge_R j

theorem K_ge_16 {j : ℕ} (hjh : j <= P.h) : 16 <= P.K j := by
 have hb' := P.hb
 have h1 : 16 <= b ^ 9 * (j + 1) ^ 4 := by
   have : 1000 <= b ^ 9 := le_trans hb' (Nat.le_self_pow (by norm_num : 9 ≠ 0) b)
   have : 1 <= (j + 1) ^ 4 := one_le_pow₀ (by omega)
   nlinarith
 exact h1.trans (P.qj7 hjh)

theorem qjf {j : ℕ} (hjh : j <= P.h) :
   (P.r j : ℝ) / (2 * (b : ℝ) * (((j + 1 : ℕ) : ℝ) ^ 2)) <= (P.K j : ℝ) := by
 have hb' := P.hb
 set q : ℕ := b * (j + 1) ^ 2
 have hq : 0 < q := by positivity
 have hK16 := P.K_ge_16 hjh
 have hdiv : P.r j < (P.K j + 1) * q := by
   have := Nat.div_add_mod (P.r j) q
   have := Nat.mod_lt (P.r j) hq
   change P.r j < (P.r j / q + 1) * q
   nlinarith
 have h2K : P.r j <= 2 * P.K j * q := by nlinarith
 have h2qr : (0 : ℝ) < 2 * (b : ℝ) * (((j + 1 : ℕ) : ℝ) ^ 2) := by positivity
 rw [div_le_iff₀ h2qr]
 have : (P.r j : ℝ) <= (2 * P.K j * q : ℕ) := by exact_mod_cast h2K
 simp only [q, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at this
 linarith

theorem qj3 (j : ℕ) :
   (P.K j : ℝ) <= (P.r j : ℝ) / ((b : ℝ) * (((j + 1 : ℕ) : ℝ) ^ 2)) := by
 have hb' := P.hb
 have hden : (0 : ℝ) < (b : ℝ) * (((j + 1 : ℕ) : ℝ) ^ 2) := by positivity
 rw [le_div_iff₀ hden]
 have hnat : P.K j * (b * (j + 1) ^ 2) <= P.r j := Nat.div_mul_le_self _ _
 exact_mod_cast hnat

theorem qjt (j : ℕ) : (P.cap j : ℝ) <= P.aReal j := by
 have hb' := P.hb
 unfold aReal cap
 have hden : (0 : ℝ) < (b : ℝ) ^ 3 * (((j + 1 : ℕ) : ℝ) ^ 5) := by positivity
 rw [le_div_iff₀ hden]
 exact_mod_cast Nat.div_mul_le_self (P.r j) (b ^ 3 * (j + 1) ^ 5)

theorem qhy (j : ℕ) : P.aReal j < ((P.cap j + 1 : ℕ) : ℝ) := by
 have hb' := P.hb
 unfold aReal cap
 set q := b ^ 3 * (j + 1) ^ 5
 have hq : 0 < q := by positivity
 have hden : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
 rw [div_lt_iff₀ (by simpa [q] using hden)]
 have hnat : P.r j < (P.r j / q + 1) * q := by
   have := Nat.div_add_mod (P.r j) q
   have := Nat.mod_lt (P.r j) hq
   nlinarith
 have : (P.r j : ℝ) < ((P.r j / q + 1) * q : ℕ) := by exact_mod_cast hnat
 simpa [q, Nat.cast_mul, Nat.cast_add, Nat.cast_pow] using this

theorem qht {j : ℕ} (hjh : j <= P.h) :
   (P.cap j : ℝ) / (P.K j : ℝ) <= 2 / ((b : ℝ) ^ 2 * (((j + 1 : ℕ) : ℝ) ^ 3)) := by
 have hb' := P.hb
 have hKpos : (0 : ℝ) < (P.K j : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) (P.K_ge_16 hjh)
 have hrpos : (0 : ℝ) < (P.r j : ℝ) := by exact_mod_cast P.r_pos j
 have hKh := P.qjf hjh
 have hca := P.qjt j
 unfold aReal at hca
 rw [div_le_iff₀ hKpos]
 have h1 : (P.cap j : ℝ) <= (P.r j : ℝ) / ((b : ℝ) ^ 3 * (((j + 1 : ℕ) : ℝ) ^ 5)) := hca
 have h2 : (P.r j : ℝ) / ((b : ℝ) ^ 3 * (((j + 1 : ℕ) : ℝ) ^ 5)) =
     2 / ((b : ℝ) ^ 2 * (((j + 1 : ℕ) : ℝ) ^ 3)) *
       ((P.r j : ℝ) / (2 * (b : ℝ) * (((j + 1 : ℕ) : ℝ) ^ 2))) := by
   field_simp
 have h3 : 2 / ((b : ℝ) ^ 2 * (((j + 1 : ℕ) : ℝ) ^ 3)) *
       ((P.r j : ℝ) / (2 * (b : ℝ) * (((j + 1 : ℕ) : ℝ) ^ 2))) <=
     2 / ((b : ℝ) ^ 2 * (((j + 1 : ℕ) : ℝ) ^ 3)) * (P.K j : ℝ) :=
   mul_le_mul_of_nonneg_left hKh (by positivity)
 linarith

theorem qj8 {j : ℕ} (hjh : j <= P.h) : P.cap j < P.K j := by
 have hb' := P.hb
 have hKpos : (0 : ℝ) < (P.K j : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) (P.K_ge_16 hjh)
 have h := P.qht hjh
 have hlt : 2 / ((b : ℝ) ^ 2 * (((j + 1 : ℕ) : ℝ) ^ 3)) < 1 := by
   rw [div_lt_one (by positivity)]
   have : (1000 : ℝ) <= (b : ℝ) := by exact_mod_cast hb'
   have : (1 : ℝ) <= (((j + 1 : ℕ) : ℝ) ^ 3) := one_le_pow₀ (by exact_mod_cast Nat.succ_pos j)
   nlinarith
 have : (P.cap j : ℝ) < (P.K j : ℝ) := (div_lt_one hKpos).mp (h.trans_lt hlt)
 exact_mod_cast this

theorem qjz {j : ℕ} (hjh : j <= P.h) :
   Real.exp 2 * 2 ^ 16 * (P.r j : ℝ) / (P.K j : ℝ) *
     ((P.cap j : ℝ) / (P.K j : ℝ)) ^ 6 <= 1 / 4 := by
 have hb' := P.hb
 have hKpos : (0 : ℝ) < (P.K j : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) (P.K_ge_16 hjh)
 have hrK : (P.r j : ℝ) / (P.K j : ℝ) <= 2 * (b : ℝ) * (((j + 1 : ℕ) : ℝ) ^ 2) := by
   have hKh := P.qjf hjh
   rw [div_le_iff₀ hKpos]
   rw [div_le_iff₀ (by positivity)] at hKh
   linarith
 have hcK := P.qht hjh
 have hexp2 : Real.exp 2 <= 9 := by
   have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [<- Real.exp_add]; norm_num
   have he := exp_one_lt_three
   have hep := (Real.exp_pos 1).le
   nlinarith
 have hstep : Real.exp 2 * 2 ^ 16 * ((P.r j : ℝ) / (P.K j : ℝ)) *
       ((P.cap j : ℝ) / (P.K j : ℝ)) ^ 6 <=
     9 * 2 ^ 16 * (2 * (b : ℝ) * (((j + 1 : ℕ) : ℝ) ^ 2)) *
       (2 / ((b : ℝ) ^ 2 * (((j + 1 : ℕ) : ℝ) ^ 3))) ^ 6 := by
   gcongr
 have hsimp : 9 * 2 ^ 16 * (2 * (b : ℝ) * (((j + 1 : ℕ) : ℝ) ^ 2)) *
       (2 / ((b : ℝ) ^ 2 * (((j + 1 : ℕ) : ℝ) ^ 3))) ^ 6 =
     75497472 / ((b : ℝ) ^ 11 * (((j + 1 : ℕ) : ℝ) ^ 16)) := by
   field_simp; ring
 have hsmall : 75497472 / ((b : ℝ) ^ 11 * (((j + 1 : ℕ) : ℝ) ^ 16)) <= (1 / 4 : ℝ) := by
   rw [div_le_iff₀ (by positivity)]
   have hb11 : (1000 : ℝ) ^ 11 <= (b : ℝ) ^ 11 :=
     pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hb') 11
   have hj16 : (1 : ℝ) <= (((j + 1 : ℕ) : ℝ) ^ 16) :=
     one_le_pow₀ (by exact_mod_cast Nat.succ_pos j)
   nlinarith
 rw [mul_div_assoc]
 linarith

theorem g_ge : 16 * (P.m : ℝ) / (b : ℝ) ^ 6 <= (P.g : ℝ) := by
 have hb' := P.hb
 have hh := P.qef
 have hmem : 1 ∈ Finset.Icc 1 P.h := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
 have hterm : P.r 1 * P.w 1 <= ∑ j ∈ Finset.Icc 1 P.h, P.r j * P.w j :=
   Finset.single_le_sum (f := fun j => P.r j * P.w j) (fun _ _ => Nat.zero_le _) hmem
 have hw1 : P.w 1 = 1 := by simp [w, forestW]
 have hr1 : P.r 1 * b ^ 6 = P.m := by simpa using P.qcm (show 1 <= P.h by omega)
 have hg : 16 * P.m <= P.g * b ^ 6 := by
   unfold g; rw [hw1, mul_one] at hterm
   calc 16 * P.m = 16 * (P.r 1 * b ^ 6) := by rw [hr1]
     _ <= 16 * ((∑ j ∈ Finset.Icc 1 P.h, P.r j * P.w j) * b ^ 6) :=
         Nat.mul_le_mul_left 16 (Nat.mul_le_mul_right _ hterm)
     _ = (16 * ∑ j ∈ Finset.Icc 1 P.h, P.r j * P.w j) * b ^ 6 := by ring
 rw [div_le_iff₀ (by positivity)]
 exact_mod_cast hg

theorem g_le : (P.g : ℝ) <= 64 * (P.m : ℝ) / (b : ℝ) ^ 6 := by
 have hb' := P.hb
 set D : ℝ := (b : ℝ) ^ 6
 have hD : 2 <= D := by
   have : (1000 : ℝ) <= (b : ℝ) := by exact_mod_cast hb'
   have : (1000 : ℝ) ^ 6 <= D := pow_le_pow_left₀ (by norm_num) this 6
   linarith
 have hterm : ∀ j ∈ Finset.Icc 1 P.h,
     (P.r j : ℝ) * (P.w j : ℝ) <=
       (P.m : ℝ) / D * (1 / (j : ℝ) ^ 2) + (P.m : ℝ) * (1 / D ^ j) := by
   intro j hj
   obtain ⟨hj1, hjh⟩ := Finset.mem_Icc.mp hj
   obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
   have hw := qgz b k
   have hrm : (P.r (k + 1) : ℝ) * D ^ (k + 1) = (P.m : ℝ) := by
     have := P.qcm hjh
     simpa [D, Nat.cast_mul, Nat.cast_pow] using congrArg (Nat.cast : ℕ -> ℝ) this
   have hrk : (P.r (k + 1) : ℝ) * D ^ k = (P.m : ℝ) / D := by
     rw [eq_div_iff (by linarith)]
     rw [mul_assoc, <- pow_succ]
     exact hrm
   have hrD : (P.r (k + 1) : ℝ) = (P.m : ℝ) / D ^ (k + 1) := by
     rw [eq_div_iff (by positivity)]
     exact hrm
   have hw' : (P.w (k + 1) : ℝ) <= D ^ k / (((k + 1 : ℕ) : ℝ) ^ 2) + 1 := by
     simpa [w, D, Nat.cast_pow] using hw
   calc (P.r (k + 1) : ℝ) * (P.w (k + 1) : ℝ)
       <= (P.r (k + 1) : ℝ) * (D ^ k / (((k + 1 : ℕ) : ℝ) ^ 2) + 1) :=
         mul_le_mul_of_nonneg_left hw' (by positivity)
     _ = ((P.r (k + 1) : ℝ) * D ^ k) / (((k + 1 : ℕ) : ℝ) ^ 2) + (P.r (k + 1) : ℝ) := by ring
     _ = (P.m : ℝ) / D * (1 / (((k + 1 : ℕ) : ℝ) ^ 2)) + (P.m : ℝ) * (1 / D ^ (k + 1)) := by
         rw [hrk, hrD]; ring
 have hsum : (∑ j ∈ Finset.Icc 1 P.h, (P.r j : ℝ) * (P.w j : ℝ)) <= 4 * (P.m : ℝ) / D := by
   calc (∑ j ∈ Finset.Icc 1 P.h, (P.r j : ℝ) * (P.w j : ℝ))
       <= ∑ j ∈ Finset.Icc 1 P.h,
           ((P.m : ℝ) / D * (1 / (j : ℝ) ^ 2) + (P.m : ℝ) * (1 / D ^ j)) :=
         Finset.sum_le_sum hterm
     _ = (P.m : ℝ) / D * (∑ j ∈ Finset.Icc 1 P.h, (1 : ℝ) / (j : ℝ) ^ 2) +
         (P.m : ℝ) * (∑ j ∈ Finset.Icc 1 P.h, (1 : ℝ) / D ^ j) := by
         rw [Finset.sum_add_distrib, <- Finset.mul_sum, <- Finset.mul_sum]
     _ <= (P.m : ℝ) / D * 2 + (P.m : ℝ) * (2 / D) := by
         have := qh9 P.h
         have := qgc hD P.h
         gcongr
     _ = 4 * (P.m : ℝ) / D := by ring
 have hgcast : (P.g : ℝ) = 16 * ∑ j ∈ Finset.Icc 1 P.h, (P.r j : ℝ) * (P.w j : ℝ) := by
   simp [g, Nat.cast_mul, Nat.cast_sum]
 rw [hgcast]
 change 16 * _ <= 64 * (P.m : ℝ) / D
 have : 16 * (4 * (P.m : ℝ) / D) = 64 * (P.m : ℝ) / D := by ring
 linarith

theorem qdm :
   ((∑ j ∈ Finset.Icc 1 P.h, P.K j * (b ^ 6) ^ j : ℕ) : ℝ) <= (P.m : ℝ) / (b : ℝ) := by
 have hb' := P.hb
 rw [Nat.cast_sum]
 simp only [Nat.cast_mul, Nat.cast_pow (b ^ 6)]
 calc ∑ j ∈ Finset.Icc 1 P.h, (P.K j : ℝ) * (((b ^ 6 : ℕ) : ℝ) ^ j)
     <= ∑ j ∈ Finset.Icc 1 P.h, (P.m : ℝ) / (b : ℝ) * (1 / (((j + 1 : ℕ) : ℝ) ^ 2)) := by
       apply Finset.sum_le_sum
       intro j hj
       have hjh := (Finset.mem_Icc.mp hj).2
       have hK := P.qj3 j
       have hrm : (P.r j : ℝ) * (((b ^ 6 : ℕ) : ℝ) ^ j) = (P.m : ℝ) := by
         exact_mod_cast P.qcm hjh
       calc (P.K j : ℝ) * (((b ^ 6 : ℕ) : ℝ) ^ j)
           <= (P.r j : ℝ) / ((b : ℝ) * (((j + 1 : ℕ) : ℝ) ^ 2)) * (((b ^ 6 : ℕ) : ℝ) ^ j) :=
             mul_le_mul_of_nonneg_right hK (by positivity)
         _ = ((P.r j : ℝ) * (((b ^ 6 : ℕ) : ℝ) ^ j)) / (b : ℝ) *
               (1 / (((j + 1 : ℕ) : ℝ) ^ 2)) := by ring
         _ = (P.m : ℝ) / (b : ℝ) * (1 / (((j + 1 : ℕ) : ℝ) ^ 2)) := by rw [hrm]
   _ = (P.m : ℝ) / (b : ℝ) * ∑ j ∈ Finset.Icc 1 P.h, (1 : ℝ) / (((j + 1 : ℕ) : ℝ) ^ 2) := by
       rw [<- Finset.mul_sum]
   _ <= (P.m : ℝ) / (b : ℝ) * 1 := by
       exact mul_le_mul_of_nonneg_left (qdt P.h) (by positivity)
   _ = (P.m : ℝ) / (b : ℝ) := mul_one _

theorem qgd :
   (∑ j ∈ Finset.Icc 1 P.h, P.K j * (b ^ 6) ^ j) * b <= P.m := by
 have hb' := P.hb
 have h := (le_div_iff₀ (by positivity : (0 : ℝ) < (b : ℝ))).mp P.qdm
 exact_mod_cast h

theorem qg6 {j : ℕ} (hj : j < P.h) :
   P.aReal (j + 1) = (P.r j : ℝ) / ((b : ℝ) ^ 9 * (((j + 2 : ℕ) : ℝ) ^ 5)) := by
 have hb' := P.hb
 have hreq : (P.r j : ℝ) = (P.r (j + 1) : ℝ) * (b : ℝ) ^ 6 := by
   exact_mod_cast P.qjr hj
 unfold aReal
 rw [hreq, show j + 1 + 1 = j + 2 by omega]
 field_simp

theorem qe8 {j : ℕ} :
   (2 : ℝ) ^ 16 * (1 / (b : ℝ) ^ 39) ^ (8 * P.w j) <= (1 / (b : ℝ) ^ 39) ^ (P.w j) := by
 have hb' := P.hb
 have hw1 : 1 <= P.w j := qia b j (by omega)
 have hsplit : (1 / (b : ℝ) ^ 39) ^ (8 * P.w j) =
     (1 / (b : ℝ) ^ 39) ^ (7 * P.w j) * (1 / (b : ℝ) ^ 39) ^ (P.w j) := by
   rw [<- pow_add, show 7 * P.w j + P.w j = 8 * P.w j by omega]
 rw [hsplit, <- mul_assoc]
 apply mul_le_of_le_one_left (by positivity)
 have h1 : (1 / (b : ℝ) ^ 39) ^ (7 * P.w j) <= (1 / (b : ℝ) ^ 39) ^ 1 := by
   apply pow_le_pow_of_le_one (by positivity) _ (by omega)
   rw [div_le_one (by positivity)]
   exact one_le_pow₀ (by exact_mod_cast (show 1 <= b by omega))
 have h2 : (2 : ℝ) ^ 16 <= (b : ℝ) ^ 39 := by
   have : (1000 : ℝ) <= (b : ℝ) := by exact_mod_cast hb'
   have : (1000 : ℝ) ^ 39 <= (b : ℝ) ^ 39 := pow_le_pow_left₀ (by norm_num) this 39
   linarith [show (2 : ℝ) ^ 16 <= (1000 : ℝ) ^ 39 by norm_num]
 have h3 : (2 : ℝ) ^ 16 * (1 / (b : ℝ) ^ 39) <= 1 := by
   rw [mul_one_div, div_le_one (by positivity)]; exact h2
 nlinarith

theorem qf6 (P : q3 b z) (k : ℕ) :
   (1 / (b : ℝ) ^ 39) ^ k <= Real.exp (-(k : ℝ)) := by
 have hb' := P.hb
 have h1 : 1 / (b : ℝ) ^ 39 <= Real.exp (-1) := by
   rw [Real.exp_neg, <- one_div, one_div_le_one_div (by positivity) (Real.exp_pos 1)]
   exact (qd3 (b := b) (by omega)).trans
     (by exact_mod_cast Nat.le_self_pow (by norm_num : 39 ≠ 0) b)
 calc (1 / (b : ℝ) ^ 39) ^ k <= (Real.exp (-1)) ^ k := pow_le_pow_left₀ (by positivity) h1 k
   _ = Real.exp (-(k : ℝ)) := by rw [<- Real.exp_nat_mul]; ring_nf

theorem qin (j : ℕ) :
   Real.exp 1 * (b : ℝ) ^ 9 * (((j + 2 : ℕ) : ℝ) ^ 5) *
     (1 / (b : ℝ) ^ 39) ^ (P.w j) <= Real.exp (-(P.w j : ℝ)) := by
 have hb' := P.hb
 have hw_max : max 1 j <= P.w j := qi7 b j (by omega)
 have hw1 : 1 <= P.w j := le_trans (le_max_left _ _) hw_max
 have hj2 : j + 2 <= 3 * P.w j := by omega
 have hw_pow5 : (P.w j : ℝ) ^ 5 <= (b : ℝ) ^ (5 * P.w j) := by
   have hwb : (P.w j : ℝ) <= Real.exp (P.w j : ℝ) := by linarith [Real.add_one_le_exp (P.w j : ℝ)]
   have heb : Real.exp (P.w j : ℝ) <= (b : ℝ) ^ (P.w j) := by
     rw [show Real.exp (P.w j : ℝ) = (Real.exp 1) ^ P.w j by rw [<- Real.exp_nat_mul, mul_one]]
     exact pow_le_pow_left₀ (Real.exp_pos 1).le (qd3 (by omega)) _
   calc (P.w j : ℝ) ^ 5 <= ((b : ℝ) ^ (P.w j)) ^ 5 := pow_le_pow_left₀ (by positivity) (hwb.trans heb) 5
     _ = (b : ℝ) ^ (5 * P.w j) := by rw [<- pow_mul, mul_comm]
 have hexpw : Real.exp (P.w j : ℝ) <= (b : ℝ) ^ (P.w j) := by
   rw [show Real.exp (P.w j : ℝ) = (Real.exp 1) ^ P.w j by rw [<- Real.exp_nat_mul, mul_one]]
   exact pow_le_pow_left₀ (Real.exp_pos 1).le (qd3 (by omega)) _
 rw [Real.exp_neg, <- one_div, le_div_iff₀ (Real.exp_pos _)]
 have h1 : Real.exp 1 <= 3 := exp_one_lt_three.le
 have h2 : (((j + 2 : ℕ) : ℝ) ^ 5) <= 243 * (b : ℝ) ^ (5 * P.w j) := by
   calc (((j + 2 : ℕ) : ℝ) ^ 5) <= (3 * (P.w j : ℝ)) ^ 5 :=
         pow_le_pow_left₀ (by positivity) (by exact_mod_cast hj2) 5
     _ = 243 * (P.w j : ℝ) ^ 5 := by ring
     _ <= 243 * (b : ℝ) ^ (5 * P.w j) := by linarith
 have h729 : (729 : ℝ) <= (b : ℝ) := by exact_mod_cast (show 729 <= b by omega)
 have hnum : Real.exp 1 * (b : ℝ) ^ 9 * (((j + 2 : ℕ) : ℝ) ^ 5) * Real.exp (P.w j : ℝ) <=
     (b : ℝ) ^ (10 + 6 * P.w j) := by
   calc Real.exp 1 * (b : ℝ) ^ 9 * (((j + 2 : ℕ) : ℝ) ^ 5) * Real.exp (P.w j : ℝ)
       <= 3 * (b : ℝ) ^ 9 * (243 * (b : ℝ) ^ (5 * P.w j)) * (b : ℝ) ^ (P.w j) := by gcongr
     _ = 729 * (b : ℝ) ^ (9 + 6 * P.w j) := by ring
     _ <= (b : ℝ) * (b : ℝ) ^ (9 + 6 * P.w j) := by gcongr
     _ = (b : ℝ) ^ (10 + 6 * P.w j) := by ring
 have hexp_le : 10 + 6 * P.w j <= 39 * P.w j := by omega
 have hpow : (b : ℝ) ^ (10 + 6 * P.w j) <= (b : ℝ) ^ (39 * P.w j) :=
   pow_le_pow_right₀ (by exact_mod_cast (show 1 <= b by omega)) hexp_le
 have hrewrite : (1 / (b : ℝ) ^ 39) ^ (P.w j) = 1 / (b : ℝ) ^ (39 * P.w j) := by
   rw [one_div_pow, <- pow_mul]
 rw [hrewrite, show ∀ a c d : ℝ, a * (1 / c) * d = a * d / c by intros; ring,
   div_le_one (by positivity)]
 exact hnum.trans hpow

theorem qg8 {j : ℕ} (hj : j < P.h) :
   (P.m : ℝ) / ((b : ℝ) ^ 15 * (((P.h + 2 : ℕ) : ℝ) ^ 7)) <= P.aReal (j + 1) * (P.w j : ℝ) := by
 have hb' := P.hb
 rw [P.qg6 hj]
 have hrw : (P.m : ℝ) / ((b : ℝ) ^ 6 * (((P.h + 2 : ℕ) : ℝ) ^ 2)) <= (P.r j : ℝ) * (P.w j : ℝ) := by
   rw [div_le_iff₀ (by positivity)]
   cases j with
   | zero =>
     rw [P.r_zero]
     have hw0 : P.w 0 = 1 := rfl
     rw [hw0, Nat.cast_one, mul_one]
     have hb0 : 0 < b := by omega
     have : (1 : ℝ) <= (b : ℝ) ^ 6 * (((P.h + 2 : ℕ) : ℝ) ^ 2) := by
       exact_mod_cast Nat.succ_le_of_lt (show 0 < b ^ 6 * (P.h + 2) ^ 2 by positivity)
     nlinarith
   | succ k =>
     have hw := qbw b k
     have hrm := P.qcm (show k + 1 <= P.h by omega)
     have hnat : P.m <= P.r (k + 1) * P.w (k + 1) * (b ^ 6 * (k + 1) ^ 2) := by
       rw [<- hrm]
       calc P.r (k + 1) * (b ^ 6) ^ (k + 1)
           = P.r (k + 1) * (b ^ 6) ^ k * b ^ 6 := by ring
         _ <= P.r (k + 1) * (forestW b (k + 1) * (k + 1) ^ 2) * b ^ 6 := by gcongr
         _ = P.r (k + 1) * P.w (k + 1) * (b ^ 6 * (k + 1) ^ 2) := by dsimp [w]; ring
     have hnat2 : P.m <= P.r (k + 1) * P.w (k + 1) * (b ^ 6 * (P.h + 2) ^ 2) :=
       hnat.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)))
     exact_mod_cast hnat2
 have hjh : (((j + 2 : ℕ) : ℝ) ^ 5) <= (((P.h + 2 : ℕ) : ℝ) ^ 5) :=
   pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show j + 2 <= P.h + 2 by omega)) 5
 calc (P.m : ℝ) / ((b : ℝ) ^ 15 * (((P.h + 2 : ℕ) : ℝ) ^ 7))
     = ((P.m : ℝ) / ((b : ℝ) ^ 6 * (((P.h + 2 : ℕ) : ℝ) ^ 2))) /
         ((b : ℝ) ^ 9 * (((P.h + 2 : ℕ) : ℝ) ^ 5)) := by ring
   _ <= ((P.r j : ℝ) * (P.w j : ℝ)) / ((b : ℝ) ^ 9 * (((j + 2 : ℕ) : ℝ) ^ 5)) := by
       gcongr
   _ = (P.r j : ℝ) / ((b : ℝ) ^ 9 * (((j + 2 : ℕ) : ℝ) ^ 5)) * (P.w j : ℝ) := by ring

theorem qka :
   (P.m : ℝ) / ((b : ℝ) ^ 22 * (((P.h + 2 : ℕ) : ℝ) ^ 8)) <= (P.w P.h : ℝ) := by
 have hb' := P.hb
 have hh := P.qef
 obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : P.h ≠ 0)
 have hw := qbw b k
 change (b ^ 6) ^ k <= forestW b k.succ * k.succ ^ 2 at hw
 rw [<- hk] at hw
 have hnat : P.m <= P.R * P.w P.h * (b ^ 6 * P.h ^ 2) := by
   unfold m
   conv_lhs => rw [hk, pow_succ]
   calc P.R * ((b ^ 6) ^ k * b ^ 6)
       = P.R * (b ^ 6) ^ k * b ^ 6 := by ring
     _ <= P.R * (forestW b P.h * P.h ^ 2) * b ^ 6 := by
         gcongr
     _ = P.R * P.w P.h * (b ^ 6 * P.h ^ 2) := by dsimp [w]; ring
 have hR := P.R_lt.le
 have hnat2 : P.m <= P.w P.h * (b ^ 22 * (P.h + 2) ^ 8) := by
   calc P.m <= P.R * P.w P.h * (b ^ 6 * P.h ^ 2) := hnat
     _ <= (b ^ 16 * (P.h + 2) ^ 6) * P.w P.h * (b ^ 6 * (P.h + 2) ^ 2) := by gcongr; omega
     _ = P.w P.h * (b ^ 22 * (P.h + 2) ^ 8) := by ring
 rw [div_le_iff₀ (by positivity)]
 exact_mod_cast hnat2

private lemma qf8 (h : ℕ) (hh : 10 <= h) : (h + 2) ^ 18 <= 1000 ^ h := by
 induction h with
 | zero => omega
 | succ n ih =>
   by_cases hn : n = 9
   · subst hn
     calc (9 + 1 + 2) ^ 18 = (12 ^ 3) ^ 6 := by ring
       _ <= 1000 ^ 9 := by
           calc (12 ^ 3) ^ 6 = ((12 ^ 3) ^ 2) ^ 3 := by ring
             _ <= (1000 ^ 3) ^ 3 := by
                 apply Nat.pow_le_pow_left; norm_num
             _ = 1000 ^ 9 := by ring
       _ <= 1000 ^ 10 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
   · have ih' := ih (by omega)
     have h13 : 13 ^ 18 <= 1000 * 12 ^ 18 := by
       have h9 : 13 ^ 9 <= 30 * 12 ^ 9 := by
         have h3 : 13 ^ 3 <= 3 * 12 ^ 3 := by norm_num
         calc 13 ^ 9 = (13 ^ 3) ^ 3 := by ring
           _ <= (3 * 12 ^ 3) ^ 3 := Nat.pow_le_pow_left h3 3
           _ = 27 * 12 ^ 9 := by ring
           _ <= 30 * 12 ^ 9 := by omega
       calc 13 ^ 18 = (13 ^ 9) ^ 2 := by ring
         _ <= (30 * 12 ^ 9) ^ 2 := Nat.pow_le_pow_left h9 2
         _ = 900 * 12 ^ 18 := by ring
         _ <= 1000 * 12 ^ 18 := by omega
     have hmul : (n + 1 + 2) ^ 18 * 12 ^ 18 <= 1000 * (n + 2) ^ 18 * 12 ^ 18 := by
       calc (n + 1 + 2) ^ 18 * 12 ^ 18
           = ((n + 3) * 12) ^ 18 := by ring
         _ <= (13 * (n + 2)) ^ 18 := Nat.pow_le_pow_left (by omega) 18
         _ = 13 ^ 18 * (n + 2) ^ 18 := by ring
         _ <= (1000 * 12 ^ 18) * (n + 2) ^ 18 := Nat.mul_le_mul_right _ h13
         _ = 1000 * (n + 2) ^ 18 * 12 ^ 18 := by ring
     have hdrop : (n + 1 + 2) ^ 18 <= 1000 * (n + 2) ^ 18 :=
       Nat.le_of_mul_le_mul_right hmul (by positivity)
     calc (n + 1 + 2) ^ 18 <= 1000 * (n + 2) ^ 18 := hdrop
       _ <= 1000 * 1000 ^ n := Nat.mul_le_mul_left 1000 ih'
       _ = 1000 ^ (n + 1) := by ring

theorem qjx :
   (P.h : ℝ) * Real.exp (-(P.m : ℝ) / ((b : ℝ) ^ 15 * (((P.h + 2 : ℕ) : ℝ) ^ 7))) +
     (P.R : ℝ) * Real.exp (-(P.m : ℝ) / ((b : ℝ) ^ 22 * (((P.h + 2 : ℕ) : ℝ) ^ 8))) <=
     Real.exp (-(P.m : ℝ) / ((b : ℝ) ^ 30 * (((P.h + 2 : ℕ) : ℝ) ^ 12))) := by
 have hb' := P.hb
 have hh := P.qef
 set X : ℝ := (P.m : ℝ) / ((b : ℝ) ^ 30 * (((P.h + 2 : ℕ) : ℝ) ^ 12))
 have hX1 : 2 * X <= (P.m : ℝ) / ((b : ℝ) ^ 15 * (((P.h + 2 : ℕ) : ℝ) ^ 7)) := by
   simp only [X]
   rw [show 2 * ((P.m : ℝ) / ((b : ℝ) ^ 30 * (((P.h + 2 : ℕ) : ℝ) ^ 12))) =
       (P.m : ℝ) / ((b : ℝ) ^ 15 * (((P.h + 2 : ℕ) : ℝ) ^ 7)) *
         (2 / ((b : ℝ) ^ 15 * (((P.h + 2 : ℕ) : ℝ) ^ 5))) by field_simp]
   apply mul_le_of_le_one_right (by positivity)
   rw [div_le_one (by positivity)]
   have : (1000 : ℝ) <= (b : ℝ) ^ 15 := by
     exact_mod_cast le_trans hb' (Nat.le_self_pow (by norm_num : 15 ≠ 0) b)
   have : (1 : ℝ) <= (((P.h + 2 : ℕ) : ℝ) ^ 5) := one_le_pow₀ (by exact_mod_cast (show 1 <= P.h + 2 by omega))
   nlinarith
 have hX2 : 2 * X <= (P.m : ℝ) / ((b : ℝ) ^ 22 * (((P.h + 2 : ℕ) : ℝ) ^ 8)) := by
   simp only [X]
   rw [show 2 * ((P.m : ℝ) / ((b : ℝ) ^ 30 * (((P.h + 2 : ℕ) : ℝ) ^ 12))) =
       (P.m : ℝ) / ((b : ℝ) ^ 22 * (((P.h + 2 : ℕ) : ℝ) ^ 8)) *
         (2 / ((b : ℝ) ^ 8 * (((P.h + 2 : ℕ) : ℝ) ^ 4))) by field_simp]
   apply mul_le_of_le_one_right (by positivity)
   rw [div_le_one (by positivity)]
   have : (1000 : ℝ) <= (b : ℝ) ^ 8 := by
     exact_mod_cast le_trans hb' (Nat.le_self_pow (by norm_num : 8 ≠ 0) b)
   have : (1 : ℝ) <= (((P.h + 2 : ℕ) : ℝ) ^ 4) := one_le_pow₀ (by exact_mod_cast (show 1 <= P.h + 2 by omega))
   nlinarith
 have hpref_nat : (P.h + P.R) * (b ^ 30 * (P.h + 2) ^ 12) <= P.m := by
   have hR := P.R_lt.le
   have hh_le_R : P.h <= b ^ 16 * (P.h + 2) ^ 6 := by
     have : P.h <= (P.h + 2) ^ 6 := le_trans (by omega) (Nat.le_self_pow (by norm_num : 6 ≠ 0) (P.h + 2))
     have : 1 <= b ^ 16 := one_le_pow₀ (by omega)
     nlinarith
   have hsum : P.h + P.R <= 2 * b ^ 16 * (P.h + 2) ^ 6 := by linarith
   have h18 : (P.h + 2) ^ 18 <= b ^ P.h :=
     (qf8 P.h hh).trans (Nat.pow_le_pow_left hb' P.h)
   have hpow : 2 * b ^ 36 * b ^ P.h <= (b ^ 6) ^ P.h := by
     have h2b : 2 <= b := by omega
     have h6h : 37 + P.h <= 6 * P.h := by omega
     calc 2 * b ^ 36 * b ^ P.h <= b * b ^ 36 * b ^ P.h := by gcongr
       _ = b ^ (37 + P.h) := by ring
       _ <= b ^ (6 * P.h) := Nat.pow_le_pow_right (by omega) h6h
       _ = (b ^ 6) ^ P.h := by rw [pow_mul]
   calc (P.h + P.R) * (b ^ 30 * (P.h + 2) ^ 12)
       <= (2 * b ^ 16 * (P.h + 2) ^ 6) * (b ^ 30 * (P.h + 2) ^ 12) := Nat.mul_le_mul_right _ hsum
     _ = b ^ 10 * (2 * b ^ 36 * (P.h + 2) ^ 18) := by ring
     _ <= b ^ 10 * (2 * b ^ 36 * b ^ P.h) := by gcongr
     _ <= (b ^ 10 * (P.h + 1) ^ 6) * (b ^ 6) ^ P.h := by
         have : 1 <= (P.h + 1) ^ 6 := one_le_pow₀ (by omega)
         have h1 : b ^ 10 * (2 * b ^ 36 * b ^ P.h) <= b ^ 10 * (b ^ 6) ^ P.h :=
           Nat.mul_le_mul_left _ hpow
         have h2 : b ^ 10 <= b ^ 10 * (P.h + 1) ^ 6 := Nat.le_mul_of_pos_right _ (by omega)
         exact h1.trans (Nat.mul_le_mul_right _ h2)
     _ <= P.R * (b ^ 6) ^ P.h := Nat.mul_le_mul_right _ P.R_ge
 have hpref : (P.h : ℝ) + (P.R : ℝ) <= X := by
   simp only [X]
   rw [le_div_iff₀ (by positivity)]
   exact_mod_cast hpref_nat
 have hexpX : (P.h : ℝ) + (P.R : ℝ) <= Real.exp X := by
   linarith [Real.add_one_le_exp X]
 have he1 : Real.exp (-(P.m : ℝ) / ((b : ℝ) ^ 15 * (((P.h + 2 : ℕ) : ℝ) ^ 7))) <=
     Real.exp (-(2 * X)) := by
   apply Real.exp_le_exp.mpr; rw [neg_div]; linarith
 have he2 : Real.exp (-(P.m : ℝ) / ((b : ℝ) ^ 22 * (((P.h + 2 : ℕ) : ℝ) ^ 8))) <=
     Real.exp (-(2 * X)) := by
   apply Real.exp_le_exp.mpr; rw [neg_div]; linarith
 calc (P.h : ℝ) * Real.exp (-(P.m : ℝ) / ((b : ℝ) ^ 15 * (((P.h + 2 : ℕ) : ℝ) ^ 7))) +
       (P.R : ℝ) * Real.exp (-(P.m : ℝ) / ((b : ℝ) ^ 22 * (((P.h + 2 : ℕ) : ℝ) ^ 8)))
     <= ((P.h : ℝ) + (P.R : ℝ)) * Real.exp (-(2 * X)) := by nlinarith
   _ <= Real.exp X * Real.exp (-(2 * X)) := mul_le_mul_of_nonneg_right hexpX (Real.exp_pos _).le
   _ = Real.exp (-X) := by rw [<- Real.exp_add]; ring_nf
   _ = Real.exp (-(P.m : ℝ) / ((b : ℝ) ^ 30 * (((P.h + 2 : ℕ) : ℝ) ^ 12))) := by
       simp only [X, neg_div]

end q3

noncomputable def qe0 (b : ℕ) (z : ℝ) (hb : 1000 <= b) (hz : (b : ℝ) ^ 100 <= z) :
   q3 b z := by
 let N : ℕ := Nat.floor z + 2
 let pred : ℕ -> Prop := fun h =>
   (b : ℝ) ^ 10 * (((h + 1 : ℕ) : ℝ) ^ 6) * (((b ^ 6 : ℕ) : ℝ) ^ h) <= z
 classical
 let S : Finset ℕ := (Finset.range N).filter pred
 have h0_mem : 0 ∈ S := by
   refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
   simp only [pred, zero_add, Nat.cast_one, one_pow, mul_one, pow_zero]
   exact (pow_le_pow_right₀ (by exact_mod_cast (show 1 <= b by omega)) (by norm_num : 10 <= 100)).trans hz
 let h := S.max' ⟨0, h0_mem⟩
 have hh_mem : h ∈ S := Finset.max'_mem S ⟨0, h0_mem⟩
 have hh_lo : pred h := (Finset.mem_filter.mp hh_mem).2
 exact
   { hb := hb
     hz := hz
     h := h
     R := Nat.floor (z / (((b ^ 6 : ℕ) : ℝ) ^ h))
     hh_lo := hh_lo
     hh_hi := by
       by_contra hle
       push Not at hle
       have hlt_pow : h + 1 < 2 ^ (h + 1) := Nat.lt_two_pow_self
       have hD2 : 2 <= b ^ 6 := by
         calc 2 <= b := by omega
           _ <= b ^ 6 := Nat.le_self_pow (by norm_num : 6 ≠ 0) b
       have hle_z : ((h + 1 : ℕ) : ℝ) <= z := by
         calc ((h + 1 : ℕ) : ℝ) <= (2 : ℝ) ^ (h + 1) := by exact_mod_cast hlt_pow.le
           _ <= (((b ^ 6 : ℕ) : ℝ) ^ (h + 1)) :=
               pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hD2) _
           _ <= (b : ℝ) ^ 10 * (((h + 2 : ℕ) : ℝ) ^ 6) * (((b ^ 6 : ℕ) : ℝ) ^ (h + 1)) := by
               apply le_mul_of_one_le_left (by positivity)
               have hb0 : 0 < b := by omega
               exact_mod_cast Nat.succ_le_of_lt (show 0 < b ^ 10 * (h + 2) ^ 6 by positivity)
           _ <= z := hle
       have hlt_N : h + 1 < N := by
         have := Nat.le_floor hle_z
         omega
       have hmem1 : h + 1 ∈ S :=
         Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_N, hle⟩
       have hle_max := Finset.le_max' S (h + 1) hmem1
       omega
     hR_eq := rfl }

end JSP496

end

section

namespace JSP496

open scoped BigOperators
open OAI.LeanBlast.SecondKahnKalai

open scoped Classical

def qdj (r K cap : ℕ) (L : Fin r -> Finset (Fin K)) : Prop :=
 (∀ i, (L i).card = 16) ∧
 ∀ A : Finset (Fin r), A.card <= cap ->
   ∀ P : Fin r -> Finset (Fin K),
     (∀ i ∈ A, P i ⊆ L i ∧ 8 <= (P i).card) ->
     ∃ f : Fin r -> Fin K,
       (∀ i ∈ A, f i ∈ P i) ∧
       (∀ i ∈ A, ∀ j ∈ A, f i = f j -> i = j)

private lemma qev (K t : ℕ) (hK : 16 <= K) :
   ((Nat.choose t 8 * Nat.choose (K - 8) 8 : ℕ) : ℝ) / (Nat.choose K 16 : ℝ) =
     (Nat.choose 16 8 : ℝ) * ((t.descFactorial 8 : ℝ) / (K.descFactorial 8 : ℝ)) := by
 have hK16_pos : (0 : ℝ) < (Nat.choose K 16 : ℝ) := by exact_mod_cast Nat.choose_pos hK
 have hKd_pos : (0 : ℝ) < (K.descFactorial 8 : ℝ) := by
   exact_mod_cast Nat.descFactorial_pos.mpr (by omega : 8 <= K)
 have hK8d : K.descFactorial 16 = K.descFactorial 8 * (K - 8).descFactorial 8 := by
   have h1 : K.descFactorial 16 * (K - 16).factorial = K.factorial := by
     rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm (Nat.factorial 16)]
     exact Nat.choose_mul_factorial_mul_factorial hK
   have h2 : K.descFactorial 8 * (K - 8).factorial = K.factorial := by
     rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm (Nat.factorial 8)]
     exact Nat.choose_mul_factorial_mul_factorial (by omega : 8 <= K)
   have h3 : (K - 8).descFactorial 8 * (K - 16).factorial = (K - 8).factorial := by
     rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm (Nat.factorial 8)]
     have := Nat.choose_mul_factorial_mul_factorial (show 8 <= K - 8 by omega)
     rwa [show K - 8 - 8 = K - 16 by omega] at this
   apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (K - 16))
   rw [h1, mul_assoc, h3, h2]
 let f8 := Nat.factorial 8
 let f16 := Nat.factorial 16
 have ht8 : f8 * Nat.choose t 8 = t.descFactorial 8 :=
   (Nat.descFactorial_eq_factorial_mul_choose t 8).symm
 have hK8c : f8 * Nat.choose (K - 8) 8 = (K - 8).descFactorial 8 :=
   (Nat.descFactorial_eq_factorial_mul_choose (K - 8) 8).symm
 have hK16c : f16 * Nat.choose K 16 = K.descFactorial 16 :=
   (Nat.descFactorial_eq_factorial_mul_choose K 16).symm
 have h16c : Nat.choose 16 8 * f8 * f8 = f16 := by
   simpa [f8, f16] using Nat.choose_mul_factorial_mul_factorial (show 8 <= 16 by decide)
 have hnat : Nat.choose t 8 * Nat.choose (K - 8) 8 * K.descFactorial 8 * (f8 * f8) =
     Nat.choose 16 8 * t.descFactorial 8 * Nat.choose K 16 * (f8 * f8) := by
   calc Nat.choose t 8 * Nat.choose (K - 8) 8 * K.descFactorial 8 * (f8 * f8)
       = (f8 * Nat.choose t 8) * (f8 * Nat.choose (K - 8) 8) * K.descFactorial 8 := by ring
     _ = t.descFactorial 8 * (K - 8).descFactorial 8 * K.descFactorial 8 := by rw [ht8, hK8c]
     _ = t.descFactorial 8 * K.descFactorial 16 := by rw [hK8d]; ring
     _ = t.descFactorial 8 * (f16 * Nat.choose K 16) := by rw [hK16c]
     _ = t.descFactorial 8 * ((Nat.choose 16 8 * f8 * f8) * Nat.choose K 16) := by rw [h16c]
     _ = Nat.choose 16 8 * t.descFactorial 8 * Nat.choose K 16 * (f8 * f8) := by ring
 have hnat' : Nat.choose t 8 * Nat.choose (K - 8) 8 * K.descFactorial 8 =
     Nat.choose 16 8 * t.descFactorial 8 * Nat.choose K 16 :=
   Nat.eq_of_mul_eq_mul_right (by positivity) hnat
 rw [mul_div_assoc', div_eq_div_iff hK16_pos.ne' hKd_pos.ne']
 exact_mod_cast hnat'

private lemma qhh {K : ℕ} (hK : 16 <= K)
   [Nonempty {T : Finset (Fin K) // T.card = 16}]
   (U : Finset (Fin K)) :
   (qd.uniform {T : Finset (Fin K) // T.card = 16}).prob
     (fun T => 8 <= (T.1 ∩ U).card) <=
     (2 : ℝ) ^ 16 * ((U.card : ℝ) / (K : ℝ)) ^ 8 := by
 rw [qd.qhl]
 let P16 : Finset (Finset (Fin K)) := Finset.univ.powersetCard 16
 have hcard_univ : Fintype.card {T : Finset (Fin K) // T.card = 16} = Nat.choose K 16 := by
   have h1 : Fintype.card {T : Finset (Fin K) // T.card = 16} = P16.card := by
     rw [Fintype.card_of_subtype P16]
     intro T; simp [P16, Finset.mem_powersetCard]
   rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
 have hcard_bad : (Finset.univ.filter fun T : {T : Finset (Fin K) // T.card = 16} =>
       8 <= (T.1 ∩ U).card).card =
     (P16.filter fun T => 8 <= (T ∩ U).card).card := by
   refine Finset.card_bij (fun T _ => T.1) ?_ ?_ ?_
   · intro T hT
     simp only [Finset.mem_filter, Finset.mem_univ, true_and, P16, Finset.mem_powersetCard] at hT ⊢
     exact ⟨⟨Finset.subset_univ _, T.2⟩, hT⟩
   · intro a _ b _ hab; exact Subtype.ext hab
   · intro T hT
     simp only [Finset.mem_filter, P16, Finset.mem_powersetCard] at hT
     exact ⟨⟨T, hT.1.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT.2⟩, rfl⟩
 have hsub : (P16.filter fun T => 8 <= (T ∩ U).card) ⊆
     (U.powersetCard 8).biUnion (fun Q => P16.filter fun T => Q ⊆ T) := by
   intro T hT
   simp only [Finset.mem_filter] at hT
   obtain ⟨Q, hQsub, hQcard⟩ := Finset.exists_subset_card_eq hT.2
   refine Finset.mem_biUnion.mpr ⟨Q, ?_, ?_⟩
   · exact Finset.mem_powersetCard.mpr ⟨hQsub.trans Finset.inter_subset_right, hQcard⟩
   · exact Finset.mem_filter.mpr ⟨hT.1, hQsub.trans Finset.inter_subset_left⟩
 have hcount : (P16.filter fun T => 8 <= (T ∩ U).card).card <=
     Nat.choose U.card 8 * Nat.choose (K - 8) 8 := by
   calc (P16.filter fun T => 8 <= (T ∩ U).card).card
       <= ((U.powersetCard 8).biUnion (fun Q => P16.filter fun T => Q ⊆ T)).card :=
         Finset.card_le_card hsub
     _ <= ∑ Q ∈ U.powersetCard 8, (P16.filter fun T => Q ⊆ T).card := Finset.card_biUnion_le
     _ = ∑ _Q ∈ U.powersetCard 8, Nat.choose (K - 8) 8 := by
         apply Finset.sum_congr rfl
         intro Q hQ
         have hQc : Q.card = 8 := (Finset.mem_powersetCard.mp hQ).2
         have := qce 16 Q
         simpa [P16, hQc, Fintype.card_fin] using this
     _ = Nat.choose U.card 8 * Nat.choose (K - 8) 8 := by
         rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
 have hpos : (0 : ℝ) < (Nat.choose K 16 : ℝ) := by exact_mod_cast Nat.choose_pos hK
 rw [hcard_univ]
 suffices hs : ((P16.filter fun T => 8 <= (T ∩ U).card).card : ℝ) / (Nat.choose K 16 : ℝ) <=
     (2 : ℝ) ^ 16 * ((U.card : ℝ) / (K : ℝ)) ^ 8 by
   exact le_trans (le_of_eq (by congr 2; convert hcard_bad)) hs
 calc ((P16.filter fun T => 8 <= (T ∩ U).card).card : ℝ) / (Nat.choose K 16 : ℝ)
     <= ((Nat.choose U.card 8 * Nat.choose (K - 8) 8 : ℕ) : ℝ) / (Nat.choose K 16 : ℝ) :=
       div_le_div_of_nonneg_right (by exact_mod_cast hcount) hpos.le
   _ = (Nat.choose 16 8 : ℝ) * ((U.card.descFactorial 8 : ℝ) / (K.descFactorial 8 : ℝ)) :=
       qev K U.card hK
   _ <= (2 : ℝ) ^ 16 * ((U.card : ℝ) / (K : ℝ)) ^ 8 := by
       apply mul_le_mul (choose_le_two_pow 16 8)
         (qdd U.card K 8 (by simpa using Finset.card_le_univ U) (by omega))
         (by positivity) (by positivity)

private lemma qhr (n : ℕ) :
   ∑ k ∈ Finset.range n, (1 / 4 : ℝ) ^ (k + 1) <= (1 / 3 : ℝ) := by
 suffices h : ∑ k ∈ Finset.range n, (1 / 4 : ℝ) ^ (k + 1) = (1 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ n) by
   rw [h]
   have : (0 : ℝ) <= (1 / 4 : ℝ) ^ n := by positivity
   linarith
 induction n with
 | zero => simp
 | succ n ih =>
   rw [Finset.sum_range_succ, ih]; ring

theorem qio (r K cap : ℕ)
   (hK : 16 <= K) (hcap : cap < K)
   (hsmall : (Real.exp 2) * 2 ^ 16 * (r : ℝ) / (K : ℝ) *
      ((cap : ℝ) / (K : ℝ)) ^ 6 <= (1 / 4 : ℝ)) :
   ∃ L : Fin r -> Finset (Fin K), qdj r K cap L := by
 let Ω1 := {T : Finset (Fin K) // T.card = 16}
 obtain ⟨T₀, _, hT₀c⟩ := Finset.exists_subset_card_eq
   (s := (Finset.univ : Finset (Fin K))) (by simpa using hK)
 have : Nonempty Ω1 := ⟨⟨T₀, hT₀c⟩⟩
 let μ1 : qd Ω1 := qd.uniform Ω1
 let μ : qd (Fin r -> Ω1) := qd.pi (fun _ => μ1)
 let Bad : (Fin r -> Ω1) -> Prop := fun L =>
   ∃ t ∈ Finset.range cap,
     ∃ B ∈ (Finset.univ : Finset (Fin r)).powersetCard (t + 1),
       ∃ U ∈ (Finset.univ : Finset (Fin K)).powersetCard (t + 1),
         ∀ i ∈ B, 8 <= ((L i).1 ∩ U).card
 have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
 have hBad_t : ∀ t ∈ Finset.range cap,
     μ.prob (fun L =>
       ∃ B ∈ (Finset.univ : Finset (Fin r)).powersetCard (t + 1),
         ∃ U ∈ (Finset.univ : Finset (Fin K)).powersetCard (t + 1),
           ∀ i ∈ B, 8 <= ((L i).1 ∩ U).card) <= (1 / 4 : ℝ) ^ (t + 1) := by
   intro t ht
   have htcap : t + 1 <= cap := Nat.succ_le_of_lt (Finset.mem_range.mp ht)
   have htpos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := by positivity
   let p_single : ℝ := (2 : ℝ) ^ 16 * (((t + 1 : ℕ) : ℝ) / (K : ℝ)) ^ 8
   have hstep1 : μ.prob (fun L =>
       ∃ B ∈ (Finset.univ : Finset (Fin r)).powersetCard (t + 1),
         ∃ U ∈ (Finset.univ : Finset (Fin K)).powersetCard (t + 1),
           ∀ i ∈ B, 8 <= ((L i).1 ∩ U).card) <=
       ∑ B ∈ (Finset.univ : Finset (Fin r)).powersetCard (t + 1),
         ∑ U ∈ (Finset.univ : Finset (Fin K)).powersetCard (t + 1),
           μ.prob (fun L => ∀ i ∈ B, 8 <= ((L i).1 ∩ U).card) := by
     refine (qz μ _ _).trans ?_
     exact Finset.sum_le_sum fun B _ => qz μ _ _
   have hpair : ∀ B ∈ (Finset.univ : Finset (Fin r)).powersetCard (t + 1),
       ∀ U ∈ (Finset.univ : Finset (Fin K)).powersetCard (t + 1),
         μ.prob (fun L => ∀ i ∈ B, 8 <= ((L i).1 ∩ U).card) <= p_single ^ (t + 1) := by
     intro B hB U hU
     have hBc : B.card = t + 1 := (Finset.mem_powersetCard.mp hB).2
     have hUc : U.card = t + 1 := (Finset.mem_powersetCard.mp hU).2
     have hpi := qbu (fun _ : Fin r => μ1) B
       (fun _ T => 8 <= (T.1 ∩ U).card)
     refine (le_of_eq (by convert hpi)).trans ?_
     calc ∏ _i ∈ B, μ1.prob (fun T => 8 <= (T.1 ∩ U).card)
         = (μ1.prob (fun T => 8 <= (T.1 ∩ U).card)) ^ B.card := Finset.prod_const _
       _ <= p_single ^ B.card := pow_le_pow_left₀ (μ1.qbf _)
           (by simpa [p_single, hUc] using qhh hK U) _
       _ = ∏ _i ∈ B, p_single := (Finset.prod_const _).symm
       _ = p_single ^ (t + 1) := by rw [Finset.prod_const, hBc]
   have hsum : ∑ B ∈ (Finset.univ : Finset (Fin r)).powersetCard (t + 1),
         ∑ U ∈ (Finset.univ : Finset (Fin K)).powersetCard (t + 1),
           μ.prob (fun L => ∀ i ∈ B, 8 <= ((L i).1 ∩ U).card) <=
       (Nat.choose r (t + 1) : ℝ) * (Nat.choose K (t + 1) : ℝ) * p_single ^ (t + 1) := by
     calc _ <= ∑ _B ∈ (Finset.univ : Finset (Fin r)).powersetCard (t + 1),
               ∑ _U ∈ (Finset.univ : Finset (Fin K)).powersetCard (t + 1),
                 p_single ^ (t + 1) :=
           Finset.sum_le_sum fun B hB => Finset.sum_le_sum fun U hU => hpair B hB U hU
       _ = (Nat.choose r (t + 1) : ℝ) * (Nat.choose K (t + 1) : ℝ) * p_single ^ (t + 1) := by
           simp [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_assoc]
   have hch1 := qcq r (t + 1) (Nat.succ_pos t)
   have hch2 := qcq K (t + 1) (Nat.succ_pos t)
   have hbase : (Real.exp 1 * (r : ℝ) / ((t + 1 : ℕ) : ℝ)) *
         (Real.exp 1 * (K : ℝ) / ((t + 1 : ℕ) : ℝ)) * p_single <= 1 / 4 := by
     have heq : (Real.exp 1 * (r : ℝ) / ((t + 1 : ℕ) : ℝ)) *
           (Real.exp 1 * (K : ℝ) / ((t + 1 : ℕ) : ℝ)) * p_single =
         (Real.exp 2) * 2 ^ 16 * (r : ℝ) / (K : ℝ) *
           (((t + 1 : ℕ) : ℝ) / (K : ℝ)) ^ 6 := by
       have hexp2 : Real.exp 1 * Real.exp 1 = Real.exp 2 := by
         rw [<- Real.exp_add]; norm_num
       simp only [p_single]
       field_simp
       rw [<- hexp2]; ring
     rw [heq]
     have htle : (((t + 1 : ℕ) : ℝ) / (K : ℝ)) <= ((cap : ℝ) / (K : ℝ)) :=
       div_le_div_of_nonneg_right (by exact_mod_cast htcap) hKpos.le
     calc (Real.exp 2) * 2 ^ 16 * (r : ℝ) / (K : ℝ) *
             (((t + 1 : ℕ) : ℝ) / (K : ℝ)) ^ 6
         <= (Real.exp 2) * 2 ^ 16 * (r : ℝ) / (K : ℝ) *
             ((cap : ℝ) / (K : ℝ)) ^ 6 :=
           mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) htle 6) (by positivity)
       _ <= 1 / 4 := hsmall
   calc μ.prob _ <= (Nat.choose r (t + 1) : ℝ) * (Nat.choose K (t + 1) : ℝ) * p_single ^ (t + 1) :=
         hstep1.trans hsum
     _ <= (Real.exp 1 * (r : ℝ) / ((t + 1 : ℕ) : ℝ)) ^ (t + 1) *
           (Real.exp 1 * (K : ℝ) / ((t + 1 : ℕ) : ℝ)) ^ (t + 1) * p_single ^ (t + 1) := by
         apply mul_le_mul_of_nonneg_right _ (by positivity)
         exact mul_le_mul hch1 hch2 (by positivity) (by positivity)
     _ = ((Real.exp 1 * (r : ℝ) / ((t + 1 : ℕ) : ℝ)) *
           (Real.exp 1 * (K : ℝ) / ((t + 1 : ℕ) : ℝ)) * p_single) ^ (t + 1) := by
         rw [<- mul_pow, <- mul_pow]
     _ <= (1 / 4 : ℝ) ^ (t + 1) := pow_le_pow_left₀ (by positivity) hbase (t + 1)
 have hlt : μ.prob Bad < 1 := by
   calc μ.prob Bad
       <= ∑ t ∈ Finset.range cap, μ.prob (fun L =>
           ∃ B ∈ (Finset.univ : Finset (Fin r)).powersetCard (t + 1),
             ∃ U ∈ (Finset.univ : Finset (Fin K)).powersetCard (t + 1),
               ∀ i ∈ B, 8 <= ((L i).1 ∩ U).card) := qz μ _ _
     _ <= ∑ t ∈ Finset.range cap, (1 / 4 : ℝ) ^ (t + 1) := Finset.sum_le_sum hBad_t
     _ <= 1 / 3 := qhr cap
     _ < 1 := by norm_num
 obtain ⟨L, hL⟩ := qa9 μ hlt
 refine ⟨fun i => (L i).1, fun i => (L i).2, ?_⟩
 intro A hAcap P hP
 have hhall : ∀ B ⊆ A, B.card <= (B.biUnion P).card := by
   intro B hBA
   by_contra hB
   push Not at hB
   have hBne : 1 <= B.card := by omega
   have hBAc : B.card <= A.card := Finset.card_le_card hBA
   obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : B.card ≠ 0)
   have htcap : t < cap := by omega
   have hle1 : (B.biUnion P).card <= t + 1 := by omega
   have hle2 : t + 1 <= Fintype.card (Fin K) := by rw [Fintype.card_fin]; omega
   obtain ⟨U, hBU, hUc⟩ := Finset.exists_superset_card_eq hle1 hle2
   apply hL
   refine ⟨t, Finset.mem_range.mpr htcap, B,
     Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ht⟩,
     U, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hUc⟩, ?_⟩
   intro i hiB
   have hiA := hBA hiB
   have hsub : P i ⊆ (L i).1 ∩ U := Finset.subset_inter (hP i hiA).1
     ((Finset.subset_biUnion_of_mem P hiB).trans hBU)
   exact (hP i hiA).2.trans (Finset.card_le_card hsub)
 obtain ⟨f, hfinj, hfmem⟩ :=
   (Finset.all_card_le_biUnion_card_iff_exists_injective (fun i : {i // i ∈ A} => P i.1)).mp <| by
     intro s
     have hsub : s.image Subtype.val ⊆ A := fun x hx => by
       obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact i.2
     have hle := hhall (s.image Subtype.val) hsub
     rw [Finset.card_image_of_injective s Subtype.val_injective] at hle
     refine hle.trans_eq (congrArg Finset.card ?_)
     ext x; simp
 refine ⟨fun i => if hi : i ∈ A then f ⟨i, hi⟩ else ⟨0, by omega⟩, ?_, ?_⟩
 · intro i hi; simp [hi, hfmem ⟨i, hi⟩]
 · intro i hi j hj hij
   simp only [hi, hj, ↓reduceDIte] at hij
   exact congrArg Subtype.val (hfinj hij)

end JSP496

end

section

namespace JSP496

open scoped BigOperators

open scoped Classical

structure qf where
 D : ℕ
 h : ℕ
 R : ℕ
 hD : 0 < D
 hR : 0 < R
 K : ℕ -> ℕ
 w : ℕ -> ℕ

namespace qf

def m (F : qf) : ℕ := F.R * F.D ^ F.h

def r (F : qf) (j : ℕ) : ℕ := F.R * F.D ^ (F.h - j)

theorem m_pos (F : qf) : 0 < F.m :=
 Nat.mul_pos F.hR (pow_pos F.hD F.h)

theorem r_pos (F : qf) (j : ℕ) : 0 < F.r j :=
 Nat.mul_pos F.hR (pow_pos F.hD (F.h - j))

theorem r_zero (F : qf) : F.r 0 = F.m := rfl

theorem r_top (F : qf) : F.r F.h = F.R := by simp [r]

theorem qcm (F : qf) {j : ℕ} (hj : j <= F.h) : F.r j * F.D ^ j = F.m := by
 simp only [r, m, mul_assoc, <- pow_add, Nat.sub_add_cancel hj]

theorem qjs (F : qf) {j k : ℕ} (hjk : j <= k) (hkh : k <= F.h) :
   F.r j = F.r k * F.D ^ (k - j) := by
 simp only [r, mul_assoc, <- pow_add, show F.h - k + (k - j) = F.h - j by omega]

theorem qfm (h : ℕ) (f : ℕ -> ℕ) :
   (∑ j : Fin h, f (j.val + 1)) = ∑ j ∈ Finset.Icc 1 h, f j := by
 refine Finset.sum_bij (fun (j : Fin h) _ => j.val + 1) ?_ ?_ ?_ ?_
 · intro j _; exact Finset.mem_Icc.mpr ⟨by omega, j.isLt⟩
 · intro a _ b _ hab; exact Fin.ext (by omega)
 · intro y hy
   obtain ⟨hy1, hyh⟩ := Finset.mem_Icc.mp hy
   exact ⟨⟨y - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
 · intro _ _; rfl

def qe9 (F : qf) : ℕ :=
 16 * ∑ j ∈ Finset.Icc 1 F.h, F.r j * F.w j

def qal {b : ℕ} {z : ℝ} (P : q3 b z) : qf where
 D := b ^ 6
 h := P.h
 R := P.R
 hD := pow_pos (lt_of_lt_of_le (by norm_num) P.hb) 6
 hR := P.R_pos
 K := P.K
 w := P.w

@[simp] theorem qkg {b : ℕ} {z : ℝ} (P : q3 b z) : (qal P).D = b ^ 6 := rfl
@[simp] theorem qkk {b : ℕ} {z : ℝ} (P : q3 b z) : (qal P).h = P.h := rfl
@[simp] theorem qki {b : ℕ} {z : ℝ} (P : q3 b z) : (qal P).R = P.R := rfl
@[simp] theorem qke {b : ℕ} {z : ℝ} (P : q3 b z) : (qal P).m = P.m := rfl
@[simp] theorem qkd {b : ℕ} {z : ℝ} (P : q3 b z) (j : ℕ) :
   (qal P).r j = P.r j := rfl
@[simp] theorem qkc {b : ℕ} {z : ℝ} (P : q3 b z) (j : ℕ) :
   (qal P).K j = P.K j := rfl
@[simp] theorem qkh {b : ℕ} {z : ℝ} (P : q3 b z) (j : ℕ) :
   (qal P).w j = P.w j := rfl
@[simp] theorem qj1 {b : ℕ} {z : ℝ} (P : q3 b z) :
   (qal P).qe9 = P.g := rfl

end qf

abbrev qs (F : qf) := (j : Fin (F.h + 1)) × Fin (F.r j.val)

def qaw (F : qf) (ℓ : Fin F.m) : qs F :=
 ⟨⟨0, Nat.succ_pos _⟩, ℓ⟩

def qao (F : qf) (j : Fin F.h) (x : Fin (F.r (j.val + 1))) : qs F :=
 ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, x⟩

def anc (F : qf) (v : qs F) (k : ℕ) (hvk : v.1.val <= k) (hkh : k <= F.h) :
   qs F :=
 ⟨⟨k, Nat.lt_succ_of_le hkh⟩,
   ⟨v.2.val / F.D ^ (k - v.1.val), by
     have hpos : 0 < F.D ^ (k - v.1.val) := pow_pos F.hD _
     rw [Nat.div_lt_iff_lt_mul hpos, <- F.qjs hvk hkh]
     exact v.2.isLt⟩⟩

def IsAnc (F : qf) (u v : qs F) : Prop :=
 v.1.val <= u.1.val ∧ v.2.val / F.D ^ (u.1.val - v.1.val) = u.2.val

instance instDecidableIsAnc (F : qf) (u v : qs F) : Decidable (IsAnc F u v) :=
 inferInstanceAs (Decidable (_ ∧ _))

theorem qit (F : qf) (u : qs F) : IsAnc F u u := by
 simp [IsAnc]

theorem qic (F : qf) {u v w : qs F}
   (huv : IsAnc F u v) (hvw : IsAnc F v w) : IsAnc F u w := by
 refine ⟨hvw.1.trans huv.1, ?_⟩
 rw [<- huv.2, <- hvw.2, Nat.div_div_eq_div_mul, <- pow_add,
   show v.1.val - w.1.val + (u.1.val - v.1.val) = u.1.val - w.1.val by have := huv.1; have := hvw.1; omega]

theorem qi1 (F : qf) {u v : qs F}
   (huv : IsAnc F u v) (hvu : IsAnc F v u) : u = v := by
 rcases u with ⟨⟨i, hi⟩, x⟩
 rcases v with ⟨⟨j, hj⟩, y⟩
 have hij : i = j := by simp [IsAnc] at huv hvu; omega
 subst hij
 simp [IsAnc] at huv
 exact Sigma.ext rfl (heq_of_eq (Fin.ext huv.symm))

theorem qhn (F : qf) (v : qs F) (k : ℕ) (hvk : v.1.val <= k) (hkh : k <= F.h) :
   IsAnc F (anc F v k hvk hkh) v :=
 ⟨hvk, rfl⟩

theorem qbn (F : qf) {u1 u2 v : qs F}
   (h1 : IsAnc F u1 v) (h2 : IsAnc F u2 v) (hlvl : u1.1.val <= u2.1.val) :
   IsAnc F u2 u1 := by
 refine ⟨hlvl, ?_⟩
 rw [<- h1.2, Nat.div_div_eq_div_mul, <- pow_add,
   show u1.1.val - v.1.val + (u2.1.val - u1.1.val) = u2.1.val - v.1.val by have := h1.1; have := h2.1; omega, h2.2]

theorem qen (F : qf) {u1 u2 v : qs F}
   (h1 : IsAnc F u1 v) (h2 : IsAnc F u2 v) (hlvl : u1.1 = u2.1) : u1 = u2 :=
 qi1 F
   (qbn F h2 h1 (by simp [hlvl]))
   (qbn F h1 h2 (by simp [hlvl]))

def Comparable (F : qf) (u v : qs F) : Prop :=
 IsAnc F u v ∨ IsAnc F v u

theorem qiz (F : qf) {u v : qs F} (h : Comparable F u v) :
   Comparable F v u := h.symm

theorem qc6 (F : qf) {u1 u2 v : qs F}
   (h1 : IsAnc F u1 v) (h2 : IsAnc F u2 v) : Comparable F u1 u2 := by
 rcases le_total u1.1.val u2.1.val with hle | hle
 · exact Or.inr (qbn F h1 h2 hle)
 · exact Or.inl (qbn F h2 h1 hle)

def qb7 (F : qf) (u : qs F) : Finset (Fin F.m) :=
 Finset.univ.filter fun ℓ => IsAnc F u (qaw F ℓ)

theorem qcc (F : qf) (u : qs F) (ℓ : Fin F.m) :
   ℓ ∈ qb7 F u ↔ ℓ.val / F.D ^ u.1.val = u.2.val := by
 simp [qb7, IsAnc, qaw]

def qjd (F : qf) (u : qs F) : Fin F.m :=
 ⟨u.2.val * F.D ^ u.1.val, by
   have hlt := u.2.isLt
   have hmul := Nat.mul_lt_mul_of_pos_right hlt (pow_pos F.hD u.1.val)
   rwa [F.qcm (Nat.lt_succ_iff.mp u.1.isLt)] at hmul⟩

theorem qji (F : qf) (u : qs F) : qjd F u ∈ qb7 F u := by
 rw [qcc]
 exact Nat.mul_div_cancel _ (pow_pos F.hD u.1.val)

theorem qih (F : qf) (u : qs F) :
   (qb7 F u).card = F.D ^ u.1.val := by
 have hpos : 0 < F.D ^ u.1.val := pow_pos F.hD u.1.val
 have heq : (qb7 F u).card = (Finset.univ : Finset (Fin (F.D ^ u.1.val))).card := by
   refine Finset.card_bij
     (fun ℓ _ => ⟨ℓ.val % F.D ^ u.1.val, Nat.mod_lt _ hpos⟩) ?_ ?_ ?_
   · intro _ _; exact Finset.mem_univ _
   · intro a ha b hb hab
     have ha' := (qcc F u a).mp ha
     have hb' := (qcc F u b).mp hb
     have hmod : a.val % F.D ^ u.1.val = b.val % F.D ^ u.1.val := by simpa using congrArg Fin.val hab
     have hda := Nat.div_add_mod a.val (F.D ^ u.1.val)
     have hdb := Nat.div_add_mod b.val (F.D ^ u.1.val)
     exact Fin.ext (by rw [<- hda, <- hdb, ha', hb', hmod])
   · intro t _
     have hlt : u.2.val * F.D ^ u.1.val + t.val < F.m := by
       have h1 : (u.2.val + 1) * F.D ^ u.1.val <= F.r u.1.val * F.D ^ u.1.val :=
         Nat.mul_le_mul_right _ u.2.isLt
       rw [F.qcm (Nat.lt_succ_iff.mp u.1.isLt), add_mul, one_mul] at h1
       omega
     refine ⟨⟨u.2.val * F.D ^ u.1.val + t.val, hlt⟩, ?_, ?_⟩
     · rw [qcc]
       dsimp; rw [mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt t.isLt, add_zero]
     · exact Fin.ext (by simp [Nat.mod_eq_of_lt t.isLt])
 simpa using heq

abbrev qn (F : qf) :=
 (j : Fin F.h) -> Fin (F.r (j.val + 1)) -> Finset (Fin (F.K (j.val + 1)))

structure Guard (F : qf) (L : qn F) where
 lvl : Fin F.h
 node : Fin (F.r (lvl.val + 1))
 slot : Fin (F.K (lvl.val + 1))
 hslot : slot ∈ L lvl node
 copy : Fin (F.w (lvl.val + 1))

def Guard.qbb {F : qf} {L : qn F} (q : Guard F L) : qs F :=
 qao F q.lvl q.node

def Guard.qbi {F : qf} {L : qn F} (q : Guard F L) (ℓ : Fin F.m) : Prop :=
 IsAnc F q.qbb (qaw F ℓ)

def Guard.equivSigma (F : qf) (L : qn F) :
   Guard F L ≃
     Σ (j : Fin F.h) (x : Fin (F.r (j.val + 1)))
       (_ : {s : Fin (F.K (j.val + 1)) // s ∈ L j x}), Fin (F.w (j.val + 1)) where
 toFun q := ⟨q.lvl, q.node, ⟨q.slot, q.hslot⟩, q.copy⟩
 invFun t := ⟨t.1, t.2.1, t.2.2.1.1, t.2.2.1.2, t.2.2.2⟩
 left_inv q := by cases q; rfl
 right_inv t := by rcases t with ⟨j, x, ⟨s, hs⟩, c⟩; rfl

noncomputable instance instFintypeGuard (F : qf) (L : qn F) :
   Fintype (Guard F L) :=
 Fintype.ofEquiv _ (Guard.equivSigma F L).symm

theorem qij (F : qf) (L : qn F)
   (hL : ∀ j x, (L j x).card = 16) :
   Fintype.card (Guard F L) = F.qe9 := by
 classical
 rw [Fintype.card_congr (Guard.equivSigma F L)]
 rw [Fintype.card_sigma]
 rw [qf.qe9, <- qf.qfm, Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro j _
 rw [Fintype.card_sigma]
 have hinner : ∀ x : Fin (F.r (j.val + 1)),
     Fintype.card (Σ _ : {s : Fin (F.K (j.val + 1)) // s ∈ L j x}, Fin (F.w (j.val + 1))) =
       16 * F.w (j.val + 1) := by
   intro x
   rw [Fintype.card_sigma]
   simp [hL j x]
 simp_rw [hinner]
 rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
 ring

abbrev OldVert (F : qf) (L : qn F) := Fin F.m ⊕ Guard F L

def q0 (F : qf) (L : qn F) : SimpleGraph (OldVert F L) where
 Adj u v :=
   match u, v with
   | Sum.inl _, Sum.inl _ => False
   | Sum.inl ℓ, Sum.inr q => q.qbi ℓ
   | Sum.inr q, Sum.inl ℓ => q.qbi ℓ
   | Sum.inr q1, Sum.inr q2 =>
       q1 ≠ q2 ∧ (Comparable F q1.qbb q2.qbb ∨
         (q1.lvl = q2.lvl ∧ q1.slot.val = q2.slot.val))
 symm := ⟨fun u v h => by
   cases u <;> cases v
   · exact h
   · exact h
   · exact h
   · exact ⟨h.1.symm, h.2.imp (qiz F) (fun hs => ⟨hs.1.symm, hs.2.symm⟩)⟩⟩
 loopless := ⟨fun u => by cases u <;> simp⟩

def qb9 (F : qf) (L : qn F) : Finset (OldVert F L) :=
 Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩

@[simp] theorem qbp (F : qf) (L : qn F) (v : OldVert F L) :
   v ∈ qb9 F L ↔ ∃ ℓ : Fin F.m, v = Sum.inl ℓ := by
 simp [qb9, eq_comm]

theorem qi3 (F : qf) (L : qn F) :
   (qb9 F L).card = F.m := by
 simp [qb9]

theorem qgn (F : qf) (L : qn F) :
   Indep (q0 F L) (qb9 F L) := by
 intro u hu v hv
 obtain ⟨ℓ1, rfl⟩ := (qbp F L u).mp hu
 obtain ⟨ℓ2, rfl⟩ := (qbp F L v).mp hv
 simp [q0]

theorem qc7 (F : qf) (L : qn F) (ℓ : Fin F.m)
   {x y : OldVert F L} (hxy : x ≠ y)
   (hx : (q0 F L).Adj (Sum.inl ℓ) x)
   (hy : (q0 F L).Adj (Sum.inl ℓ) y) :
   (q0 F L).Adj x y := by
 cases x with
 | inl _ => cases hx
 | inr q1 =>
   cases y with
   | inl _ => cases hy
   | inr q2 =>
     refine ⟨fun h => hxy (congrArg Sum.inr h), Or.inl ?_⟩
     exact qc6 F hx hy

theorem qdn (F : qf) (L : qn F)
   (I : Finset (Guard F L))
   (hI : ∀ q1 ∈ I, ∀ q2 ∈ I, ¬ (q0 F L).Adj (Sum.inr q1) (Sum.inr q2)) :
   (Finset.univ.filter fun ℓ : Fin F.m => ∃ q ∈ I, q.qbi ℓ).card <=
     ∑ j ∈ Finset.Icc 1 F.h, F.K j * F.D ^ j := by
 classical
 let key : Guard F L -> (j : Fin F.h) × Fin (F.K (j.val + 1)) := fun q => ⟨q.lvl, q.slot⟩
 have hkey_inj : Set.InjOn key (I : Set (Guard F L)) := by
   intro q1 h1 q2 h2 hEq
   by_contra hne
   have hl : q1.lvl = q2.lvl := congrArg Sigma.fst hEq
   have hs : q1.slot.val = q2.slot.val := by
     have := congrArg (fun p : (j : Fin F.h) × Fin (F.K (j.val + 1)) => p.2.val) hEq
     exact this
   exact hI q1 h1 q2 h2 ⟨hne, Or.inr ⟨hl, hs⟩⟩
 have hsub : (Finset.univ.filter fun ℓ : Fin F.m => ∃ q ∈ I, q.qbi ℓ) ⊆
     I.biUnion (fun q => qb7 F q.qbb) := by
   intro ℓ hℓ
   obtain ⟨q, hqI, hqc⟩ := (Finset.mem_filter.mp hℓ).2
   exact Finset.mem_biUnion.mpr ⟨q, hqI, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqc⟩⟩
 let wt : ((j : Fin F.h) × Fin (F.K (j.val + 1))) -> ℕ := fun p => F.D ^ (p.1.val + 1)
 calc (Finset.univ.filter fun ℓ : Fin F.m => ∃ q ∈ I, q.qbi ℓ).card
     <= (I.biUnion (fun q => qb7 F q.qbb)).card := Finset.card_le_card hsub
   _ <= ∑ q ∈ I, (qb7 F q.qbb).card := Finset.card_biUnion_le
   _ = ∑ q ∈ I, wt (key q) := by
       apply Finset.sum_congr rfl
       intro q _; exact qih F q.qbb
   _ = ∑ p ∈ I.image key, wt p := (Finset.sum_image hkey_inj).symm
   _ <= ∑ p : (j : Fin F.h) × Fin (F.K (j.val + 1)), wt p :=
       Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
   _ = ∑ j : Fin F.h, F.K (j.val + 1) * F.D ^ (j.val + 1) := by
       simp [wt, Fintype.sum_sigma, Finset.sum_const, smul_eq_mul]
   _ = ∑ j ∈ Finset.Icc 1 F.h, F.K j * F.D ^ j := qf.qfm F.h (fun j => F.K j * F.D ^ j)

theorem qeo (F : qf) (L : qn F)
   (I : Finset (OldVert F L)) (hI : Indep (q0 F L) I) :
   ((qb9 F L).filter fun v => ∃ u ∈ I, (q0 F L).Adj u v).card <=
     ∑ j ∈ Finset.Icc 1 F.h, F.K j * F.D ^ j := by
 classical
 let Ig : Finset (Guard F L) := Finset.univ.filter fun q => Sum.inr q ∈ I
 have hIg : ∀ q1 ∈ Ig, ∀ q2 ∈ Ig, ¬ (q0 F L).Adj (Sum.inr q1) (Sum.inr q2) := by
   intro q1 h1 q2 h2
   exact hI (Sum.inr q1) (Finset.mem_filter.mp h1).2 (Sum.inr q2) (Finset.mem_filter.mp h2).2
 have hcard_eq : ((qb9 F L).filter fun v => ∃ u ∈ I, (q0 F L).Adj u v).card <=
     (Finset.univ.filter fun ℓ : Fin F.m => ∃ q ∈ Ig, q.qbi ℓ).card := by
   refine Finset.card_le_card_of_injOn
     (fun v => match v with | Sum.inl ℓ => ℓ | Sum.inr _ => ⟨0, F.m_pos⟩) ?_ ?_
   · intro v hv
     obtain ⟨hvL, u, huI, huv⟩ := Finset.mem_filter.mp hv
     obtain ⟨ℓ, rfl⟩ := (qbp F L v).mp hvL
     cases u with
     | inl _ => cases huv
     | inr q =>
       exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, q,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, huI⟩, huv⟩
   · intro a ha b hb hab
     obtain ⟨ℓ1, rfl⟩ := (qbp F L a).mp (Finset.mem_filter.mp ha).1
     obtain ⟨ℓ2, rfl⟩ := (qbp F L b).mp (Finset.mem_filter.mp hb).1
     exact congrArg Sum.inl hab
 exact hcard_eq.trans (qdn F L Ig hIg)

end JSP496

end

section

namespace JSP496

open scoped BigOperators

open scoped Classical

abbrev qco (F : qf) (L : qn F) (b : ℕ) := OldVert F L × Fin b

def qau (F : qf) (L : qn F) (b : ℕ) : SimpleGraph (qco F L b) where
 Adj u v :=
   match u.1, v.1 with
   | Sum.inl _, Sum.inl _ => False
   | Sum.inl ℓ, Sum.inr q => q.qbi ℓ ∧ u.2 = v.2
   | Sum.inr q, Sum.inl ℓ => q.qbi ℓ ∧ u.2 = v.2
   | Sum.inr q1, Sum.inr q2 => (q0 F L).Adj (Sum.inr q1) (Sum.inr q2) ∧ u.2 ≠ v.2
 symm := ⟨fun u v h => by
   rcases u with ⟨u1, c1⟩; rcases v with ⟨v1, c2⟩
   cases u1 <;> cases v1
   · exact h
   · exact ⟨h.1, h.2.symm⟩
   · exact ⟨h.1, h.2.symm⟩
   · exact ⟨((q0 F L).adj_comm _ _).mp h.1, h.2.symm⟩⟩
 loopless := ⟨fun u => by
   rcases u with ⟨u1, c1⟩
   cases u1 <;> simp⟩

theorem qgg (F : qf) (L : qn F) (b : ℕ)
   (hcov : (∑ j ∈ Finset.Icc 1 F.h, F.K j * F.D ^ j) * b <= F.m)
   (I : Finset (qco F L b))
   (hI : Indep (qau F L b) I)
   (hIg_only : ∀ u ∈ I, ∃ q : Guard F L, ∃ c : Fin b, u = (Sum.inr q, c)) :
   (Finset.univ.filter fun p : Fin F.m × Fin b =>
     ∃ u ∈ I, (qau F L b).Adj u (Sum.inl p.1, p.2)).card <= 2 * F.m := by
 let colorsOf : Guard F L -> Finset (Fin b) :=
   fun q => Finset.univ.filter fun c => (Sum.inr q, c) ∈ I
 let multi : Finset (Guard F L) := Finset.univ.filter fun q => 2 <= (colorsOf q).card
 have hmulti_indep : ∀ q1 ∈ multi, ∀ q2 ∈ multi,
     ¬ (q0 F L).Adj (Sum.inr q1) (Sum.inr q2) := by
   intro q1 h1 q2 h2 hadj
   have hc1 : 2 <= (colorsOf q1).card := (Finset.mem_filter.mp h1).2
   have hc2 : 2 <= (colorsOf q2).card := (Finset.mem_filter.mp h2).2
   obtain ⟨c1, hc1m⟩ := Finset.card_pos.mp (by omega : 0 < (colorsOf q1).card)
   obtain ⟨c2, hc2m, hne⟩ := Finset.exists_mem_ne (by omega : 1 < (colorsOf q2).card) c1
   exact hI (Sum.inr q1, c1) (Finset.mem_filter.mp hc1m).2
     (Sum.inr q2, c2) (Finset.mem_filter.mp hc2m).2 ⟨hadj, hne.symm⟩
 let domC : Fin F.m -> Finset (Fin b) :=
   fun ℓ => Finset.univ.filter fun c => ∃ u ∈ I, (qau F L b).Adj u (Sum.inl ℓ, c)
 let badL : Finset (Fin F.m) := Finset.univ.filter fun ℓ => ∃ q ∈ multi, q.qbi ℓ
 have hbad_card : badL.card * b <= F.m :=
   (Nat.mul_le_mul_right b (qdn F L multi hmulti_indep)).trans hcov
 have hnot_bad : ∀ ℓ : Fin F.m, ℓ ∉ badL -> (domC ℓ).card <= 1 := by
   intro ℓ hℓ
   by_contra hgt
   obtain ⟨c1, hc1, c2, hc2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (domC ℓ).card)
   obtain ⟨u1, hu1I, hadj1⟩ := (Finset.mem_filter.mp hc1).2
   obtain ⟨u2, hu2I, hadj2⟩ := (Finset.mem_filter.mp hc2).2
   obtain ⟨q1, d1, rfl⟩ := hIg_only u1 hu1I
   obtain ⟨q2, d2, rfl⟩ := hIg_only u2 hu2I
   have hq1_cov : q1.qbi ℓ := hadj1.1
   have hd1 : d1 = c1 := hadj1.2
   have hq2_cov : q2.qbi ℓ := hadj2.1
   have hd2 : d2 = c2 := hadj2.2
   subst hd1; subst hd2
   have hqeq : q1 = q2 := by
     by_contra hqne
     have hold : (q0 F L).Adj (Sum.inr q1) (Sum.inr q2) :=
       qc7 F L ℓ (fun h => hqne (Sum.inr.inj h)) hq1_cov hq2_cov
     exact hI (Sum.inr q1, d1) hu1I (Sum.inr q2, d2) hu2I ⟨hold, hne⟩
   subst hqeq
   have h2c : 2 <= (colorsOf q1).card := Finset.one_lt_card.mpr
     ⟨d1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu1I⟩,
      d2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu2I⟩, hne⟩
   exact hℓ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, q1,
     Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2c⟩, hq1_cov⟩)
 have hsum_eq : (Finset.univ.filter fun p : Fin F.m × Fin b =>
     ∃ u ∈ I, (qau F L b).Adj u (Sum.inl p.1, p.2)).card =
     ∑ ℓ : Fin F.m, (domC ℓ).card := by
   rw [<- Finset.card_sigma]
   refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
   · intro p hp
     exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩⟩
   · intro p1 _ p2 _ h
     exact Prod.ext (congrArg Sigma.fst h) (by simpa using congrArg Sigma.snd h)
   · rintro ⟨ℓ, c⟩ hs
     refine ⟨(ℓ, c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).2).2⟩, rfl⟩
 rw [hsum_eq]
 have hle_per : ∀ ℓ : Fin F.m, (domC ℓ).card <= 1 + if ℓ ∈ badL then b else 0 := by
   intro ℓ
   by_cases hℓ : ℓ ∈ badL
   · have : (domC ℓ).card <= b := by simpa using Finset.card_le_univ (domC ℓ)
     simp [hℓ]; omega
   · simp [hℓ, hnot_bad ℓ hℓ]
 calc ∑ ℓ : Fin F.m, (domC ℓ).card
     <= ∑ ℓ : Fin F.m, (1 + if ℓ ∈ badL then b else 0) :=
       Finset.sum_le_sum fun ℓ _ => hle_per ℓ
   _ = (∑ _ℓ : Fin F.m, 1) + ∑ ℓ : Fin F.m, (if ℓ ∈ badL then b else 0) :=
       Finset.sum_add_distrib
   _ = F.m + badL.card * b := by simp
   _ <= 2 * F.m := by omega

theorem qhw (F : qf) (L : qn F) (b : ℕ) (hb : 2 <= b)
   (S : Finset (OldVert F L)) (hS : MIS (q0 F L) S) :
   MIS (qau F L b) (S ×ˢ (Finset.univ : Finset (Fin b))) := by
 refine ⟨?_, ?_⟩
 · intro u hu v hv hadj
   have huS : u.1 ∈ S := (Finset.mem_product.mp hu).1
   have hvS : v.1 ∈ S := (Finset.mem_product.mp hv).1
   have hold : (q0 F L).Adj u.1 v.1 := by
     rcases u with ⟨u1, c1⟩; rcases v with ⟨v1, c2⟩
     cases u1 <;> cases v1
     · exact hadj
     · exact hadj.1
     · exact hadj.1
     · exact hadj.1
   exact hS.1 u.1 huS v.1 hvS hold
 · rintro ⟨v, c⟩ hvc
   have hvS : v ∉ S := fun h => hvc (Finset.mem_product.mpr ⟨h, Finset.mem_univ _⟩)
   obtain ⟨u, huS, hadj⟩ := hS.2 v hvS
   cases u with
   | inl ℓ =>
     cases v with
     | inl _ => cases hadj
     | inr q =>
       exact ⟨(Sum.inl ℓ, c), Finset.mem_product.mpr ⟨huS, Finset.mem_univ _⟩, ⟨hadj, rfl⟩⟩
   | inr q1 =>
     cases v with
     | inl ℓ =>
       exact ⟨(Sum.inr q1, c), Finset.mem_product.mpr ⟨huS, Finset.mem_univ _⟩, ⟨hadj, rfl⟩⟩
     | inr q2 =>
       obtain ⟨c', _, hne⟩ := Finset.exists_mem_ne (s := (Finset.univ : Finset (Fin b)))
         (by simpa using (show 1 < b by omega)) c
       exact ⟨(Sum.inr q1, c'), Finset.mem_product.mpr ⟨huS, Finset.mem_univ _⟩, ⟨hadj, hne⟩⟩

noncomputable def qb4 {F : qf} {L : qn F} {b : ℕ}
   (T : Finset (qco F L b)) : Finset (OldVert F L) :=
 Finset.univ.filter fun v => ∃ c : Fin b, (v, c) ∈ T

theorem qff (F : qf) (L : qn F) (b : ℕ) (hb : 2 <= b)
   (T : Finset (qco F L b)) (hT : Hits (qau F L b) T) :
   Hits (q0 F L) (qb4 T) := by
 intro S hS
 obtain ⟨⟨v, c⟩, hvS, hvT⟩ := hT (S ×ˢ Finset.univ) (qhw F L b hb S hS)
 exact ⟨v, (Finset.mem_product.mp hvS).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c, hvT⟩⟩

noncomputable def qgy (F : qf) (L : qn F) (b : ℕ) : ℕ :=
 Fintype.card (qco F L b)

noncomputable def liftEquiv (F : qf) (L : qn F) (b : ℕ) :
   qco F L b ≃ Fin (qgy F L b) :=
 Fintype.equivFin (qco F L b)

noncomputable def qt (F : qf) (L : qn F) (b : ℕ) :
   q9 b (qgy F L b) :=
 let e := liftEquiv F L b
 { graph :=
     { Adj := fun x y => (qau F L b).Adj (e.symm x) (e.symm y)
       symm := ⟨fun _ _ h => ((qau F L b).adj_comm _ _).mp h⟩
       loopless := ⟨fun x => (qau F L b).loopless.irrefl (e.symm x)⟩ }
   leaves := Finset.univ.filter fun x => (e.symm x).1.isLeft
   color := fun x => (e.symm x).2 }

theorem qha (F : qf) (L : qn F) (b : ℕ) :
   (qt F L b).Valid := by
 let e := liftEquiv F L b
 refine ⟨?_, ?_, ?_⟩
 · intro x hx y hy hadj
   have hxl := (Finset.mem_filter.mp hx).2
   have hyl := (Finset.mem_filter.mp hy).2
   rcases hx' : e.symm x with ⟨u1, c1⟩
   rcases hy' : e.symm y with ⟨v1, c2⟩
   rw [hx'] at hxl; rw [hy'] at hyl
   cases u1 <;> cases v1 <;> simp at hxl hyl
   change (qau F L b).Adj (e.symm x) (e.symm y) at hadj
   rw [hx', hy'] at hadj
   exact hadj
 · intro j x hx y hy hadj
   have hx' := (Finset.mem_filter.mp hx).2
   have hy' := (Finset.mem_filter.mp hy).2
   have hxl : ¬ (e.symm x).1.isLeft := by simpa [qt] using hx'.1
   have hyl : ¬ (e.symm y).1.isLeft := by simpa [qt] using hy'.1
   have hxc : (e.symm x).2 = j := hx'.2
   have hyc : (e.symm y).2 = j := hy'.2
   rcases hxe : e.symm x with ⟨u1, c1⟩
   rcases hye : e.symm y with ⟨v1, c2⟩
   rw [hxe] at hxl hxc; rw [hye] at hyl hyc
   cases u1 <;> cases v1 <;> simp at hxl hyl
   change (qau F L b).Adj (e.symm x) (e.symm y) at hadj
   rw [hxe, hye] at hadj
   exact hadj.2 (hxc.trans hyc.symm)
 · intro u v hu hv hadj
   have hul : ¬ (e.symm u).1.isLeft := by simpa [qt] using hu
   have hvl : (e.symm v).1.isLeft := by simpa [qt] using hv
   rcases hue : e.symm u with ⟨u1, c1⟩
   rcases hve : e.symm v with ⟨v1, c2⟩
   rw [hue] at hul; rw [hve] at hvl
   cases u1 <;> cases v1 <;> simp at hul hvl
   change (qau F L b).Adj (e.symm u) (e.symm v) at hadj
   rw [hue, hve] at hadj
   simpa [qt, e, hue, hve] using hadj.2

theorem qfg (F : qf) (L : qn F) (b : ℕ) :
   (qt F L b).leaves.card = b * F.m := by
 let e := liftEquiv F L b
 have hbij : (qt F L b).leaves.card =
     (Finset.univ : Finset (Fin F.m × Fin b)).card := by
   refine Finset.card_bij
     (fun x _ => (match (e.symm x).1 with | Sum.inl ℓ => ℓ | Sum.inr _ => ⟨0, F.m_pos⟩,
       (e.symm x).2)) ?_ ?_ ?_
   · intro _ _; exact Finset.mem_univ _
   · intro x hx y hy hxy
     have hxl : (e.symm x).1.isLeft := (Finset.mem_filter.mp hx).2
     have hyl : (e.symm y).1.isLeft := (Finset.mem_filter.mp hy).2
     rcases hxe : e.symm x with ⟨u1, c1⟩
     rcases hye : e.symm y with ⟨v1, c2⟩
     rw [hxe] at hxl; rw [hye] at hyl
     cases u1 <;> cases v1 <;> simp at hxl hyl
     simp only [hxe, hye] at hxy
     have h1 := congrArg Prod.fst hxy
     have h2 := congrArg Prod.snd hxy
     dsimp at h1 h2; subst h1; subst h2
     exact e.symm.injective (hxe.trans hye.symm)
   · rintro ⟨ℓ, c⟩ _
     refine ⟨e (Sum.inl ℓ, c), ?_, ?_⟩
     · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [e]⟩
     · simp [e]
 rw [hbij]; simp [mul_comm]

theorem qeg (F : qf) (L : qn F) (b : ℕ) (j : Fin b) :
   ((qt F L b).qae j).card = F.m := by
 let e := liftEquiv F L b
 have hbij : ((qt F L b).qae j).card = (Finset.univ : Finset (Fin F.m)).card := by
   refine Finset.card_bij
     (fun x _ => match (e.symm x).1 with | Sum.inl ℓ => ℓ | Sum.inr _ => ⟨0, F.m_pos⟩) ?_ ?_ ?_
   · intro _ _; exact Finset.mem_univ _
   · intro x hx y hy hxy
     have hx' := Finset.mem_filter.mp hx
     have hy' := Finset.mem_filter.mp hy
     have hxl : (e.symm x).1.isLeft := (Finset.mem_filter.mp hx'.1).2
     have hyl : (e.symm y).1.isLeft := (Finset.mem_filter.mp hy'.1).2
     have hxc : (e.symm x).2 = j := hx'.2
     have hyc : (e.symm y).2 = j := hy'.2
     rcases hxe : e.symm x with ⟨u1, c1⟩
     rcases hye : e.symm y with ⟨v1, c2⟩
     rw [hxe] at hxl hxc; rw [hye] at hyl hyc
     cases u1 <;> cases v1 <;> simp at hxl hyl
     simp only [hxe, hye] at hxy
     dsimp at hxy hxc hyc; subst hxy
     exact e.symm.injective (by rw [hxe, hye, hxc, hyc])
   · intro ℓ _
     refine ⟨e (Sum.inl ℓ, j), ?_, ?_⟩
     · refine Finset.mem_filter.mpr ⟨?_, by simp [qt, e]⟩
       exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [e]⟩
     · simp [e]
 simpa using hbij

theorem qea (F : qf) (L : qn F) (b : ℕ)
   (hL : ∀ i x, (L i x).card = 16) (j : Fin b) :
   ((qt F L b).qac j).card = F.qe9 := by
 let e := liftEquiv F L b
 have hbij : ((qt F L b).qac j).card =
     (Finset.univ : Finset (Guard F L)).card := by
   symm
   refine Finset.card_bij (fun q _ => e (Sum.inr q, j)) ?_ ?_ ?_
   · intro q _
     exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [qt, e],
       by simp [qt, e]⟩
   · intro q1 _ q2 _ h
     exact Sum.inr.inj (congrArg Prod.fst (e.injective h))
   · intro x hx
     have hnl : ¬ (e.symm x).1.isLeft := by
       simpa [q9.qac, qt, e] using (Finset.mem_filter.mp hx).2.1
     have hxc : (e.symm x).2 = j := (Finset.mem_filter.mp hx).2.2
     rcases hxe : e.symm x with ⟨u1, c⟩
     rw [hxe] at hnl hxc
     cases u1 with
     | inl _ => simp at hnl
     | inr q =>
       refine ⟨q, Finset.mem_univ _, ?_⟩
       dsimp at hxc; exact e.symm.injective (by simp [e, hxe, hxc])
 rw [hbij, Finset.card_univ, qij F L hL]

theorem qfk (F : qf) (L : qn F) (b : ℕ)
   (hcov : (∑ j ∈ Finset.Icc 1 F.h, F.K j * F.D ^ j) * b <= F.m) :
   (qt F L b).qbx (2 * (F.m : ℝ)) := by
 let e := liftEquiv F L b
 intro I hI hIg
 let I' : Finset (qco F L b) := I.map e.symm.toEmbedding
 have hI' : Indep (qau F L b) I' := by
   intro u hu v hv hadj
   obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hu
   obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hv
   exact hI x hx y hy hadj
 have hI'g : ∀ u ∈ I', ∃ q : Guard F L, ∃ c : Fin b, u = (Sum.inr q, c) := by
   intro u hu
   obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hu
   have hnl : ¬ (e.symm x).1.isLeft := by
     simpa [qt, e] using hIg x hx
   rcases hxe : e.symm x with ⟨u1, c⟩
   rw [hxe] at hnl
   cases u1 with
   | inl _ => simp at hnl
   | inr q => exact ⟨q, c, rfl⟩
 have hbd := qgg F L b hcov I' hI' hI'g
 have hcard : ((qt F L b).qep I).card <=
     (Finset.univ.filter fun p : Fin F.m × Fin b =>
       ∃ u ∈ I', (qau F L b).Adj u (Sum.inl p.1, p.2)).card := by
   refine Finset.card_le_card_of_injOn
     (fun x => (match (e.symm x).1 with | Sum.inl ℓ => ℓ | Sum.inr _ => ⟨0, F.m_pos⟩,
       (e.symm x).2)) ?_ ?_
   · intro x hx
     obtain ⟨hxL, u, huI, huv⟩ := Finset.mem_filter.mp hx
     have hxl : (e.symm x).1.isLeft := (Finset.mem_filter.mp hxL).2
     rcases hxe : e.symm x with ⟨u1, c⟩
     rw [hxe] at hxl
     cases u1 with
     | inr _ => simp at hxl
     | inl ℓ =>
       refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.symm u,
         Finset.mem_map.mpr ⟨u, huI, rfl⟩, ?_⟩
       change (qau F L b).Adj (e.symm u) (e.symm x) at huv
       simpa [hxe] using huv
   · intro x hx y hy hxy
     have hxl : (e.symm x).1.isLeft := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
     have hyl : (e.symm y).1.isLeft := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
     rcases hxe : e.symm x with ⟨u1, c1⟩
     rcases hye : e.symm y with ⟨v1, c2⟩
     rw [hxe] at hxl; rw [hye] at hyl
     cases u1 <;> cases v1 <;> simp at hxl hyl
     simp only [hxe, hye] at hxy
     have h1 := congrArg Prod.fst hxy
     have h2 := congrArg Prod.snd hxy
     dsimp at h1 h2; subst h1; subst h2
     exact e.symm.injective (hxe.trans hye.symm)
 exact_mod_cast hcard.trans hbd

theorem qgb (F : qf) (L : qn F) (b : ℕ)
   (T : Finset (Fin (qgy F L b))) :
   Hits (qt F L b).graph T ↔
     Hits (qau F L b) (T.map (liftEquiv F L b).symm.toEmbedding) := by
 let e := liftEquiv F L b
 have he : ∀ u v, (qt F L b).graph.Adj (e u) (e v) ↔ (qau F L b).Adj u v := by
   intro u v; simp [qt, e]
 constructor
 · intro hT S hS
   obtain ⟨x, hxS, hxT⟩ := hT (S.map e.toEmbedding) ((qb3 _ e _ he S).mp hS)
   obtain ⟨u, huS, rfl⟩ := Finset.mem_map.mp hxS
   exact ⟨u, huS, Finset.mem_map.mpr ⟨e u, hxT, by simp [e]⟩⟩
 · intro hT S hS
   let S' := S.map e.symm.toEmbedding
   have hS'eq : S'.map e.toEmbedding = S := by ext x; simp [S']
   have hS' : MIS (qau F L b) S' := (qb3 _ e _ he S').mpr (by rwa [hS'eq])
   obtain ⟨u, huS', huT'⟩ := hT S' hS'
   obtain ⟨x, hxS, rfl⟩ := Finset.mem_map.mp huS'
   obtain ⟨y, hyT, hyx⟩ := Finset.mem_map.mp huT'
   exact ⟨x, hxS, e.symm.injective hyx ▸ hyT⟩

end JSP496

end

section

namespace JSP496

open scoped BigOperators

open scoped Classical

noncomputable def qar (F : qf) (L : qn F)
   (D : Finset (OldVert F L)) (j : Fin F.h) (x : Fin (F.r (j.val + 1))) :
   Finset (Fin (F.K (j.val + 1))) :=
 (L j x).filter fun s =>
   ∃ (hs : s ∈ L j x) (c : Fin (F.w (j.val + 1))), Sum.inr ⟨j, x, s, hs, c⟩ ∉ D

def qv (F : qf) (L : qn F)
   (D : Finset (OldVert F L)) (u : qs F) : Prop :=
 if h0 : u.1.val = 0 then
   Sum.inl ⟨u.2.val, by simpa [h0, qf.r_zero] using u.2.isLt⟩ ∉ D
 else
   8 <= (qar F L D
     ⟨u.1.val - 1, by have := u.1.isLt; omega⟩
     ⟨u.2.val, by rw [Nat.sub_add_cancel (by omega)]; exact u.2.isLt⟩).card

theorem qdi (F : qf) (L : qn F)
   (D : Finset (OldVert F L)) (ℓ : Fin F.m) :
   qv F L D (qaw F ℓ) ↔ Sum.inl ℓ ∉ D := by
 simp [qv, qaw]

theorem qck (F : qf) (L : qn F)
   (D : Finset (OldVert F L)) (j : Fin F.h) (x : Fin (F.r (j.val + 1))) :
   qv F L D (qao F j x) ↔ 8 <= (qar F L D j x).card := by
 simp [qv, qao]

def qa1 (F : qf) (L : qn F) (cap : ℕ -> ℕ)
   (D : Finset (OldVert F L)) : Prop :=
 (∀ u : qs F, u.1.val = F.h -> qv F L D u) ∧
 ∀ j : Fin F.h,
   (Finset.univ.filter fun x : Fin (F.r j.val) =>
     ¬ qv F L D ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, x⟩).card <= cap (j.val + 1)

theorem qi6 (F : qf) (L : qn F) (cap : ℕ -> ℕ)
   (D : Finset (OldVert F L))
   (hhall : ∀ j : Fin F.h, qdj (F.r (j.val + 1)) (F.K (j.val + 1)) (cap (j.val + 1)) (L j))
   (hrep : qa1 F L cap D) :
   ∃ S : Finset (OldVert F L), MIS (q0 F L) S ∧ ∀ v ∈ S, v ∉ D := by
 rcases hrep with ⟨hroots, hunavail⟩

 let cand : Finset (qs F) := Finset.univ.filter fun u =>
   qv F L D u ∧ 0 < u.1.val ∧
     ∃ v : qs F, v.1.val + 1 = u.1.val ∧ IsAnc F u v ∧ ¬ qv F L D v

 let M : Finset (qs F) := cand.filter fun u => ∀ w ∈ cand, IsAnc F w u -> w = u
 have hM_sub : M ⊆ cand := Finset.filter_subset _ _

 have hcov_dmg : ∀ ℓ : Fin F.m, Sum.inl ℓ ∈ D -> ∃ u ∈ M, IsAnc F u (qaw F ℓ) := by
   intro ℓ hℓD
   let kSet : Finset ℕ := (Finset.range (F.h + 1)).filter fun k =>
     ∃ hk : k <= F.h, qv F L D (anc F (qaw F ℓ) k (Nat.zero_le _) hk)
   have hkne : kSet.Nonempty := ⟨F.h, Finset.mem_filter.mpr
     ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), le_rfl, hroots _ rfl⟩⟩
   let k0 := kSet.min' hkne
   have hk0_mem : k0 ∈ kSet := Finset.min'_mem kSet hkne
   obtain ⟨_, hk0h, hk0_avail⟩ := Finset.mem_filter.mp hk0_mem
   have hk0_pos : 0 < k0 := by
     by_contra h0
     have hk0z : k0 = 0 := by omega
     have ha0 : qv F L D (anc F (qaw F ℓ) 0 (Nat.zero_le _) (Nat.zero_le _)) := by
       simpa [hk0z] using hk0_avail
     have heq : anc F (qaw F ℓ) 0 (Nat.zero_le _) (Nat.zero_le _) = qaw F ℓ :=
       Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.div_one _)))
     rw [heq, qdi] at ha0
     exact ha0 hℓD
   let u0 := anc F (qaw F ℓ) k0 (Nat.zero_le _) hk0h
   let v0 := anc F (qaw F ℓ) (k0 - 1) (Nat.zero_le _) (by omega)
   have hv0_na : ¬ qv F L D v0 := by
     intro hv0a
     have hm : k0 - 1 ∈ kSet := Finset.mem_filter.mpr
       ⟨Finset.mem_range.mpr (by omega), by omega, hv0a⟩
     have hle := Finset.min'_le kSet (k0 - 1) hm
     omega
   have hu0_cand : u0 ∈ cand := by
     refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk0_avail, hk0_pos, v0, ?_, ?_, hv0_na⟩
     · change k0 - 1 + 1 = k0; omega
     · exact qbn F (qhn F _ _ _ _) (qhn F _ _ _ _)
         (show k0 - 1 <= k0 by omega)
   let above : Finset (qs F) := cand.filter fun w => IsAnc F w u0
   have habove_ne : above.Nonempty := ⟨u0, Finset.mem_filter.mpr ⟨hu0_cand, qit F u0⟩⟩
   obtain ⟨w, hw_mem, hw_max⟩ := Finset.exists_max_image above (fun w => w.1.val) habove_ne
   obtain ⟨hw_cand, hwu0⟩ := Finset.mem_filter.mp hw_mem
   refine ⟨w, Finset.mem_filter.mpr ⟨hw_cand, ?_⟩, qic F hwu0 (qhn F _ _ _ _)⟩
   intro w' hw'_cand hw'w
   have hw'_ab : w' ∈ above := Finset.mem_filter.mpr ⟨hw'_cand, qic F hw'w hwu0⟩
   have hle := hw_max w' hw'_ab
   have hge := hw'w.1
   exact qen F hw'w (qit F w) (Fin.ext (by omega))

 have hM_incomp : ∀ u1 ∈ M, ∀ u2 ∈ M, u1 ≠ u2 -> ¬ Comparable F u1 u2 := by
   intro u1 h1 u2 h2 hne hcomp
   rcases hcomp with h12 | h21
   · exact hne ((Finset.mem_filter.mp h2).2 u1 (hM_sub h1) h12)
   · exact hne ((Finset.mem_filter.mp h1).2 u2 (hM_sub h2) h21).symm

 let slice : (j : Fin F.h) -> Finset (Fin (F.r (j.val + 1))) :=
   fun j => Finset.univ.filter fun x => qao F j x ∈ M
 have hslice_avail : ∀ (j : Fin F.h) (x : Fin (F.r (j.val + 1))), x ∈ slice j ->
     qar F L D j x ⊆ L j x ∧ 8 <= (qar F L D j x).card := by
   intro j x hx
   have hxm : qao F j x ∈ cand := hM_sub (Finset.mem_filter.mp hx).2
   exact ⟨Finset.filter_subset _ _,
     (qck F L D j x).mp (Finset.mem_filter.mp hxm).2.1⟩
 have hslice_card : ∀ j : Fin F.h, (slice j).card <= cap (j.val + 1) := by
   intro j
   have hch : ∀ x : Fin (F.r (j.val + 1)), x ∈ slice j ->
       ∃ y : Fin (F.r j.val),
         IsAnc F (qao F j x) ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, y⟩ ∧
         ¬ qv F L D ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, y⟩ := by
     intro x hx
     obtain ⟨v, hvlvl, hanc, hvna⟩ := (Finset.mem_filter.mp (hM_sub (Finset.mem_filter.mp hx).2)).2.2.2
     rcases v with ⟨⟨vl, hvl⟩, vy⟩
     dsimp [qao] at hvlvl
     have : vl = j.val := by omega
     subst this
     exact ⟨vy, hanc, hvna⟩
   refine le_trans ?_ (hunavail j)
   refine Finset.card_le_card_of_injOn
     (fun x => if hx : x ∈ slice j then (hch x hx).choose else ⟨0, F.r_pos j.val⟩) ?_ ?_
   · intro x hx
     have hx' : x ∈ slice j := hx
     simp only [hx', dite_true]
     exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hch x hx').choose_spec.2⟩
   · intro x1 hx1 x2 hx2 heq
     have h1 : x1 ∈ slice j := hx1
     have h2 : x2 ∈ slice j := hx2
     simp only [h1, h2, dite_true] at heq
     have ha1 := (hch x1 h1).choose_spec.1
     have ha2 := (hch x2 h2).choose_spec.1
     rw [<- heq] at ha2
     have hnode := qen F ha1 ha2 rfl
     exact eq_of_heq (Sigma.ext_iff.mp hnode).2

 have hslot_ex : ∀ j : Fin F.h, ∃ f : Fin (F.r (j.val + 1)) -> Fin (F.K (j.val + 1)),
     (∀ x ∈ slice j, f x ∈ qar F L D j x) ∧
     (∀ x1 ∈ slice j, ∀ x2 ∈ slice j, f x1 = f x2 -> x1 = x2) := fun j =>
   (hhall j).2 (slice j) (hslice_card j) (qar F L D j) (hslice_avail j)
 let slotOf : (j : Fin F.h) -> Fin (F.r (j.val + 1)) -> Fin (F.K (j.val + 1)) :=
   fun j => (hslot_ex j).choose
 have hguard_ex : ∀ (u : qs F), u ∈ M ->
     ∃ q : Guard F L, q.qbb = u ∧ q.slot = slotOf q.lvl q.node ∧ Sum.inr q ∉ D := by
   intro u hu
   rcases u with ⟨⟨k, hk⟩, y⟩
   have hpos : 0 < k := (Finset.mem_filter.mp (hM_sub hu)).2.2.1
   obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
   let j : Fin F.h := ⟨k', by omega⟩
   let x : Fin (F.r (j.val + 1)) := y
   have hxs : x ∈ slice j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
   have hsurv : slotOf j x ∈ qar F L D j x := (hslot_ex j).choose_spec.1 x hxs
   obtain ⟨hs, c, hnotD⟩ := (Finset.mem_filter.mp hsurv).2
   exact ⟨⟨j, x, slotOf j x, hs, c⟩, rfl, rfl, hnotD⟩
 let pickGuard : {u : qs F // u ∈ M} -> Guard F L :=
   fun u => (hguard_ex u.1 u.2).choose
 let Sguards : Finset (Guard F L) := M.attach.image pickGuard
 let Sleaves : Finset (Fin F.m) := Finset.univ.filter fun ℓ =>
   ∀ u ∈ M, ¬ IsAnc F u (qaw F ℓ)
 let S : Finset (OldVert F L) :=
   Sleaves.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ Sguards.map ⟨Sum.inr, Sum.inr_injective⟩
 have hmem_S_inl : ∀ ℓ, Sum.inl ℓ ∈ S ↔ ℓ ∈ Sleaves := by intro ℓ; simp [S]
 have hmem_S_inr : ∀ q, Sum.inr q ∈ S ↔ q ∈ Sguards := by intro q; simp [S]
 refine ⟨S, ⟨?_, ?_⟩, ?_⟩

 · intro a ha b hb hadj
   cases a with
   | inl ℓ1 =>
     cases b with
     | inl _ => exact hadj
     | inr q =>
       have hℓ := (hmem_S_inl ℓ1).mp ha
       obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ((hmem_S_inr q).mp hb)
       have htn := (hguard_ex u.1 u.2).choose_spec.1
       have hcov : IsAnc F u.1 (qaw F ℓ1) := htn ▸ hadj
       exact (Finset.mem_filter.mp hℓ).2 u.1 u.2 hcov
   | inr q1 =>
     cases b with
     | inl ℓ2 =>
       have hℓ := (hmem_S_inl ℓ2).mp hb
       obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ((hmem_S_inr q1).mp ha)
       have htn := (hguard_ex u.1 u.2).choose_spec.1
       have hcov : IsAnc F u.1 (qaw F ℓ2) := htn ▸ hadj
       exact (Finset.mem_filter.mp hℓ).2 u.1 u.2 hcov
     | inr q2 =>
       obtain ⟨u1, _, rfl⟩ := Finset.mem_image.mp ((hmem_S_inr q1).mp ha)
       obtain ⟨u2, _, rfl⟩ := Finset.mem_image.mp ((hmem_S_inr q2).mp hb)
       rcases hadj with ⟨hqne, hcomp | ⟨hlvl, hslot⟩⟩
       · have hune : u1.1 ≠ u2.1 := fun h => hqne (by
           have : u1 = u2 := Subtype.ext h; rw [this])
         have ht1 := (hguard_ex u1.1 u1.2).choose_spec.1
         have ht2 := (hguard_ex u2.1 u2.2).choose_spec.1
         rw [ht1, ht2] at hcomp
         exact hM_incomp u1.1 u1.2 u2.1 u2.2 hune hcomp
       · set g1 := pickGuard u1
         set g2 := pickGuard u2
         have ht1 : g1.qbb = u1.1 := (hguard_ex u1.1 u1.2).choose_spec.1
         have ht2 : g2.qbb = u2.1 := (hguard_ex u2.1 u2.2).choose_spec.1
         have hs1 : g1.slot = slotOf g1.lvl g1.node := (hguard_ex u1.1 u1.2).choose_spec.2.1
         have hs2 : g2.slot = slotOf g2.lvl g2.node := (hguard_ex u2.1 u2.2).choose_spec.2.1
         let x2' : Fin (F.r (g1.lvl.val + 1)) := ⟨g2.node.val, by rw [hlvl]; exact g2.node.isLt⟩
         have hx1s : g1.node ∈ slice g1.lvl :=
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, show g1.qbb ∈ M from ht1 ▸ u1.2⟩
         have hx2_eq : qao F g1.lvl x2' = g2.qbb := by
           rcases g1 with ⟨j1, n1, s1, hs1', c1⟩
           rcases g2 with ⟨j2, n2, s2, hs2', c2⟩
           dsimp at hlvl
           subst hlvl
           rfl
         have hx2s : x2' ∈ slice g1.lvl :=
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hx2_eq, ht2]; exact u2.2⟩
         have hslot_eq : slotOf g1.lvl g1.node = slotOf g1.lvl x2' := by
           apply Fin.ext
           rw [<- hs1, hslot, hs2]
           rcases g1 with ⟨j1, n1, s1, hs1', c1⟩
           rcases g2 with ⟨j2, n2, s2, hs2', c2⟩
           dsimp at hlvl
           subst hlvl
           rfl
         have hneq : g1.node = x2' := (hslot_ex g1.lvl).choose_spec.2 _ hx1s _ hx2s hslot_eq
         have hueq : u1.1 = u2.1 := by
           rw [<- ht1, <- ht2, <- hx2_eq, <- hneq]; rfl
         exact hqne (by have : u1 = u2 := Subtype.ext hueq; change pickGuard u1 = pickGuard u2; rw [this])

 · intro v hvS
   cases v with
   | inl ℓ =>
     have hnot : ℓ ∉ Sleaves := fun h => hvS ((hmem_S_inl ℓ).mpr h)
     simp only [Sleaves, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hnot
     obtain ⟨u, huM, hanc⟩ := hnot
     let q := pickGuard ⟨u, huM⟩
     refine ⟨Sum.inr q, (hmem_S_inr q).mpr (Finset.mem_image.mpr ⟨⟨u, huM⟩, Finset.mem_attach _ _, rfl⟩), ?_⟩
     change IsAnc F q.qbb (qaw F ℓ)
     rwa [(hguard_ex u huM).choose_spec.1]
   | inr q =>
     let ℓ := qjd F q.qbb
     have hqcov : q.qbi ℓ := (Finset.mem_filter.mp (qji F q.qbb)).2
     by_cases hℓ : ℓ ∈ Sleaves
     · exact ⟨Sum.inl ℓ, (hmem_S_inl ℓ).mpr hℓ, hqcov⟩
     · simp only [Sleaves, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hℓ
       obtain ⟨u, huM, hanc⟩ := hℓ
       let q' := pickGuard ⟨u, huM⟩
       have hq'S : Sum.inr q' ∈ S :=
         (hmem_S_inr q').mpr (Finset.mem_image.mpr ⟨⟨u, huM⟩, Finset.mem_attach _ _, rfl⟩)
       refine ⟨Sum.inr q', hq'S, fun heq => hvS (heq ▸ hq'S), Or.inl ?_⟩
       rw [(hguard_ex u huM).choose_spec.1]
       exact qc6 F hanc hqcov

 · intro v hvS
   cases v with
   | inl ℓ =>
     have hℓ := (hmem_S_inl ℓ).mp hvS
     intro hℓD
     obtain ⟨u, huM, hanc⟩ := hcov_dmg ℓ hℓD
     exact (Finset.mem_filter.mp hℓ).2 u huM hanc
   | inr q =>
     obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ((hmem_S_inr q).mp hvS)
     exact (hguard_ex u.1 u.2).choose_spec.2.2

theorem qc2 (F : qf) (L : qn F) (cap : ℕ -> ℕ)
   (D : Finset (OldVert F L))
   (hhall : ∀ j : Fin F.h, qdj (F.r (j.val + 1)) (F.K (j.val + 1)) (cap (j.val + 1)) (L j))
   (hrep : qa1 F L cap D) :
   ¬ Hits (q0 F L) D := by
 intro hhits
 obtain ⟨S, hS, hdisj⟩ := qi6 F L cap D hhall hrep
 obtain ⟨v, hvS, hvD⟩ := hhits S hS
 exact hdisj v hvS hvD

end JSP496

end

section

namespace JSP496

open scoped BigOperators
open Filter OAI.LeanBlast.SecondKahnKalai

open scoped Classical

noncomputable section

private lemma qc5 {X : Type*} [Fintype X] [DecidableEq X]
   {p : ℝ} (hp0 : 0 <= p) (hp1 : p <= 1) :
   ∑ W : Finset X, qc p W = 1 :=
 (qx (X := X) p hp0 hp1).total

private lemma qfb {X Y : Type*} [Fintype X] [Fintype Y]
   [DecidableEq X] [DecidableEq Y] (e : X ≃ Y) (p : ℝ) (W : Finset X) :
   qc p (W.map e.toEmbedding) = qc p W := by
 rw [qy, qy, Finset.card_map, Fintype.card_congr e]

theorem qey {X Y : Type*} [Fintype X] [Fintype Y]
   [DecidableEq X] [DecidableEq Y] (e : X ≃ Y) (p : ℝ) (E : Finset Y -> Prop) :
   qb p E = qb p (fun W => E (W.map e.toEmbedding)) := by
 unfold qb
 symm
 refine Finset.sum_bij (fun W _ => W.map e.toEmbedding) ?_ ?_ ?_ ?_
 · intro _ _; exact Finset.mem_univ _
 · intro W1 _ W2 _ h
   ext x
   simpa using Finset.ext_iff.mp h (e x)
 · intro U _
   refine ⟨U.map e.symm.toEmbedding, Finset.mem_univ _, ?_⟩
   ext y; simp
 · intro W _
   dsimp only
   rw [qfb]

private lemma qgq {ι : Type*} [DecidableEq ι]
   (s : Finset ι) (f : ι -> ℝ) (c : ℝ)
   (h0 : ∀ i ∈ s, 0 <= f i) (hle : ∀ i ∈ s, f i <= c) :
   ∏ i ∈ s, f i <= c ^ s.card := by
 induction s using Finset.induction_on with
 | empty => simp
 | @insert a s ha ih =>
   rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
   have ha0 : 0 <= f a := h0 a (Finset.mem_insert_self a s)
   have hale : f a <= c := hle a (Finset.mem_insert_self a s)
   have hs0 : 0 <= ∏ i ∈ s, f i :=
     Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
   have hsle : ∏ i ∈ s, f i <= c ^ s.card :=
     ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => hle i (Finset.mem_insert_of_mem hi))
   exact mul_le_mul hale hsle hs0 (ha0.trans hale)

private lemma qde {X : Type*} [Fintype X] [DecidableEq X]
   {p : ℝ} (hp0 : 0 <= p) (hp1 : p <= 1) (A : Finset X) (f g : Finset X -> ℝ)
   (hf : ∀ W, f W = f (W ∩ A)) (hg : ∀ W, g W = g (W \ A)) :
   qk p (fun W => f W * g W) =
     qk p f * qk p g := by
 let P1 := {x : X // x ∈ A}
 let P2 := {x : X // x ∉ A}
 let join : Finset P1 × Finset P2 -> Finset X := fun uv =>
   Finset.univ.filter fun x =>
     if hx : x ∈ A then (⟨x, hx⟩ : P1) ∈ uv.1 else (⟨x, hx⟩ : P2) ∈ uv.2
 have hwt_join : ∀ (U : Finset P1) (V : Finset P2),
     qc p (join (U, V)) = qc p U * qc p V := by
   intro U V
   unfold qc
   rw [<- Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ A)]
   congr 1
   · symm
     refine Finset.prod_bij (fun (a : P1) _ => a.1) ?_ ?_ ?_ ?_
     · intro a _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩
     · intro a1 _ a2 _ h; exact Subtype.ext h
     · intro x hx; exact ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩
     · intro a _; simp [join, a.2]
   · symm
     refine Finset.prod_bij (fun (b : P2) _ => b.1) ?_ ?_ ?_ ?_
     · intro b _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩
     · intro b1 _ b2 _ h; exact Subtype.ext h
     · intro x hx; exact ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩
     · intro b _; simp [join, b.2]
 have hsplit : ∀ h : Finset X -> ℝ,
     qk p h =
       ∑ U : Finset P1, ∑ V : Finset P2,
         qc p U * qc p V * h (join (U, V)) := by
   intro h
   unfold qk
   rw [<- Fintype.sum_prod_type']
   symm
   refine Finset.sum_bij (fun uv _ => join uv) ?_ ?_ ?_ ?_
   · intro _ _; exact Finset.mem_univ _
   · rintro ⟨U1, V1⟩ _ ⟨U2, V2⟩ _ heq
     apply Prod.ext
     · ext a; simpa [join, a.2] using Finset.ext_iff.mp heq a.1
     · ext b; simpa [join, b.2] using Finset.ext_iff.mp heq b.1
   · intro W _
     refine ⟨(Finset.univ.filter fun a : P1 => a.1 ∈ W,
              Finset.univ.filter fun b : P2 => b.1 ∈ W), Finset.mem_univ _, ?_⟩
     ext x; by_cases hx : x ∈ A <;> simp [join]
   · rintro ⟨U, V⟩ _; rw [hwt_join]
 let f' : Finset P1 -> ℝ := fun U => f (join (U, ∅))
 let g' : Finset P2 -> ℝ := fun V => g (join (∅, V))
 have hf_eq : ∀ U V, f (join (U, V)) = f' U := by
   intro U V
   dsimp only [f']
   rw [hf (join (U, V)), hf (join (U, ∅))]
   congr 1; ext x; by_cases hx : x ∈ A <;> simp [join, hx]
 have hg_eq : ∀ U V, g (join (U, V)) = g' V := by
   intro U V
   dsimp only [g']
   rw [hg (join (U, V)), hg (join (∅, V))]
   congr 1; ext x; by_cases hx : x ∈ A <;> simp [join, hx]
 rw [hsplit (fun W => f W * g W), hsplit f, hsplit g]
 simp_rw [hf_eq, hg_eq]
 have h1 : ∑ U : Finset P1, ∑ V : Finset P2, qc p U * qc p V * f' U =
     ∑ U : Finset P1, qc p U * f' U := by
   apply Finset.sum_congr rfl; intro U _
   have hstep : ∑ V : Finset P2, qc p U * qc p V * f' U =
       (qc p U * f' U) * ∑ V : Finset P2, qc p V := by
     rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun V _ => by ring
   rw [hstep, qc5 (X := P2) hp0 hp1, mul_one]
 have h2 : ∑ U : Finset P1, ∑ V : Finset P2, qc p U * qc p V * g' V =
     ∑ V : Finset P2, qc p V * g' V := by
   have : ∀ U : Finset P1, ∑ V : Finset P2, qc p U * qc p V * g' V =
       qc p U * ∑ V : Finset P2, qc p V * g' V := by
     intro U; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro V _; ring
   simp_rw [this]
   rw [show (∑ U : Finset P1, qc p U * ∑ V : Finset P2, qc p V * g' V) =
       (∑ U : Finset P1, qc p U) * ∑ V : Finset P2, qc p V * g' V from
     (Finset.sum_mul _ _ _).symm, qc5 (X := P1) hp0 hp1, one_mul]
 rw [h1, h2, Finset.sum_mul]
 apply Finset.sum_congr rfl; intro U _
 rw [Finset.mul_sum]
 apply Finset.sum_congr rfl; intro V _
 ring

private theorem qcw {X ι : Type*} [Fintype X] [DecidableEq X]
   [DecidableEq ι] {p : ℝ} (hp0 : 0 <= p) (hp1 : p <= 1)
   (S : Finset ι) (B : ι -> Finset X) (hdisj : (S : Set ι).PairwiseDisjoint B)
   (E : ι -> Finset X -> Prop)
   (hloc : ∀ i ∈ S, ∀ W, E i W ↔ E i (W ∩ B i)) :
   qb p (fun W => ∀ i ∈ S, E i W) =
     ∏ i ∈ S, qb p (E i) := by
 induction S using Finset.induction_on with
 | empty =>
   simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Finset.prod_empty]
   exact (qx (X := X) p hp0 hp1).qjg
 | @insert a s ha ih =>
   rw [Finset.prod_insert ha]
   have hs_disj : (s : Set ι).PairwiseDisjoint B :=
     hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a s))
   have hs_loc : ∀ i ∈ s, ∀ W, E i W ↔ E i (W ∩ B i) :=
     fun i hi => hloc i (Finset.mem_insert_of_mem hi)
   let f : Finset X -> ℝ := fun W => if E a W then 1 else 0
   let g : Finset X -> ℝ := fun W => if ∀ i ∈ s, E i W then 1 else 0
   have hf : ∀ W, f W = f (W ∩ B a) := by
     intro W; simp only [f, <- hloc a (Finset.mem_insert_self a s) W]
   have hg : ∀ W, g W = g (W \ B a) := by
     intro W; simp only [g]
     have hiff : (∀ i ∈ s, E i W) ↔ (∀ i ∈ s, E i (W \ B a)) := by
       apply forall₂_congr; intro i hi
       rw [hs_loc i hi W, hs_loc i hi (W \ B a)]
       have hda : Disjoint (B i) (B a) :=
         hdisj (Finset.mem_insert_of_mem hi) (Finset.mem_insert_self a s) (fun h => ha (h ▸ hi))
       have heq : (W \ B a) ∩ B i = W ∩ B i := by
         ext x; simp only [Finset.mem_inter, Finset.mem_sdiff]
         exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, Finset.disjoint_left.mp hda h.2⟩, h.2⟩⟩
       rw [heq]
     simp [hiff]
   rw [q6 (P := fun W => ∀ i ∈ insert a s, E i W),
     q6 (P := E a), <- ih hs_disj hs_loc,
     q6 (P := fun W => ∀ i ∈ s, E i W)]
   have hconv : qk p (fun W => if ∀ i ∈ insert a s, E i W then (1 : ℝ) else 0) =
       qk p (fun W => f W * g W) := by
     unfold qk
     apply Finset.sum_congr rfl; intro W _; congr 1
     simp only [f, g, Finset.mem_insert, forall_eq_or_imp]
     by_cases h1 : E a W <;> by_cases h2 : ∀ i ∈ s, E i W <;> simp [h1, h2]
   have hmul' := qde hp0 hp1 (B a) f g hf hg
   have hrf : qk p f = qk p (fun W => if E a W then 1 else 0) := rfl
   have hrg : qk p g = qk p (fun W => if ∀ i ∈ s, E i W then 1 else 0) := rfl
   convert hconv.trans (hmul'.trans (by rw [hrf, hrg]))

theorem qc9 {V C : Type*} [Fintype V] [Fintype C]
   [DecidableEq V] [DecidableEq C] {p : ℝ} (hp0 : 0 <= p) (hp1 : p <= 1)
   (E : Finset V -> Prop) :
   qb (X := V × C) p
       (fun W => E (Finset.univ.filter fun v => ∃ c : C, (v, c) ∈ W)) =
     qb (X := V) (1 - (1 - p) ^ Fintype.card C) E := by
 let supp : (V -> Finset C) -> Finset V := fun φ => Finset.univ.filter fun v => (φ v).Nonempty
 let toSet : (V -> Finset C) -> Finset (V × C) := fun φ => Finset.univ.filter fun x => x.2 ∈ φ x.1
 have hwt : ∀ φ : V -> Finset C,
     qc p (toSet φ) = ∏ v : V, qc p (φ v) := by
   intro φ
   unfold qc
   rw [Fintype.prod_prod_type]
   apply Finset.prod_congr rfl; intro v _
   apply Finset.prod_congr rfl; intro c _
   simp [toSet]
 have hsupp_eq : ∀ φ : V -> Finset C,
     (Finset.univ.filter fun v => ∃ c : C, (v, c) ∈ toSet φ) = supp φ := by
   intro φ; ext v
   simp only [supp, toSet, Finset.mem_filter, Finset.mem_univ, true_and]
   rfl
 have hlhs : qb (X := V × C) p
       (fun W => E (Finset.univ.filter fun v => ∃ c : C, (v, c) ∈ W)) =
     ∑ φ : V -> Finset C, if E (supp φ) then ∏ v : V, qc p (φ v) else 0 := by
   unfold qb
   symm
   refine Finset.sum_bij (fun φ _ => toSet φ) ?_ ?_ ?_ ?_
   · intro _ _; exact Finset.mem_univ _
   · intro φ1 _ φ2 _ h
     funext v; ext c
     simpa [toSet] using Finset.ext_iff.mp h (v, c)
   · intro W _
     refine ⟨fun v => Finset.univ.filter fun c => (v, c) ∈ W, Finset.mem_univ _, ?_⟩
     ext ⟨v, c⟩; simp [toSet]
   · intro φ _
     dsimp only
     simp only [hsupp_eq, hwt]
 have hfiber : ∀ D : Finset V,
     (∑ φ : V -> Finset C, if supp φ = D then ∏ v : V, qc p (φ v) else 0) =
       qc (1 - (1 - p) ^ Fintype.card C) D := by
   intro D
   have hterm : ∀ φ : V -> Finset C,
       (if supp φ = D then ∏ v : V, qc p (φ v) else 0) =
         ∏ v : V, if ((φ v).Nonempty ↔ v ∈ D) then qc p (φ v) else 0 := by
     intro φ
     by_cases h : supp φ = D
     · rw [qad h]
       apply Finset.prod_congr rfl; intro v _
       have hv : (φ v).Nonempty ↔ v ∈ D := by rw [<- h]; simp [supp]
       rw [qad hv]
     · rw [q8 h]
       have hex : ∃ v : V, ¬ ((φ v).Nonempty ↔ v ∈ D) := by
         by_contra hall; push Not at hall
         exact h (by ext v; simpa [supp] using hall v)
       obtain ⟨v0, hv0⟩ := hex
       symm
       exact Finset.prod_eq_zero (Finset.mem_univ v0) (q8 hv0)
   simp_rw [hterm]
   rw [<- Fintype.prod_sum (fun (v : V) (S : Finset C) =>
     if (S.Nonempty ↔ v ∈ D) then qc p S else 0)]
   show _ = ∏ v : V, if v ∈ D then (1 - (1 - p) ^ Fintype.card C) else 1 - (1 - (1 - p) ^ Fintype.card C)
   apply Finset.prod_congr rfl; intro v _
   have hempty : qc p (∅ : Finset C) = (1 - p) ^ Fintype.card C := by
     rw [qy]; simp
   have htot : ∑ S : Finset C, qc p S = 1 := qc5 hp0 hp1
   by_cases hv : v ∈ D
   · rw [qad hv]
     have h1 : ∀ S : Finset C,
         (if (S.Nonempty ↔ v ∈ D) then qc p S else 0) =
           qc p S - (if S = ∅ then qc p S else 0) := by
       intro S
       by_cases hS : S = ∅
       · simp [hS, hv]
       · simp [hS, hv, Finset.nonempty_iff_ne_empty.mpr hS]
     rw [Finset.sum_congr rfl fun S _ => h1 S, Finset.sum_sub_distrib, htot,
       Finset.sum_ite_eq', qad (Finset.mem_univ _), hempty]
   · rw [q8 hv]
     have h1 : ∀ S : Finset C,
         (if (S.Nonempty ↔ v ∈ D) then qc p S else 0) =
           if S = ∅ then qc p S else 0 := by
       intro S
       by_cases hS : S = ∅
       · simp [hS, hv]
       · simp [hS, hv, Finset.nonempty_iff_ne_empty.mpr hS]
     rw [Finset.sum_congr rfl fun S _ => h1 S, Finset.sum_ite_eq',
       qad (Finset.mem_univ _), hempty]
     ring
 rw [hlhs]
 have hgroup : ∀ φ : V -> Finset C,
     (if E (supp φ) then ∏ v : V, qc p (φ v) else 0) =
       ∑ D : Finset V, if E D then (if supp φ = D then ∏ v : V, qc p (φ v) else 0) else 0 := by
   intro φ
   rw [Finset.sum_eq_single (supp φ)]
   · simp
   · intro D _ hne; simp [Ne.symm hne]
   · intro h; exact absurd (Finset.mem_univ _) h
 simp_rw [hgroup]
 rw [Finset.sum_comm]
 unfold qb
 apply Finset.sum_congr rfl; intro D _
 by_cases hED : E D <;> simp [hED, hfiber D]

def qch (F : qf) (L : qn F) (u : qs F) : Finset (OldVert F L) :=
 if h0 : u.1.val = 0 then
   {Sum.inl ⟨u.2.val, by simpa [h0, qf.r_zero] using u.2.isLt⟩}
 else
   Finset.univ.filter fun v => ∃ g : Guard F L, v = Sum.inr g ∧ g.qbb = u

private lemma qhp (F : qf) (L : qn F)
   {u1 u2 : qs F} (hne : u1 ≠ u2) :
   Disjoint (qch F L u1) (qch F L u2) := by
 rw [Finset.disjoint_left]
 intro v h1 h2
 unfold qch at h1 h2
 by_cases z1 : u1.1.val = 0 <;> by_cases z2 : u2.1.val = 0
 · simp only [z1, z2, dite_true, Finset.mem_singleton] at h1 h2
   have hval := congrArg Fin.val (Sum.inl.inj (h1.symm.trans h2))
   dsimp at hval
   rcases u1 with ⟨⟨i1, hi1⟩, x1⟩; rcases u2 with ⟨⟨i2, hi2⟩, x2⟩
   dsimp at z1 z2 hval; subst z1; subst z2
   exact hne (Sigma.ext rfl (heq_of_eq (Fin.ext hval)))
 · simp only [z1, z2, dite_true, dite_false, Finset.mem_singleton, Finset.mem_filter] at h1 h2
   obtain ⟨_, g, hg, _⟩ := h2
   exact Sum.inl_ne_inr (h1.symm.trans hg)
 · simp only [z1, z2, dite_true, dite_false, Finset.mem_singleton, Finset.mem_filter] at h1 h2
   obtain ⟨_, g, hg, _⟩ := h1
   exact Sum.inl_ne_inr (h2.symm.trans hg)
 · simp only [z1, z2, dite_false, Finset.mem_filter] at h1 h2
   obtain ⟨_, g1, hg1, ht1⟩ := h1
   obtain ⟨_, g2, hg2, ht2⟩ := h2
   have : g1 = g2 := Sum.inr.inj (hg1.symm.trans hg2)
   exact hne (ht1.symm.trans (this ▸ ht2))

private lemma qis (F : qf) (L : qn F)
   (u : qs F) (D : Finset (OldVert F L)) :
   qv F L D u ↔ qv F L (D ∩ qch F L u) u := by
 rcases u with ⟨⟨k, hk⟩, x⟩
 cases k with
 | zero =>
   let ℓ : Fin F.m := ⟨x.val, x.isLt⟩
   have hueq : (⟨⟨0, hk⟩, x⟩ : qs F) = qaw F ℓ := rfl
   rw [hueq, qdi, qdi]
   simp [qch, qaw]
 | succ k' =>
   let j : Fin F.h := ⟨k', by omega⟩
   let x' : Fin (F.r (j.val + 1)) := ⟨x.val, x.isLt⟩
   have hueq : (⟨⟨k' + 1, hk⟩, x⟩ : qs F) = qao F j x' := rfl
   rw [hueq, qck, qck]
   have hsurv : qar F L (D ∩ qch F L (qao F j x')) j x' =
       qar F L D j x' := by
     ext s
     simp only [qar, Finset.mem_filter, Finset.mem_inter]
     apply and_congr_right; intro _
     apply exists_congr; intro hs'
     apply exists_congr; intro c
     have hmem : (Sum.inr ⟨j, x', s, hs', c⟩ : OldVert F L) ∈ qch F L (qao F j x') := by
       unfold qch
       rw [qjm (by dsimp [qao]; omega)]
       exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, rfl, rfl⟩
     simp [hmem]
   rw [hsurv]

private lemma qe6 (F : qf) (L : qn F)
   (hL : ∀ j x, (L j x).card = 16) (_hw0 : F.w 0 = 1)
   {q : ℝ} (hq0 : 0 <= q) (hq1 : q <= 1) (u : qs F) :
   qb (X := OldVert F L) q (fun D => ¬ qv F L D u) <=
     (if u.1.val = 0 then q else (2 : ℝ) ^ 16 * q ^ (8 * F.w u.1.val)) := by
 let μ := qx (X := OldVert F L) q hq0 hq1
 rcases u with ⟨⟨k, hk⟩, x⟩
 cases k with
 | zero =>
   dsimp only
   rw [qad rfl]
   let ℓ : Fin F.m := ⟨x.val, x.isLt⟩
   have hueq : (⟨⟨0, hk⟩, x⟩ : qs F) = qaw F ℓ := rfl
   rw [hueq]
   have hiff : ∀ D : Finset (OldVert F L),
       ¬ qv F L D (qaw F ℓ) ↔ ({Sum.inl ℓ} : Finset (OldVert F L)) ⊆ D := by
     intro D; simp [qdi]
   have heq : qb q (fun D => ¬ qv F L D (qaw F ℓ)) =
       qb q (fun D => ({Sum.inl ℓ} : Finset (OldVert F L)) ⊆ D) :=
     Finset.sum_congr rfl fun D _ => by simp [hiff D]
   rw [heq, qbc q {Sum.inl ℓ}]
   simp
 | succ k' =>
   dsimp only
   rw [q8 (by omega : ¬ k' + 1 = 0)]
   let j : Fin F.h := ⟨k', by omega⟩
   let x' : Fin (F.r (j.val + 1)) := ⟨x.val, x.isLt⟩
   have hueq : (⟨⟨k' + 1, hk⟩, x⟩ : qs F) = qao F j x' := rfl
   rw [hueq]
   let dead : Fin (F.K (j.val + 1)) -> Finset (OldVert F L) -> Prop := fun s D =>
     ∀ (hs : s ∈ L j x') (c : Fin (F.w (j.val + 1))), Sum.inr ⟨j, x', s, hs, c⟩ ∈ D
   have himp : ∀ D, ¬ qv F L D (qao F j x') ->
       8 <= ((L j x').filter fun s => dead s D).card := by
     intro D hna
     rw [qck] at hna
     have hpart : (qar F L D j x').card + ((L j x').filter fun s => dead s D).card = 16 := by
       rw [<- hL j x', <- Finset.card_union_of_disjoint]
       · congr 1; ext s
         simp only [Finset.mem_union, qar, Finset.mem_filter, dead]
         constructor
         · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
         · intro hs
           by_cases hc : ∃ c : Fin (F.w (j.val + 1)), Sum.inr ⟨j, x', s, hs, c⟩ ∉ D
           · exact Or.inl ⟨hs, hs, hc⟩
           · push Not at hc; exact Or.inr ⟨hs, fun _ c => hc c⟩
       · rw [Finset.disjoint_left]; intro s h1 h2
         obtain ⟨hs, c, hc⟩ := (Finset.mem_filter.mp h1).2
         exact hc ((Finset.mem_filter.mp h2).2 hs c)
     omega
   have hcorr : ∀ T ∈ (L j x').powersetCard 8,
       μ.prob (fun D => ∀ s ∈ T, dead s D) <= q ^ (8 * F.w (k' + 1)) := by
     intro T hT
     obtain ⟨hTsub, hTcard⟩ := Finset.mem_powersetCard.mp hT
     let mkG : {s : Fin (F.K (j.val + 1)) // s ∈ T} × Fin (F.w (j.val + 1)) -> OldVert F L :=
       fun p => Sum.inr ⟨j, x', p.1.1, hTsub p.1.2, p.2⟩
     have hmkG_inj : Function.Injective mkG := by
       rintro ⟨⟨s1, _⟩, c1⟩ ⟨⟨s2, _⟩, c2⟩ heq
       simp only [mkG, Sum.inr.injEq, Guard.mk.injEq] at heq
       obtain ⟨_, _, hs, hc⟩ := heq
       exact Prod.ext (Subtype.ext (eq_of_heq hs)) (eq_of_heq hc)
     let GT : Finset (OldVert F L) := (T.attach ×ˢ Finset.univ).image mkG
     have hGT_card : GT.card = 8 * F.w (k' + 1) := by
       rw [Finset.card_image_of_injective _ hmkG_inj, Finset.card_product,
         Finset.card_attach, hTcard, Finset.card_univ, Fintype.card_fin]
     have hsub : ∀ D, (∀ s ∈ T, dead s D) -> GT ⊆ D := by
       intro D hD v hv
       obtain ⟨⟨⟨s, hsT⟩, c⟩, _, rfl⟩ := Finset.mem_image.mp hv
       exact hD s hsT (hTsub hsT) c
     calc μ.prob (fun D => ∀ s ∈ T, dead s D)
         <= μ.prob (fun D => GT ⊆ D) := μ.q4 hsub
       _ = q ^ GT.card := qbc q GT
       _ = q ^ (8 * F.w (k' + 1)) := by rw [hGT_card]
   have hbound := qbd μ (L j x') dead 8 (q ^ (8 * F.w (k' + 1))) hcorr
   calc qb q (fun D => ¬ qv F L D (qao F j x'))
       <= (Nat.choose (L j x').card 8 : ℝ) * q ^ (8 * F.w (k' + 1)) :=
         (μ.q4 fun D hD => by convert himp D hD).trans hbound
     _ <= (2 : ℝ) ^ 16 * q ^ (8 * F.w (k' + 1)) := by
         rw [hL j x']
         exact mul_le_mul_of_nonneg_right (choose_le_two_pow 16 8) (pow_nonneg hq0 _)

private lemma qiw {b : ℕ} {z : ℝ} (P : q3 b z)
   (L : qn (qf.qal P))
   (hL : ∀ j x, (L j x).card = 16)
   {q : ℝ} (hq0 : 0 <= q) (hq : q <= 1 / (b : ℝ) ^ 39) (hq1 : q <= 1)
   (j : Fin (qf.qal P).h) :
   qb (X := OldVert (qf.qal P) L) q
       (fun D => ¬ (Finset.univ.filter fun x : Fin ((qf.qal P).r j.val) =>
         ¬ qv (qf.qal P) L D ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, x⟩).card <=
           P.cap (j.val + 1)) <=
     Real.exp (-(P.m : ℝ) / ((b : ℝ) ^ 15 * (((P.h + 2 : ℕ) : ℝ) ^ 7))) := by
 let F := qf.qal P
 have hb' := P.hb
 let μ := qx (X := OldVert F L) q hq0 hq1
 set t : ℕ := P.cap (j.val + 1) + 1
 have ht1 : 1 <= t := Nat.succ_pos _
 let E : Fin (F.r j.val) -> Finset (OldVert F L) -> Prop :=
   fun x D => ¬ qv F L D ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, x⟩
 have hnode1 : ∀ x : Fin (F.r j.val),
     qb q (E x) <= (1 / (b : ℝ) ^ 39) ^ (P.w j.val) := by
   intro x
   have h0 := qe6 F L hL rfl hq0 hq1 ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, x⟩
   by_cases hj0 : j.val = 0
   · dsimp only at h0; rw [qad hj0] at h0
     rw [hj0]; simpa [q3.w, forestW] using h0.trans hq
   · dsimp only at h0; rw [q8 hj0] at h0
     refine h0.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 hq _) (by positivity)).trans ?_)
     exact P.qe8
 have hcorr : ∀ T ∈ (Finset.univ : Finset (Fin (F.r j.val))).powersetCard t,
     μ.prob (fun D => ∀ x ∈ T, E x D) <= ((1 / (b : ℝ) ^ 39) ^ (P.w j.val)) ^ t := by
   intro T hT
   have hTcard : T.card = t := (Finset.mem_powersetCard.mp hT).2
   let B : Fin (F.r j.val) -> Finset (OldVert F L) :=
     fun x => qch F L ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, x⟩
   have hdisj : (T : Set (Fin (F.r j.val))).PairwiseDisjoint B := by
     intro x1 _ x2 _ hne
     exact qhp F L fun h => hne (eq_of_heq (Sigma.ext_iff.mp h).2)
   have hloc : ∀ x ∈ T, ∀ D, E x D ↔ E x (D ∩ B x) := fun x _ D =>
     not_congr (qis F L _ D)
   rw [show μ.prob (fun D => ∀ x ∈ T, E x D) = ∏ x ∈ T, qb q (E x) from
     qcw hq0 hq1 T B hdisj E hloc]
   rw [<- hTcard]
   exact qgq T _ _ (fun x _ => μ.qbf (E x)) (fun x _ => hnode1 x)
 have hcard_bd := qbd μ Finset.univ E t _ hcorr
 have hstep1 : μ.prob (fun D => ¬ (Finset.univ.filter fun x => E x D).card <= P.cap (j.val + 1)) <=
     (Nat.choose (P.r j.val) t : ℝ) * ((1 / (b : ℝ) ^ 39) ^ (P.w j.val)) ^ t := by
   have hcard_eq : (Finset.univ : Finset (Fin (F.r j.val))).card = P.r j.val := Fintype.card_fin _
   rw [hcard_eq] at hcard_bd
   refine (μ.q4 fun D hD => ?_).trans hcard_bd
   have hge : t <= (Finset.univ.filter fun x => E x D).card := by omega
   convert hge
 have ha_pos : 0 < P.aReal (j.val + 1) := by
   unfold q3.aReal
   have : (0 : ℝ) < (P.r (j.val + 1) : ℝ) := by exact_mod_cast P.r_pos _
   positivity
 have ha_lt_t : P.aReal (j.val + 1) < (t : ℝ) := P.qhy (j.val + 1)
 have hbase : Real.exp 1 * (P.r j.val : ℝ) / (t : ℝ) * (1 / (b : ℝ) ^ 39) ^ (P.w j.val) <=
     Real.exp (-(P.w j.val : ℝ)) := by
   have hdiv : Real.exp 1 * (P.r j.val : ℝ) / (t : ℝ) <=
       Real.exp 1 * (P.r j.val : ℝ) / P.aReal (j.val + 1) :=
     div_le_div_of_nonneg_left (by positivity) ha_pos ha_lt_t.le
   have hreq : Real.exp 1 * (P.r j.val : ℝ) / P.aReal (j.val + 1) =
       Real.exp 1 * (b : ℝ) ^ 9 * (((j.val + 2 : ℕ) : ℝ) ^ 5) := by
     rw [P.qg6 j.isLt]
     have hrpos : (P.r j.val : ℝ) ≠ 0 := (Nat.cast_pos.mpr (P.r_pos j.val)).ne'
     field_simp
   rw [hreq] at hdiv
   exact (mul_le_mul_of_nonneg_right hdiv (by positivity)).trans (P.qin j.val)
 calc μ.prob (fun D => ¬ (Finset.univ.filter fun x => E x D).card <= P.cap (j.val + 1))
     <= (Real.exp 1 * (P.r j.val : ℝ) / (t : ℝ)) ^ t * ((1 / (b : ℝ) ^ 39) ^ (P.w j.val)) ^ t :=
       hstep1.trans (mul_le_mul_of_nonneg_right (qcq (P.r j.val) t ht1) (by positivity))
   _ = (Real.exp 1 * (P.r j.val : ℝ) / (t : ℝ) * (1 / (b : ℝ) ^ 39) ^ (P.w j.val)) ^ t :=
       (mul_pow _ _ t).symm
   _ <= (Real.exp (-(P.w j.val : ℝ))) ^ t := pow_le_pow_left₀ (by positivity) hbase t
   _ = Real.exp (-((t : ℝ) * (P.w j.val : ℝ))) := by rw [<- Real.exp_nat_mul]; ring_nf
   _ <= Real.exp (-(P.aReal (j.val + 1) * (P.w j.val : ℝ))) := by
       apply Real.exp_le_exp.mpr
       have : 0 <= (P.w j.val : ℝ) := Nat.cast_nonneg _
       nlinarith
   _ <= Real.exp (-(P.m : ℝ) / ((b : ℝ) ^ 15 * (((P.h + 2 : ℕ) : ℝ) ^ 7))) := by
       apply Real.exp_le_exp.mpr; rw [neg_div]; linarith [P.qg8 j.isLt]

theorem qhi {b : ℕ} {z : ℝ} (P : q3 b z)
   (L : qn (qf.qal P))
   (hL : ∀ j x, (L j x).card = 16)
   {q : ℝ} (hq0 : 0 <= q) (hq : q <= 1 / (b : ℝ) ^ 39) :
   qb (X := OldVert (qf.qal P) L) q
       (fun D => ¬ qa1 (qf.qal P) L P.cap D) <=
     Real.exp (-(P.m : ℝ) / ((b : ℝ) ^ 30 * ((P.h : ℝ) + 2) ^ 12)) := by
 let F := qf.qal P
 have hb' := P.hb
 have hinv_le1 : 1 / (b : ℝ) ^ 39 <= 1 := by
   rw [div_le_one (by positivity)]
   exact one_le_pow₀ (by exact_mod_cast (show 1 <= b by omega))
 have hq1 : q <= 1 := hq.trans hinv_le1
 let μ := qx (X := OldVert F L) q hq0 hq1
 have hroot : μ.prob (fun D => ¬ ∀ u : qs F, u.1.val = F.h -> qv F L D u) <=
     (P.R : ℝ) * Real.exp (-(P.m : ℝ) / ((b : ℝ) ^ 22 * (((P.h + 2 : ℕ) : ℝ) ^ 8))) := by
   have himp : ∀ D, (¬ ∀ u : qs F, u.1.val = F.h -> qv F L D u) ->
       ∃ x : Fin (F.r F.h), ¬ qv F L D ⟨⟨F.h, Nat.lt_succ_self _⟩, x⟩ := by
     intro D hD; push Not at hD
     obtain ⟨⟨⟨k, hk⟩, x⟩, hkh, hna⟩ := hD
     dsimp at hkh; subst hkh; exact ⟨x, hna⟩
   have h1 := P.qef
   calc μ.prob (fun D => ¬ ∀ u : qs F, u.1.val = F.h -> qv F L D u)
       <= μ.prob (fun D => ∃ x : Fin (F.r F.h), ¬ qv F L D ⟨⟨F.h, Nat.lt_succ_self _⟩, x⟩) :=
         μ.q4 himp
     _ <= ∑ x : Fin (F.r F.h), μ.prob (fun D => ¬ qv F L D ⟨⟨F.h, Nat.lt_succ_self _⟩, x⟩) :=
         qaf μ _
     _ <= ∑ _x : Fin (F.r F.h),
           Real.exp (-(P.m : ℝ) / ((b : ℝ) ^ 22 * (((P.h + 2 : ℕ) : ℝ) ^ 8))) := by
         apply Finset.sum_le_sum; intro x _
         have hn := qe6 F L hL rfl hq0 hq1 ⟨⟨F.h, Nat.lt_succ_self _⟩, x⟩
         dsimp only at hn; rw [q8 (show F.h ≠ 0 by dsimp [F]; omega)] at hn
         calc qb q (fun D => ¬ qv F L D ⟨⟨F.h, Nat.lt_succ_self _⟩, x⟩)
             <= (2 : ℝ) ^ 16 * (1 / (b : ℝ) ^ 39) ^ (8 * P.w P.h) :=
               hn.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 hq _) (by positivity))
           _ <= (1 / (b : ℝ) ^ 39) ^ (P.w P.h) := P.qe8
           _ <= Real.exp (-(P.w P.h : ℝ)) := P.qf6 (P.w P.h)
           _ <= Real.exp (-(P.m : ℝ) / ((b : ℝ) ^ 22 * (((P.h + 2 : ℕ) : ℝ) ^ 8))) := by
               apply Real.exp_le_exp.mpr; rw [neg_div]; linarith [P.qka]
     _ = (P.R : ℝ) * Real.exp (-(P.m : ℝ) / ((b : ℝ) ^ 22 * (((P.h + 2 : ℕ) : ℝ) ^ 8))) := by
         rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, qf.r_top]; rfl
 let lvlBad : Fin F.h -> Finset (OldVert F L) -> Prop := fun j D =>
   ¬ (Finset.univ.filter fun x : Fin (F.r j.val) =>
     ¬ qv F L D ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, x⟩).card <= P.cap (j.val + 1)
 have hlevels_all : μ.prob (fun D => ∃ j : Fin F.h, lvlBad j D) <=
     (P.h : ℝ) * Real.exp (-(P.m : ℝ) / ((b : ℝ) ^ 15 * (((P.h + 2 : ℕ) : ℝ) ^ 7))) := by
   calc μ.prob (fun D => ∃ j : Fin F.h, lvlBad j D)
       <= ∑ j : Fin F.h, μ.prob (lvlBad j) := qaf μ lvlBad
     _ <= ∑ _j : Fin F.h, Real.exp (-(P.m : ℝ) / ((b : ℝ) ^ 15 * (((P.h + 2 : ℕ) : ℝ) ^ 7))) :=
         Finset.sum_le_sum fun j _ => qiw P L hL hq0 hq hq1 j
     _ = (P.h : ℝ) * Real.exp (-(P.m : ℝ) / ((b : ℝ) ^ 15 * (((P.h + 2 : ℕ) : ℝ) ^ 7))) := by
         rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl
 have hnot_rep : ∀ D, ¬ qa1 F L P.cap D ->
     (∃ j : Fin F.h, lvlBad j D) ∨ (¬ ∀ u : qs F, u.1.val = F.h -> qv F L D u) := by
   intro D hD; unfold qa1 at hD
   by_cases hr : ∀ u : qs F, u.1.val = F.h -> qv F L D u
   · left; push Not at hD; obtain ⟨j, hj⟩ := hD hr; exact ⟨j, by dsimp [lvlBad]; omega⟩
   · exact Or.inr hr
 calc qb q (fun D => ¬ qa1 F L P.cap D)
     <= μ.prob (fun D => (∃ j : Fin F.h, lvlBad j D) ∨
         (¬ ∀ u : qs F, u.1.val = F.h -> qv F L D u)) := μ.q4 hnot_rep
   _ <= μ.prob (fun D => ∃ j : Fin F.h, lvlBad j D) +
         μ.prob (fun D => ¬ ∀ u : qs F, u.1.val = F.h -> qv F L D u) :=
       μ.qg3 _ _
   _ <= (P.h : ℝ) * Real.exp (-(P.m : ℝ) / ((b : ℝ) ^ 15 * (((P.h + 2 : ℕ) : ℝ) ^ 7))) +
         (P.R : ℝ) * Real.exp (-(P.m : ℝ) / ((b : ℝ) ^ 22 * (((P.h + 2 : ℕ) : ℝ) ^ 8))) :=
       add_le_add hlevels_all hroot
   _ <= Real.exp (-(P.m : ℝ) / ((b : ℝ) ^ 30 * (((P.h + 2 : ℕ) : ℝ) ^ 12))) := P.qjx
   _ = Real.exp (-(P.m : ℝ) / ((b : ℝ) ^ 30 * ((P.h : ℝ) + 2) ^ 12)) := by push_cast; rfl

theorem qd4 {b : ℕ} {z : ℝ} (P : q3 b z) :
   ∃ L : qn (qf.qal P),
     ∀ j : Fin P.h, qdj (P.r (j.val + 1)) (P.K (j.val + 1)) (P.cap (j.val + 1)) (L j) := by
 have hex : ∀ j : Fin P.h, ∃ Lj,
     qdj (P.r (j.val + 1)) (P.K (j.val + 1)) (P.cap (j.val + 1)) Lj := fun j =>
   qio (P.r (j.val + 1)) (P.K (j.val + 1)) (P.cap (j.val + 1))
     (P.K_ge_16 j.isLt) (P.qj8 j.isLt) (P.qjz j.isLt)
 exact ⟨fun j => (hex j).choose, fun j => (hex j).choose_spec⟩

theorem qi4 :
   ∀ᶠ b : ℕ in atTop, ∀ z : ℝ, (b : ℝ)^100 <= z ->
     ∃ (m h g n : ℕ) (F : q9 b n),
       (1 - 1/(b : ℝ)^10)*z <= (m : ℝ) ∧ (m : ℝ) <= z ∧
       10 <= h ∧ (h : ℝ) <= Real.log m ∧
       16*(m : ℝ)/(b : ℝ)^6 <= (g : ℝ) ∧
       (g : ℝ) <= 64*(m : ℝ)/(b : ℝ)^6 ∧
       F.leaves.card = b*m ∧
       (∀ j, (F.qae j).card = m ∧ (F.qac j).card = g) ∧
       F.Valid ∧ F.qbx (2*(m : ℝ)) ∧
       qbr F.graph (1/(b : ℝ)^40) <=
         Real.exp (-(m : ℝ)/((b : ℝ)^30 * ((h : ℝ)+2)^12)) := by
 rw [Filter.eventually_atTop]
 refine ⟨1000, fun b hb z hz => ?_⟩
 let P := qe0 b z hb hz
 let FS := qf.qal P
 obtain ⟨L, hhall⟩ := qd4 P
 have hL16 : ∀ j x, (L j x).card = 16 := fun j => (hhall j).1
 refine ⟨P.m, P.h, P.g, qgy FS L b, qt FS L b,
   P.m_ge, P.m_le_z, P.qef, P.qiy, P.g_ge, P.g_le,
   qfg FS L b,
   fun j => ⟨qeg FS L b j, qea FS L b hL16 j⟩,
   qha FS L b,
   qfk FS L b P.qgd, ?_⟩
 set p : ℝ := 1 / (b : ℝ) ^ 40
 have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
 have hp0 : 0 <= p := by positivity
 have hp1 : p <= 1 := by
   simp only [p]; rw [div_le_one (by positivity)]
   exact one_le_pow₀ (by exact_mod_cast (show 1 <= b by omega))
 set q : ℝ := 1 - (1 - p) ^ b
 have hq0 : 0 <= q := by
   simp only [q]
   linarith [pow_le_one₀ (by linarith : 0 <= 1 - p) (by linarith : 1 - p <= 1) (n := b)]
 have hq_le : q <= 1 / (b : ℝ) ^ 39 := by
   have hbern : 1 - (b : ℝ) * p <= (1 - p) ^ b := by
     have h := one_add_mul_le_pow (by linarith : (-2 : ℝ) <= -p) b
     rwa [show (1 : ℝ) + -p = 1 - p by ring, show (1 : ℝ) + (b : ℝ) * -p = 1 - (b : ℝ) * p by ring] at h
   have hbp : (b : ℝ) * p = 1 / (b : ℝ) ^ 39 := by simp only [p]; field_simp
   simp only [q]; linarith
 rw [qbh, qey (liftEquiv FS L b)]
 have himp1 : ∀ W : Finset (qco FS L b),
     Hits (qt FS L b).graph (W.map (liftEquiv FS L b).toEmbedding) ->
       ¬ qa1 FS L P.cap (qb4 W) := by
   intro W hW
   have hW' : Hits (qau FS L b) W := by
     have h := (qgb FS L b (W.map (liftEquiv FS L b).toEmbedding)).mp hW
     have heq : (W.map (liftEquiv FS L b).toEmbedding).map (liftEquiv FS L b).symm.toEmbedding = W := by
       ext x; simp
     rwa [heq] at h
   exact fun hrep => qc2 FS L P.cap (qb4 W) hhall hrep
     (qff FS L b (by omega) W hW')
 have hpush : qb (X := qco FS L b) p
       (fun W => ¬ qa1 FS L P.cap (qb4 W)) =
     qb (X := OldVert FS L) q (fun D => ¬ qa1 FS L P.cap D) := by
   have h := qc9 (V := OldVert FS L) (C := Fin b) hp0 hp1
     (fun D => ¬ qa1 FS L P.cap D)
   rw [Fintype.card_fin] at h
   refine (Finset.sum_congr rfl fun W _ => ?_).trans (h.trans (Finset.sum_congr rfl fun D _ => ?_))
   · have hdeq : qb4 W = Finset.univ.filter fun v => ∃ c : Fin b, (v, c) ∈ W := by
       ext v; simp [qb4]
     dsimp only
     simp only [hdeq]
     convert rfl
   · convert rfl
 calc qb p
       (fun W => Hits (qt FS L b).graph (W.map (liftEquiv FS L b).toEmbedding))
     <= qb p (fun W => ¬ qa1 FS L P.cap (qb4 W)) :=
       (qx p hp0 hp1).q4 himp1
   _ = qb (X := OldVert FS L) q (fun D => ¬ qa1 FS L P.cap D) := hpush
   _ <= Real.exp (-(P.m : ℝ) / ((b : ℝ) ^ 30 * ((P.h : ℝ) + 2) ^ 12)) :=
       qhi P L hL16 hq0 hq_le

end

end JSP496

end

section

namespace JSP496

variable {n N : ℕ} (G : SimpleGraph (Fin n)) (G' : SimpleGraph (Fin N))
variable (φ : Fin N -> Fin n)

def qgs (S : Finset (Fin n)) : Finset (Fin N) :=
 Finset.univ.filter fun v => φ v ∈ S

theorem qdg (S : Finset (Fin n)) (v : Fin N) :
   v ∈ qgs φ S ↔ φ v ∈ S := by
 simp [qgs]

theorem qje (hs : Function.Surjective φ)
   (ha : ∀ u v, G'.Adj u v ↔ G.Adj (φ u) (φ v))
   (I : Finset (Fin N)) (hI : MIS G' I) :
   MIS G (I.image φ) := by
 classical
 refine ⟨?_, ?_⟩
 · intro a ha' b hb' hab
   obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha'
   obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb'
   exact hI.1 u hu v hv ((ha u v).mpr hab)
 · intro a hnot
   obtain ⟨v, hv⟩ := hs a
   have hvI : v ∉ I := fun h => hnot (Finset.mem_image.mpr ⟨v, h, hv⟩)
   obtain ⟨u, hu, huv⟩ := hI.2 v hvI
   refine ⟨φ u, Finset.mem_image_of_mem φ hu, ?_⟩
   simpa [hv] using (ha u v).mp huv

theorem qj6 (hs : Function.Surjective φ)
   (ha : ∀ u v, G'.Adj u v ↔ G.Adj (φ u) (φ v))
   (S : Finset (Fin n)) (hS : MIS G S) :
   MIS G' (qgs φ S) := by
 refine ⟨?_, ?_⟩
 · intro u hu v hv huv
   exact hS.1 (φ u) ((qdg φ S u).mp hu)
     (φ v) ((qdg φ S v).mp hv) ((ha u v).mp huv)
 · intro v hv
   have hvS : φ v ∉ S := fun h => hv ((qdg φ S v).mpr h)
   obtain ⟨a, haS, hadj⟩ := hS.2 (φ v) hvS
   obtain ⟨u, hu⟩ := hs a
   refine ⟨u, (qdg φ S u).mpr (hu.symm ▸ haS), (ha u v).mpr ?_⟩
   simpa [hu] using hadj

theorem qig (ha : ∀ u v, G'.Adj u v ↔ G.Adj (φ u) (φ v))
   (I : Finset (Fin N)) (hI : MIS G' I)
   (v : Fin N) (hv : φ v ∈ I.image φ) : v ∈ I := by
 classical
 by_contra hn
 obtain ⟨w, hw, hwv⟩ := Finset.mem_image.mp hv
 obtain ⟨u, hu, huv⟩ := hI.2 v hn
 have h' : G.Adj (φ u) (φ w) := by
   rw [hwv]
   exact (ha u v).mp huv
 exact hI.1 u hu w hw ((ha u w).mpr h')

theorem qik (hs : Function.Surjective φ)
   (ha : ∀ u v, G'.Adj u v ↔ G.Adj (φ u) (φ v))
   (T : Finset (Fin N)) (hT : Hits G' T) :
   Hits G (T.image φ) := by
 intro S hS
 obtain ⟨v, hv, hvT⟩ := hT (qgs φ S) (qj6 G G' φ hs ha S hS)
 exact ⟨φ v, (qdg φ S v).mp hv, Finset.mem_image_of_mem φ hvT⟩

theorem qhq (hs : Function.Surjective φ)
   (ha : ∀ u v, G'.Adj u v ↔ G.Adj (φ u) (φ v))
   (T : Finset (Fin n)) (hT : Hits G T)
   (ψ : Fin n -> Fin N) (hψ : ∀ x, φ (ψ x) = x) :
   Hits G' (T.image ψ) := by
 intro I hI
 obtain ⟨x, hxI, hxT⟩ := hT (I.image φ) (qje G G' φ hs ha I hI)
 refine ⟨ψ x, qig G G' φ ha I hI (ψ x) ?_,
   Finset.mem_image_of_mem ψ hxT⟩
 simpa [hψ x] using hxI

theorem qf2 (hs : Function.Surjective φ)
   (ha : ∀ u v, G'.Adj u v ↔ G.Adj (φ u) (φ v)) :
   (∀ r, qbk G r -> qbk G' r) ∧
   (∀ r, qcn G r ↔ qcn G' r) ∧
   (∀ r, qcl G r ↔ qcl G' r) ∧
   (∀ s, qbe G s -> qbe G' s) := by
 classical
 have ⟨ψ, hψ⟩ : ∃ ψ : Fin n -> Fin N, ∀ x, φ (ψ x) = x := by
   choose ψ hψ using hs; exact ⟨ψ, hψ⟩
 refine ⟨?_, ?_, ?_, ?_⟩
 · intro r h I hI
   have hc : ((I.image φ).card : ℝ) <= (I.card : ℝ) := by
     exact_mod_cast Finset.card_image_le
   exact (h _ (qje G G' φ hs ha I hI)).trans hc
 · intro r
   constructor
   · intro h T hT
     have hc : ((T.image φ).card : ℝ) <= (T.card : ℝ) := by
       exact_mod_cast Finset.card_image_le
     exact (h _ (qik G G' φ hs ha T hT)).trans hc
   · intro h T hT
     have hc : ((T.image ψ).card : ℝ) <= (T.card : ℝ) := by
       exact_mod_cast Finset.card_image_le
     exact (h _ (qhq G G' φ hs ha T hT ψ hψ)).trans hc
 · intro r
   constructor
   · intro h T hT
     have hc : ((T.image φ).card : ℝ) <= (T.card : ℝ) := by
       exact_mod_cast Finset.card_image_le
     exact (h _ (qik G G' φ hs ha T hT)).trans_le hc
   · intro h T hT
     have hc : ((T.image ψ).card : ℝ) <= (T.card : ℝ) := by
       exact_mod_cast Finset.card_image_le
     exact (h _ (qhq G G' φ hs ha T hT ψ hψ)).trans_le hc
 · intro s h
   obtain ⟨col, hcol⟩ := h
   exact ⟨col ∘ φ, fun u v huv => hcol _ _ ((ha u v).mp huv)⟩

def qdb : SimpleGraph (Fin N) where
 Adj u v := G.Adj (φ u) (φ v)
 symm := ⟨fun _ _ h => h.symm⟩
 loopless := ⟨fun u h => G.loopless.irrefl (φ u) h⟩

theorem qh3 (hn : 0 < n) (hle : n <= N) :
   ∃ G' : SimpleGraph (Fin N),
     (∀ r, qbk G r -> qbk G' r) ∧
     (∀ r, qcn G r ↔ qcn G' r) ∧
     (∀ r, qcl G r ↔ qcl G' r) ∧
     (∀ s, qbe G s -> qbe G' s) := by
 let φ : Fin N -> Fin n := fun i => if h : i.val < n then ⟨i.val, h⟩ else ⟨0, hn⟩
 have hs : Function.Surjective φ := by
   intro x
   refine ⟨⟨x.val, lt_of_lt_of_le x.isLt hle⟩, ?_⟩
   simp [φ, x.isLt]
 exact ⟨qdb G φ, qf2 G (qdb G φ) φ hs (fun _ _ => Iff.rfl)⟩

end JSP496

end

section

namespace JSP496

open Filter OAI.LeanBlast.SecondKahnKalai
open scoped BigOperators Classical

noncomputable section

private lemma qg9 {b a m h t : ℕ}
   (hb : 1000 <= b) (ha : 10 <= a)
   (hm_pos : 0 < m) (hm_le_a : (m : ℝ) <= (a : ℝ)) (hm_half : (a : ℝ) / 2 <= (m : ℝ))
   (hh10 : 10 <= h) (hh_log : (h : ℝ) <= Real.log (m : ℝ))
   (hpow : (1 / (b : ℝ) ^ 39) ^ t <= Real.exp (-(m : ℝ) / ((b : ℝ) ^ 30 * ((h : ℝ) + 2) ^ 12))) :
   (1 / (8 * (39 * Real.log (b : ℝ)) * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12)) *
       (a : ℝ) / (Real.log (a : ℝ)) ^ 12 < (t : ℝ) := by
 have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
 have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
 have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
 have ha_gt1 : (1 : ℝ) < (a : ℝ) := by exact_mod_cast (show 1 < a by omega)
 have hm_pos' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
 have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos hb_gt1
 have hloga : 0 < Real.log (a : ℝ) := Real.log_pos ha_gt1
 set q : ℝ := 1 / (b : ℝ) ^ 39
 have hq_pos : 0 < q := by positivity
 have hlog_ineq : Real.log (q ^ t) <= -(m : ℝ) / ((b : ℝ) ^ 30 * ((h : ℝ) + 2) ^ 12) := by
   have h1 := Real.log_le_log (pow_pos hq_pos t) hpow
   rwa [Real.log_exp] at h1
 have hlogq : Real.log q = -(39 * Real.log (b : ℝ)) := by
   simp only [q, one_div, Real.log_inv, Real.log_pow]
   push_cast; ring
 rw [Real.log_pow, hlogq] at hlog_ineq
 have hlin : (m : ℝ) / ((b : ℝ) ^ 30 * ((h : ℝ) + 2) ^ 12) <=
     (t : ℝ) * (39 * Real.log (b : ℝ)) := by
   rw [neg_div] at hlog_ineq
   linarith
 have hh_log_a : (h : ℝ) <= Real.log (a : ℝ) := hh_log.trans (Real.log_le_log hm_pos' hm_le_a)
 have hh2_le : (h : ℝ) + 2 <= 2 * Real.log (a : ℝ) := by
   have : (10 : ℝ) <= (h : ℝ) := by exact_mod_cast hh10
   linarith
 have hpow12 : ((h : ℝ) + 2) ^ 12 <= (2 : ℝ) ^ 12 * (Real.log (a : ℝ)) ^ 12 := by
   calc ((h : ℝ) + 2) ^ 12 <= (2 * Real.log (a : ℝ)) ^ 12 :=
         pow_le_pow_left₀ (by positivity) hh2_le 12
     _ = (2 : ℝ) ^ 12 * (Real.log (a : ℝ)) ^ 12 := mul_pow _ _ _
 have hden_pos1 : 0 < (b : ℝ) ^ 30 * ((h : ℝ) + 2) ^ 12 := by positivity
 have hden_pos2 : 0 < (b : ℝ) ^ 30 * ((2 : ℝ) ^ 12 * (Real.log (a : ℝ)) ^ 12) := by positivity
 have hden_le : (b : ℝ) ^ 30 * ((h : ℝ) + 2) ^ 12 <=
     (b : ℝ) ^ 30 * ((2 : ℝ) ^ 12 * (Real.log (a : ℝ)) ^ 12) :=
   mul_le_mul_of_nonneg_left hpow12 (by positivity)
 have hmid : (a : ℝ) / 2 / ((b : ℝ) ^ 30 * ((2 : ℝ) ^ 12 * (Real.log (a : ℝ)) ^ 12)) <=
     (t : ℝ) * (39 * Real.log (b : ℝ)) := by
   calc (a : ℝ) / 2 / ((b : ℝ) ^ 30 * ((2 : ℝ) ^ 12 * (Real.log (a : ℝ)) ^ 12))
       <= (m : ℝ) / ((b : ℝ) ^ 30 * ((2 : ℝ) ^ 12 * (Real.log (a : ℝ)) ^ 12)) :=
         div_le_div_of_nonneg_right hm_half hden_pos2.le
     _ <= (m : ℝ) / ((b : ℝ) ^ 30 * ((h : ℝ) + 2) ^ 12) :=
         div_le_div_of_nonneg_left hm_pos'.le hden_pos1 hden_le
     _ <= (t : ℝ) * (39 * Real.log (b : ℝ)) := hlin
 have h39 : 0 < 39 * Real.log (b : ℝ) := by positivity
 have hstrict :
     (1 / (8 * (39 * Real.log (b : ℝ)) * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12)) *
         (a : ℝ) / (Real.log (a : ℝ)) ^ 12 * (39 * Real.log (b : ℝ)) <
     (a : ℝ) / 2 / ((b : ℝ) ^ 30 * ((2 : ℝ) ^ 12 * (Real.log (a : ℝ)) ^ 12)) := by
   have hdiff :
       (a : ℝ) / 2 / ((b : ℝ) ^ 30 * ((2 : ℝ) ^ 12 * (Real.log (a : ℝ)) ^ 12)) -
       (1 / (8 * (39 * Real.log (b : ℝ)) * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12)) *
         (a : ℝ) / (Real.log (a : ℝ)) ^ 12 * (39 * Real.log (b : ℝ)) =
       3 * (a : ℝ) / (8 * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12 * (Real.log (a : ℝ)) ^ 12) := by
     field_simp
     ring
   have hpos_diff : 0 < 3 * (a : ℝ) / (8 * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12 * (Real.log (a : ℝ)) ^ 12) := by
     positivity
   linarith
 nlinarith

private lemma qgw {b : ℕ} {z : ℝ} (P : q3 b z)
   (L : qn (qf.qal P))
   (hhall : ∀ j : Fin P.h, qdj (P.r (j.val + 1)) (P.K (j.val + 1)) (P.cap (j.val + 1)) (L j))
   (T : Finset (OldVert (qf.qal P) L))
   (hT : Hits (q0 (qf.qal P) L) T) :
   (1 / (b : ℝ) ^ 39) ^ T.card <=
     Real.exp (-(P.m : ℝ) / ((b : ℝ) ^ 30 * ((P.h : ℝ) + 2) ^ 12)) := by
 let FS := qf.qal P
 have hb' := P.hb
 have hL16 : ∀ j x, (L j x).card = 16 := fun j => (hhall j).1
 set q : ℝ := 1 / (b : ℝ) ^ 39
 have hq0 : 0 <= q := by positivity
 have hq1 : q <= 1 := by
   simp only [q]
   rw [div_le_one (by positivity)]
   exact one_le_pow₀ (by exact_mod_cast (show 1 <= b by omega))
 let μ := qx (X := OldVert FS L) q hq0 hq1
 have hsub_eq : q ^ T.card = qb (X := OldVert FS L) q (fun D => T ⊆ D) :=
   (qbc (X := OldVert FS L) q T).symm
 have himp : ∀ D : Finset (OldVert FS L), T ⊆ D -> ¬ qa1 FS L P.cap D := fun D hTD hrep =>
   qc2 FS L P.cap D hhall hrep (qjh hT hTD)
 calc q ^ T.card
     = μ.prob (fun D => T ⊆ D) := hsub_eq
   _ <= μ.prob (fun D => ¬ qa1 FS L P.cap D) := μ.q4 himp
   _ <= Real.exp (-(P.m : ℝ) / ((b : ℝ) ^ 30 * ((P.h : ℝ) + 2) ^ 12)) :=
       qhi P L hL16 hq0 le_rfl

private lemma qip {V W : Type*} (G : SimpleGraph V) (e : V ≃ W)
   (G' : SimpleGraph W) (he : ∀ u v, G'.Adj (e u) (e v) ↔ G.Adj u v)
   (T : Finset W) (hT : Hits G' T) :
   Hits G (T.map e.symm.toEmbedding) := by
 intro S hS
 have hS' : MIS G' (S.map e.toEmbedding) := (qb3 G e G' he S).mp hS
 obtain ⟨w, hwS, hwT⟩ := hT (S.map e.toEmbedding) hS'
 obtain ⟨v, hvS, rfl⟩ := Finset.mem_map.mp hwS
 exact ⟨v, hvS, Finset.mem_map.mpr ⟨e v, hwT, by simp⟩⟩

theorem qiq :
   ∀ᶠ b : ℕ in atTop, ∃ κ : ℝ, 0 < κ ∧
     ∀ᶠ a : ℕ in atTop, ∃ (H : SimpleGraph (Fin a)) (P : Finset (Fin a)),
       Indep H P ∧ (1-2/(b : ℝ))*(a : ℝ) <= (P.card : ℝ) ∧
       (∀ v ∈ P, ∀ x y, x ≠ y -> H.Adj v x -> H.Adj v y -> H.Adj x y) ∧
       (∀ I : Finset (Fin a), Indep H I ->
         ((P.filter fun v => ∃ u ∈ I, H.Adj u v).card : ℝ) <=
           2*(a : ℝ)/(b : ℝ)) ∧
       qcl H (κ*(a : ℝ)/(Real.log a)^12) := by
 rw [Filter.eventually_atTop]
 refine ⟨1000, fun b hb => ?_⟩
 have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
 have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
 have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos hb_gt1
 let κ : ℝ := 1 / (8 * (39 * Real.log (b : ℝ)) * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12)
 refine ⟨κ, by positivity, ?_⟩
 rw [Filter.eventually_atTop]
 refine ⟨Nat.ceil (2 * (b : ℝ) ^ 100) + 10, fun a ha => ?_⟩
 have ha10 : 10 <= a := by omega
 have ha_ge : 2 * (b : ℝ) ^ 100 <= (a : ℝ) := by
   have h1 : (Nat.ceil (2 * (b : ℝ) ^ 100) : ℝ) <= (a : ℝ) := by exact_mod_cast (show Nat.ceil (2 * (b : ℝ) ^ 100) <= a by omega)
   exact (Nat.le_ceil _).trans h1
 have hb_inv_le_half : 1 / (b : ℝ) <= 1 / 2 := by
   rw [one_div_le_one_div hb_pos (by norm_num)]
   exact_mod_cast (show 2 <= b by omega)
 set z : ℝ := (1 - 1 / (b : ℝ)) * (a : ℝ)
 have hz_ge_half : (a : ℝ) / 2 <= z := by
   simp only [z]; nlinarith
 have hz_le_a : z <= (a : ℝ) := by
   simp only [z]
   have : 0 <= 1 / (b : ℝ) := by positivity
   nlinarith
 have hz : (b : ℝ) ^ 100 <= z := by linarith
 let P := qe0 b z hb hz
 let FS := qf.qal P
 obtain ⟨L, hhall⟩ := qd4 P
 have hL16 : ∀ j x, (L j x).card = 16 := fun j => (hhall j).1
 have hm_le_a : (P.m : ℝ) <= (a : ℝ) := P.m_le_z.trans hz_le_a
 have h1m2 : (1 - 2 / (b : ℝ)) * (a : ℝ) <= (P.m : ℝ) := by
   have hpow10 : 1 / (b : ℝ) ^ 10 <= 1 / (b : ℝ) := by
     rw [one_div_le_one_div (by positivity) hb_pos]
     exact le_self_pow₀ hb_gt1.le (by norm_num)
   have hfac : 1 - 2 / (b : ℝ) <= (1 - 1 / (b : ℝ) ^ 10) * (1 - 1 / (b : ℝ)) := by
     have hprod : 0 <= (1 / (b : ℝ) ^ 10) * (1 / (b : ℝ)) := by positivity
     have hexp : (1 - 1 / (b : ℝ) ^ 10) * (1 - 1 / (b : ℝ)) =
         1 - 1 / (b : ℝ) - 1 / (b : ℝ) ^ 10 + (1 / (b : ℝ) ^ 10) * (1 / (b : ℝ)) := by ring
     have h2b : 2 / (b : ℝ) = 2 * (1 / (b : ℝ)) := by ring
     linarith
   calc (1 - 2 / (b : ℝ)) * (a : ℝ)
       <= (1 - 1 / (b : ℝ) ^ 10) * (1 - 1 / (b : ℝ)) * (a : ℝ) :=
         mul_le_mul_of_nonneg_right hfac (Nat.cast_nonneg a)
     _ = (1 - 1 / (b : ℝ) ^ 10) * z := by simp only [z]; ring
     _ <= (P.m : ℝ) := P.m_ge
 have hm_half : (a : ℝ) / 2 <= (P.m : ℝ) := by
   have h2 : 2 / (b : ℝ) <= 1 / 2 := by
     rw [div_le_div_iff₀ hb_pos (by norm_num)]
     have : (4 : ℝ) <= (b : ℝ) := by exact_mod_cast (show 4 <= b by omega)
     linarith
   nlinarith [Nat.cast_nonneg (α := ℝ) a]
 let n0 : ℕ := Fintype.card (OldVert FS L)
 have hn0_eq : n0 = P.m + P.g := by
   simp only [n0, Fintype.card_sum, Fintype.card_fin, qij FS L hL16]
   rfl
 have hn0_le : n0 <= a := by
   have h64 : (64 : ℝ) <= (b : ℝ) ^ 5 := by
     have : (64 : ℕ) <= 1000 ^ 5 := by norm_num
     exact_mod_cast this.trans (Nat.pow_le_pow_left hb 5)
   have hg_le : (P.g : ℝ) <= (P.m : ℝ) / (b : ℝ) := by
     calc (P.g : ℝ) <= 64 * (P.m : ℝ) / (b : ℝ) ^ 6 := P.g_le
       _ <= (b : ℝ) ^ 5 * (P.m : ℝ) / (b : ℝ) ^ 6 := by
           gcongr
       _ = (P.m : ℝ) / (b : ℝ) := by field_simp
   have hsum : (P.m : ℝ) + (P.g : ℝ) <= (a : ℝ) := by
     have h1 : (P.m : ℝ) + (P.g : ℝ) <= (P.m : ℝ) * (1 + 1 / (b : ℝ)) := by
       rw [mul_add, mul_one, mul_one_div]; linarith
     have h2 : (P.m : ℝ) * (1 + 1 / (b : ℝ)) <= z * (1 + 1 / (b : ℝ)) :=
       mul_le_mul_of_nonneg_right P.m_le_z (by positivity)
     have h3 : z * (1 + 1 / (b : ℝ)) <= (a : ℝ) := by
       simp only [z]
       have hsq : 0 <= (1 / (b : ℝ)) ^ 2 := by positivity
       nlinarith [Nat.cast_nonneg (α := ℝ) a]
     linarith
   have : (n0 : ℝ) <= (a : ℝ) := by rw [hn0_eq, Nat.cast_add]; exact hsum
   exact_mod_cast this
 let e : OldVert FS L ≃ Fin n0 := Fintype.equivFin (OldVert FS L)
 let G0 : SimpleGraph (Fin n0) :=
   { Adj := fun x y => (q0 FS L).Adj (e.symm x) (e.symm y)
     symm := ⟨fun _ _ h => (q0 FS L).adj_comm _ _ |>.mp h⟩
     loopless := ⟨fun x h => (q0 FS L).loopless.irrefl _ h⟩ }
 let leaf0 : OldVert FS L := Sum.inl ⟨0, P.m_pos⟩
 let v0 : Fin n0 := e leaf0
 let φ : Fin a -> Fin n0 := fun i => if h : i.val < n0 then ⟨i.val, h⟩ else v0
 let emb : Fin n0 -> Fin a := fun x => ⟨x.val, lt_of_lt_of_le x.isLt hn0_le⟩
 have hφ_emb : ∀ x : Fin n0, φ (emb x) = x := fun x => by
   simp [φ, emb, x.isLt]
 have hφ_surj : Function.Surjective φ := fun x => ⟨emb x, hφ_emb x⟩
 have hemb_inj : Function.Injective emb := fun x y hxy => by
   apply Fin.ext
   exact congrArg (Fin.val : Fin a -> ℕ) hxy
 let H : SimpleGraph (Fin a) := qdb G0 φ
 let Pset : Finset (Fin a) := (qb9 FS L).image (fun v => emb (e v))
 refine ⟨H, Pset, ?_, ?_, ?_, ?_, ?_⟩

 · intro u hu v hv huv
   obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
   obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
   have huv' : (q0 FS L).Adj u' v' := by
     simpa [H, qdb, G0, hφ_emb] using huv
   exact qgn FS L u' hu' v' hv' huv'

 · have hcard : Pset.card = P.m := by
     change ((qb9 FS L).image (emb ∘ e)).card = P.m
     rw [Finset.card_image_of_injective _ (hemb_inj.comp e.injective), qi3]
     rfl
   rwa [hcard]

 · intro v hv x y hxy hvx hvy
   obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
   obtain ⟨ℓ, rfl⟩ := (qbp FS L v').mp hv'
   have hx' : (q0 FS L).Adj (Sum.inl ℓ) (e.symm (φ x)) := by
     simpa [H, qdb, G0, hφ_emb] using hvx
   have hy' : (q0 FS L).Adj (Sum.inl ℓ) (e.symm (φ y)) := by
     simpa [H, qdb, G0, hφ_emb] using hvy
   have hx_ne : φ x ≠ v0 := by
     intro h
     rw [h] at hx'
     simp [v0, leaf0, q0] at hx'
   have hy_ne : φ y ≠ v0 := by
     intro h
     rw [h] at hy'
     simp [v0, leaf0, q0] at hy'
   have hx_lt : x.val < n0 := by
     by_contra hlt
     exact hx_ne (by simp [φ, hlt])
   have hy_lt : y.val < n0 := by
     by_contra hlt
     exact hy_ne (by simp [φ, hlt])
   have hφ_ne : φ x ≠ φ y := by
     intro h
     apply hxy
     ext
     have := congrArg Fin.val h
     simpa [φ, hx_lt, hy_lt] using this
   have hes_ne : e.symm (φ x) ≠ e.symm (φ y) := fun h => hφ_ne (e.symm.injective h)
   exact qc7 FS L ℓ hes_ne hx' hy'

 · intro I hI
   let f : Fin a -> OldVert FS L := fun x => e.symm (φ x)
   let I' : Finset (OldVert FS L) := I.image f
   have hI' : Indep (q0 FS L) I' := by
     intro u hu v hv huv
     obtain ⟨u0, hu0, rfl⟩ := Finset.mem_image.mp hu
     obtain ⟨v0', hv0', rfl⟩ := Finset.mem_image.mp hv
     exact hI u0 hu0 v0' hv0' huv
   have hdom_le :
       (Pset.filter fun v => ∃ u ∈ I, H.Adj u v).card <=
         ((qb9 FS L).filter fun v' => ∃ u' ∈ I', (q0 FS L).Adj u' v').card := by
     refine Finset.card_le_card_of_injOn f ?_ ?_
     · intro v hv
       rcases Finset.mem_filter.mp hv with ⟨hvP, u, huI, huv⟩
       obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hvP
       have hfv : f (emb (e v')) = v' := by simp [f, hφ_emb]
       refine Finset.mem_filter.mpr ⟨by rw [hfv]; exact hv', f u, Finset.mem_image_of_mem f huI, ?_⟩
       rw [hfv]
       simpa [f, H, qdb, G0, hφ_emb] using huv
     · intro v1 hv1 v2 hv2 heq
       obtain ⟨w1, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hv1).1
       obtain ⟨w2, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hv2).1
       have hw : w1 = w2 := by simpa [f, hφ_emb] using heq
       rw [hw]
   have hcov := qeo FS L I' hI'
   have hcov_r : (((Pset.filter fun v => ∃ u ∈ I, H.Adj u v).card : ℕ) : ℝ) <=
       ((∑ j ∈ Finset.Icc 1 P.h, P.K j * (b ^ 6) ^ j : ℕ) : ℝ) := by
     exact_mod_cast hdom_le.trans hcov
   calc ((Pset.filter fun v => ∃ u ∈ I, H.Adj u v).card : ℝ)
       <= (P.m : ℝ) / (b : ℝ) := hcov_r.trans P.qdm
     _ <= (a : ℝ) / (b : ℝ) := div_le_div_of_nonneg_right hm_le_a hb_pos.le
     _ <= 2 * (a : ℝ) / (b : ℝ) := by
         have : (a : ℝ) <= 2 * (a : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) a]
         exact div_le_div_of_nonneg_right this hb_pos.le

 · refine ((qf2 G0 H φ hφ_surj (fun _ _ => Iff.rfl)).2.2.1 _).mp ?_
   intro T hT
   have he_adj : ∀ u v : OldVert FS L, G0.Adj (e u) (e v) ↔ (q0 FS L).Adj u v := by
     intro u v; simp [G0]
   let T' : Finset (OldVert FS L) := T.map e.symm.toEmbedding
   have hT' : Hits (q0 FS L) T' := qip (q0 FS L) e G0 he_adj T hT
   have hpow := qgw P L hhall T' hT'
   rw [Finset.card_map] at hpow
   exact qg9 hb ha10 P.m_pos hm_le_a hm_half P.qef P.qiy hpow

end

end JSP496

end

section

namespace JSP496

open Filter
open scoped BigOperators
open OAI.LeanBlast.SecondKahnKalai

open scoped Classical

noncomputable section

private theorem qer {x : ℝ} (hx : 0 <= x) (k : ℕ) :
   x ^ k / (Nat.factorial k : ℝ) <= Real.exp x := by
 have hsum := Real.sum_le_exp_of_nonneg hx (k + 1)
 have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
 exact (Finset.single_le_sum (f := fun i => x ^ i / (Nat.factorial i : ℝ))
   (fun i _ => by positivity) hmem).trans hsum

private theorem qe1 {x : ℝ} (hx : 0 <= x) : x ^ 2 / 2 <= Real.exp x := by
 simpa [Nat.factorial] using qer hx 2

private theorem qga {x : ℝ} (hx : 0 <= x) : x ^ 4 / 24 <= Real.exp x := by
 simpa [Nat.factorial] using qer hx 4

private theorem qei : (2 : ℝ) <= Real.exp 1 := by
 linarith [Real.add_one_le_exp (1 : ℝ)]

private theorem qgr (n : ℕ) : (2 : ℝ) ^ n <= Real.exp (n : ℝ) := by
 calc (2 : ℝ) ^ n <= (Real.exp 1) ^ n := pow_le_pow_left₀ (by norm_num) qei n
   _ = Real.exp (n : ℝ) := by rw [<- Real.exp_nat_mul, mul_one]

private theorem qgt : (1 / 2 : ℝ) <= Real.exp (-(1 / 2 : ℝ)) := by
 linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]

private theorem qed (u r : ℕ) :
   ((1 / 2 : ℝ) ^ u) ^ r <= Real.exp (-((u : ℝ) * (r : ℝ)) / 2) := by
 rw [<- pow_mul]
 calc (1 / 2 : ℝ) ^ (u * r)
     <= (Real.exp (-(1 / 2 : ℝ))) ^ (u * r) :=
       pow_le_pow_left₀ (by norm_num) qgt (u * r)
   _ = Real.exp (((u * r : ℕ) : ℝ) * (-(1 / 2 : ℝ))) := by rw [<- Real.exp_nat_mul]
   _ = Real.exp (-((u : ℝ) * (r : ℝ)) / 2) := by push_cast; ring_nf

private theorem qec {c : ℝ} (hc : 0 <= c) (r : ℝ) :
   (Real.exp (-c)) ^ ⌈r⌉₊ <= Real.exp (-c * r) := by
 rw [<- Real.exp_nat_mul]
 exact Real.exp_le_exp.mpr (by nlinarith only [hc, Nat.le_ceil r])

private theorem qja (n : ℕ) : (n : ℝ) <= (2 : ℝ) ^ n := by
 exact_mod_cast (Nat.lt_two_pow_self (n := n)).le

set_option maxHeartbeats 400000 in

private theorem qi8 {b : ℕ} (hb : 100 <= b)
   (g : qg) (hgb : g.b = b) (hgL : g.L = b ^ 2) (hgt_pos : 0 < g.t)
   {X v κ η : ℝ} (hX_pos : 0 < X) (hv_eq : v = Real.log (Real.log X))
   (hv_ge : 24 <= v) (hκ : 0 < κ) (_hη : 0 < η)
   {m h gsz nF : ℕ} (F_lg : q9 b nF)
   (hm_lo : (1 - 1 / (b : ℝ) ^ 10) * (X / (g.M : ℝ)) <= (m : ℝ))
   (hm_hi : (m : ℝ) <= X / (g.M : ℝ))
   (_hh_hi : (h : ℝ) <= Real.log (m : ℝ))
   (hg_lo : 16 * (m : ℝ) / (b : ℝ) ^ 6 <= (gsz : ℝ))
   (hg_hi : (gsz : ℝ) <= 64 * (m : ℝ) / (b : ℝ) ^ 6)
   (hF_lc : ∀ j, (F_lg.qae j).card = m)
   (hF_gc : ∀ j, (F_lg.qac j).card = gsz)
   (hF_val : F_lg.Valid) (hF_cov : F_lg.qbx (2 * (m : ℝ)))
   (hF_hit : qbr F_lg.graph (1 / (b : ℝ) ^ 40) <=
     Real.exp (-(m : ℝ) / ((b : ℝ) ^ 30 * ((h : ℝ) + 2) ^ 12)))
   (Hidx : SimpleGraph (Fin g.qa)) (P : Finset (Fin g.qa))
   (hPcard : (1 - 2 / (b : ℝ)) * (g.qa : ℝ) <= (P.card : ℝ))
   (hPclique : ∀ u ∈ P, ∀ x y, x ≠ y -> Hidx.Adj u x -> Hidx.Adj u y -> Hidx.Adj x y)
   (hPcov : ∀ J : Finset (Fin g.qa), Indep Hidx J ->
     ((P.filter fun u => ∃ s ∈ J, Hidx.Adj s u).card : ℝ) <=
       2 * (g.qa : ℝ) / (b : ℝ))
   (hTau : qcl Hidx (κ * (g.qa : ℝ) / (Real.log (g.qa : ℝ)) ^ 12))
   (hm_big1 : (2 : ℝ) * (b : ℝ) ^ 46 * Real.log (4 * (b : ℝ)) <= (m : ℝ))
   (hm_big2 : 2 * (b : ℝ) ^ 30 * ((h : ℝ) + 2) ^ 12 <= (m : ℝ))
   (hm_t : 2 * (b : ℝ) ^ 6 * (g.t : ℝ) <= (m : ℝ))
   (ht_h : 32 * (b : ℝ) ^ 30 * ((h : ℝ) + 2) ^ 12 <= (g.t : ℝ))
   (hloga_pos : 0 < Real.log (g.qa : ℝ))
   (hκ_loga : κ <= (Real.log (g.qa : ℝ)) ^ 12)
   (hmD : 128 * (b : ℝ) ^ 46 * η * X / v ^ 36 <=
     (m : ℝ) * (κ * (g.qa : ℝ) / (Real.log (g.qa : ℝ)) ^ 12))
   (hpref : 2 + 2 * (g.t : ℝ) * (g.M : ℝ) <= η * X / v ^ 36) :
   ∃ (n A : ℕ) (F : q9 b n),
     F.Valid ∧ F.leaves.card = A ∧
     (1 - 1 / (b : ℝ) ^ 10) * (b : ℝ) * X <= (A : ℝ) ∧
     (A : ℝ) <= (b : ℝ) * X ∧
     (∀ j, (F.qae j).card * b = A ∧
       (1 / (b : ℝ) ^ 6) * X <= ((F.qae j).card : ℝ) ∧
       (1 / (b : ℝ) ^ 6) * X <= ((F.qac j).card : ℝ) ∧
       ((F.qac j).card : ℝ) <= 66 * X / (b : ℝ) ^ 4) ∧
     F.qbx (16 * (A : ℝ) / (b : ℝ)) ∧
     qbr F.graph ((1 / (b : ℝ) ^ 40) / 16) <=
       Real.exp (-η * X / (Real.log (Real.log X)) ^ 36) := by
 subst hgb
 subst hv_eq
 set v := Real.log (Real.log X)
 have hbR : (100 : ℝ) <= (g.b : ℝ) := by exact_mod_cast hb
 have hb_pos : (0 : ℝ) < (g.b : ℝ) := by linarith
 have hb1 : (1 : ℝ) <= (g.b : ℝ) := by linarith
 have hv_pos : 0 < v := by linarith
 have hM_pos : 0 < g.M := g.M_pos
 have hMR : (0 : ℝ) < (g.M : ℝ) := Nat.cast_pos.mpr hM_pos
 have htR : (0 : ℝ) < (g.t : ℝ) := Nat.cast_pos.mpr hgt_pos
 have ha_pos : 0 < g.qa := g.qjp hgt_pos
 have haR : (0 : ℝ) < (g.qa : ℝ) := Nat.cast_pos.mpr ha_pos
 have ha_le_M : (g.qa : ℝ) <= (g.M : ℝ) := by
   let p0 : Fin g.t := ⟨0, hgt_pos⟩
   rw [<- g.qby p0, <- g.card_Pt]
   exact_mod_cast Finset.card_le_univ (g.blocks p0)
 have ha_le_M_nat : g.qa <= g.M := by exact_mod_cast ha_le_M

 have hmR_pos : (0 : ℝ) < (m : ℝ) := by
   have : (0 : ℝ) < 2 * (g.b : ℝ) ^ 6 * (g.t : ℝ) := by positivity
   linarith
 have hm_pos : 0 < m := by exact_mod_cast hmR_pos
 have hgszR_pos : (0 : ℝ) < (gsz : ℝ) := by
   have : (0 : ℝ) < 16 * (m : ℝ) / (g.b : ℝ) ^ 6 := by positivity
   linarith
 have hgsz_pos : 0 < gsz := by exact_mod_cast hgszR_pos
 have hgsz_le_m : (gsz : ℝ) <= (m : ℝ) := by
   have hb6 : (64 : ℝ) <= (g.b : ℝ) ^ 6 := by
     calc (64 : ℝ) <= (g.b : ℝ) ^ 1 := by linarith only [hbR]
       _ <= (g.b : ℝ) ^ 6 := pow_le_pow_right₀ hb1 (by norm_num)
   have h1 : 64 * (m : ℝ) / (g.b : ℝ) ^ 6 <= (m : ℝ) := by
     rw [div_le_iff₀ (by positivity)]; nlinarith only [hb6, hmR_pos]
   linarith
 have hmM_hi : (m : ℝ) * (g.M : ℝ) <= X := (le_div_iff₀ hMR).mp hm_hi
 have hmM_lo : (1 - 1 / (g.b : ℝ) ^ 10) * X <= (m : ℝ) * (g.M : ℝ) := by
   have h := (div_le_iff₀ hMR).mp (by
     calc (1 - 1 / (g.b : ℝ) ^ 10) * X / (g.M : ℝ)
         = (1 - 1 / (g.b : ℝ) ^ 10) * (X / (g.M : ℝ)) := by ring
       _ <= (m : ℝ) := hm_lo)
   linarith
 have hb10 : (2 : ℝ) <= (g.b : ℝ) ^ 10 := by
   calc (2 : ℝ) <= (g.b : ℝ) ^ 1 := by linarith
     _ <= (g.b : ℝ) ^ 10 := pow_le_pow_right₀ hb1 (by norm_num)
 have hmM_half : X / 2 <= (m : ℝ) * (g.M : ℝ) := by
   have hinv : 1 / (g.b : ℝ) ^ 10 <= 1 / 2 :=
     one_div_le_one_div_of_le (by norm_num) hb10
   nlinarith only [hmM_lo, hinv, hX_pos]
 let w : ℕ := ⌊(m : ℝ) / ((g.b : ℝ) ^ 6 * (g.t : ℝ))⌋₊
 have hw_ratio : (2 : ℝ) <= (m : ℝ) / ((g.b : ℝ) ^ 6 * (g.t : ℝ)) := by
   rw [le_div_iff₀ (by positivity)]; linarith
 have hw_le : (w : ℝ) <= (m : ℝ) / ((g.b : ℝ) ^ 6 * (g.t : ℝ)) :=
   Nat.floor_le (by positivity)
 have hw_ge : (m : ℝ) / (2 * (g.b : ℝ) ^ 6 * (g.t : ℝ)) <= (w : ℝ) := by
   have hlt := Nat.lt_floor_add_one ((m : ℝ) / ((g.b : ℝ) ^ 6 * (g.t : ℝ)))
   change (m : ℝ) / ((g.b : ℝ) ^ 6 * (g.t : ℝ)) < (w : ℝ) + 1 at hlt
   have hhalf : (m : ℝ) / (2 * (g.b : ℝ) ^ 6 * (g.t : ℝ)) =
       ((m : ℝ) / ((g.b : ℝ) ^ 6 * (g.t : ℝ))) / 2 := by ring
   linarith
 have hwt_ge : (m : ℝ) / (2 * (g.b : ℝ) ^ 6) <= (w : ℝ) * (g.t : ℝ) := by
   have := mul_le_mul_of_nonneg_right hw_ge htR.le
   calc (m : ℝ) / (2 * (g.b : ℝ) ^ 6)
       = (m : ℝ) / (2 * (g.b : ℝ) ^ 6 * (g.t : ℝ)) * (g.t : ℝ) := by field_simp
     _ <= (w : ℝ) * (g.t : ℝ) := this
 have hwt_le : (g.t : ℝ) * (w : ℝ) <= (m : ℝ) / (g.b : ℝ) ^ 6 := by
   have := mul_le_mul_of_nonneg_right hw_le htR.le
   calc (g.t : ℝ) * (w : ℝ) = (w : ℝ) * (g.t : ℝ) := mul_comm _ _
     _ <= (m : ℝ) / ((g.b : ℝ) ^ 6 * (g.t : ℝ)) * (g.t : ℝ) := this
     _ = (m : ℝ) / (g.b : ℝ) ^ 6 := by field_simp

 obtain ⟨Floc, hFloc_val, hFloc_cov, hFloc_hit⟩ :=
   qes (gc := fun _ => gsz) F_lg hF_val hF_lc hF_gc hF_cov
 obtain ⟨idx⟩ := qh4 g
 set p : ℝ := 1 / (g.b : ℝ) ^ 40
 have hp0 : 0 < p := by positivity
 have hp1 : p <= 1 := by
   rw [div_le_one (by positivity)]
   exact one_le_pow₀ hb1
 have hbp : (g.b : ℝ) * (p / 16) <= 1 / 2 := by
   have hb40 : (g.b : ℝ) <= (g.b : ℝ) ^ 40 := by
     simpa using pow_le_pow_right₀ hb1 (show 1 <= 40 by norm_num)
   have hp_le_inv : (g.b : ℝ) * p <= 1 := by
     rw [show (g.b : ℝ) * p = (g.b : ℝ) / (g.b : ℝ) ^ 40 by ring, div_le_one (by positivity)]
     exact hb40
   linarith

 have hgsz_p0 : (m : ℝ) / (g.b : ℝ) ^ 46 <= (gsz : ℝ) * (p / 16) := by
   calc (m : ℝ) / (g.b : ℝ) ^ 46
       = (16 * (m : ℝ) / (g.b : ℝ) ^ 6) * (p / 16) := by simp only [p]; ring
     _ <= (gsz : ℝ) * (p / 16) := mul_le_mul_of_nonneg_right hg_lo (by positivity)
 have h4b_pos : (0 : ℝ) < 4 * (g.b : ℝ) := by positivity
 have htail : (g.b : ℝ) * Real.exp (-((m : ℝ) * p) / 8) +
     (g.b : ℝ) * Real.exp (-((gsz : ℝ) * p) / 8) <= 1 / 2 := by
   have h1 : Real.exp (-((m : ℝ) * p) / 8) <= Real.exp (-((gsz : ℝ) * p) / 8) :=
     Real.exp_le_exp.mpr (by nlinarith only [hgsz_le_m, hp0])
   have h2 : Real.log (4 * (g.b : ℝ)) <= (gsz : ℝ) * p / 8 := by
     have ha : (m : ℝ) / (g.b : ℝ) ^ 46 <= (gsz : ℝ) * p / 8 := by
       have : (0 : ℝ) <= (gsz : ℝ) * p := by positivity
       linarith only [hgsz_p0, this]
     have hb' : Real.log (4 * (g.b : ℝ)) <= (m : ℝ) / (g.b : ℝ) ^ 46 := by
       rw [le_div_iff₀ (by positivity)]
       have hln : 0 <= Real.log (4 * (g.b : ℝ)) := Real.log_nonneg (by linarith only [hbR])
       nlinarith only [hm_big1, hln, show (0 : ℝ) <= (g.b : ℝ) ^ 46 by positivity]
     linarith
   have h3 : Real.exp (-((gsz : ℝ) * p) / 8) <= 1 / (4 * (g.b : ℝ)) := by
     calc Real.exp (-((gsz : ℝ) * p) / 8)
         <= Real.exp (-Real.log (4 * (g.b : ℝ))) := Real.exp_le_exp.mpr (by linarith)
       _ = (Real.exp (Real.log (4 * (g.b : ℝ))))⁻¹ := Real.exp_neg _
       _ = 1 / (4 * (g.b : ℝ)) := by rw [Real.exp_log h4b_pos, one_div]
   calc (g.b : ℝ) * Real.exp (-((m : ℝ) * p) / 8) +
           (g.b : ℝ) * Real.exp (-((gsz : ℝ) * p) / 8)
       <= 2 * (g.b : ℝ) * Real.exp (-((gsz : ℝ) * p) / 8) := by nlinarith only [h1, hb_pos]
     _ <= 2 * (g.b : ℝ) * (1 / (4 * (g.b : ℝ))) := by nlinarith only [h3, hb_pos]
     _ = 1 / 2 := by field_simp; norm_num
 set qH : ℝ := Real.exp (-(m : ℝ) / (2 * (g.b : ℝ) ^ 46))
 have hqH : (g.b : ℝ) * Real.exp (-((m : ℝ) * (p / 16))) +
     (g.b : ℝ) * Real.exp (-((gsz : ℝ) * (p / 16))) <= qH := by
   have h1 : Real.exp (-((m : ℝ) * (p / 16))) <= Real.exp (-((gsz : ℝ) * (p / 16))) :=
     Real.exp_le_exp.mpr (by nlinarith only [hgsz_le_m, hp0])
   have h2 : 2 * (g.b : ℝ) <= Real.exp ((m : ℝ) / (2 * (g.b : ℝ) ^ 46)) := by
     calc 2 * (g.b : ℝ) <= 4 * (g.b : ℝ) := by linarith
       _ = Real.exp (Real.log (4 * (g.b : ℝ))) := (Real.exp_log h4b_pos).symm
       _ <= Real.exp ((m : ℝ) / (2 * (g.b : ℝ) ^ 46)) := by
           apply Real.exp_le_exp.mpr
           rw [le_div_iff₀ (by positivity)]; linarith
   have h3 : Real.exp (-((gsz : ℝ) * (p / 16))) <= Real.exp (-(m : ℝ) / (g.b : ℝ) ^ 46) :=
     Real.exp_le_exp.mpr (by linarith only [hgsz_p0, show -(m : ℝ) / (g.b : ℝ) ^ 46 = -((m : ℝ) / (g.b : ℝ) ^ 46) by ring])
   calc (g.b : ℝ) * Real.exp (-((m : ℝ) * (p / 16))) +
           (g.b : ℝ) * Real.exp (-((gsz : ℝ) * (p / 16)))
       <= (2 * (g.b : ℝ)) * Real.exp (-(m : ℝ) / (g.b : ℝ) ^ 46) := by nlinarith only [h1, h3, hb_pos]
     _ <= Real.exp ((m : ℝ) / (2 * (g.b : ℝ) ^ 46)) * Real.exp (-(m : ℝ) / (g.b : ℝ) ^ 46) :=
         mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
     _ = qH := by rw [<- Real.exp_add]; congr 1; ring
 set qF : ℝ := Real.exp (-(m : ℝ) / ((g.b : ℝ) ^ 30 * ((h : ℝ) + 2) ^ 12))
 have hqF : qb p (Hits Floc) <= qF := by
   rw [hFloc_hit p]; exact hF_hit
 set Da : ℝ := κ * (g.qa : ℝ) / (Real.log (g.qa : ℝ)) ^ 12
 have hDa_pos : 0 < Da := by positivity

 obtain ⟨π, hπ⟩ := qf7 (w := w) hgt_pos hm_pos hgsz_pos hFloc_val idx Hidx
   hDa_pos hTau hp0 hp1 hbp hqH hqF htail

 have hcov : ∀ I : Finset (qe g m gsz w), Indep (qas (w := w) Floc π idx Hidx) I ->
     (∀ u ∈ I, ¬ u.isLeaf) ->
     ((Finset.univ.filter fun u : qe g m gsz w =>
         u.isLeaf ∧ ∃ s ∈ I, (qas (w := w) Floc π idx Hidx).Adj s u).card : ℝ) <=
       16 * (m : ℝ) * (g.M : ℝ) := fun I hI hInl =>
   qgj hFloc_val hFloc_cov π idx Hidx P hPcard hPclique hPcov I hI hInl
 obtain ⟨LG, hLG_val, hLG_leaves, hLG_cols, hLG_cov, hLG_hit⟩ :=
   qfx hFloc_val π idx Hidx hcov
 refine ⟨Fintype.card (qe g m gsz w), g.b * (m * g.M), LG, hLG_val, hLG_leaves,
   ?_, ?_, ?_, ?_, ?_⟩
 · push_cast; nlinarith only [hmM_lo, hb_pos]
 · push_cast; nlinarith only [hmM_hi, hb_pos]
 · intro j
   obtain ⟨hlj, hgj⟩ := hLG_cols j
   refine ⟨by rw [hlj]; ring, ?_, ?_, ?_⟩
   · rw [hlj]; push_cast
     have hb6 : (2 : ℝ) <= (g.b : ℝ) ^ 6 := by
       calc (2 : ℝ) <= (g.b : ℝ) ^ 1 := by linarith
         _ <= (g.b : ℝ) ^ 6 := pow_le_pow_right₀ hb1 (by norm_num)
     have : 1 / (g.b : ℝ) ^ 6 <= 1 / 2 := one_div_le_one_div_of_le (by norm_num) hb6
     nlinarith only [hmM_half, this, hX_pos]
   · rw [hgj]; push_cast; rw [hgL]; push_cast
     have h1 : 16 * ((m : ℝ) * (g.M : ℝ)) / (g.b : ℝ) ^ 4 <=
         (g.b : ℝ) ^ 2 * (g.M : ℝ) * (gsz : ℝ) := by
       calc 16 * ((m : ℝ) * (g.M : ℝ)) / (g.b : ℝ) ^ 4
           = (g.b : ℝ) ^ 2 * (g.M : ℝ) * (16 * (m : ℝ) / (g.b : ℝ) ^ 6) := by field_simp
         _ <= (g.b : ℝ) ^ 2 * (g.M : ℝ) * (gsz : ℝ) :=
             mul_le_mul_of_nonneg_left hg_lo (by positivity)
     have h2 : (1 / (g.b : ℝ) ^ 6) * X <= 8 * X / (g.b : ℝ) ^ 4 := by
       rw [show (1 / (g.b : ℝ) ^ 6) * X = X / (g.b : ℝ) ^ 6 by ring,
         div_le_div_iff₀ (by positivity) (by positivity)]
       have hb2 : (1 : ℝ) <= 8 * (g.b : ℝ) ^ 2 := by nlinarith only [hbR]
       nlinarith only [hb2, show (0 : ℝ) <= X * (g.b : ℝ) ^ 4 by positivity,
         show 8 * X * (g.b : ℝ) ^ 6 = (8 * (g.b : ℝ) ^ 2) * (X * (g.b : ℝ) ^ 4) by ring]
     have h3 : 8 * X / (g.b : ℝ) ^ 4 <= 16 * ((m : ℝ) * (g.M : ℝ)) / (g.b : ℝ) ^ 4 := by
       apply div_le_div_of_nonneg_right _ (by positivity); linarith
     have h4 : (0 : ℝ) <= 2 * (g.t : ℝ) * (g.qa : ℝ) * (w : ℝ) := by positivity
     linarith
   · rw [hgj]; push_cast; rw [hgL]; push_cast
     have h1 : (g.b : ℝ) ^ 2 * (g.M : ℝ) * (gsz : ℝ) <=
         64 * ((m : ℝ) * (g.M : ℝ)) / (g.b : ℝ) ^ 4 := by
       calc (g.b : ℝ) ^ 2 * (g.M : ℝ) * (gsz : ℝ)
           <= (g.b : ℝ) ^ 2 * (g.M : ℝ) * (64 * (m : ℝ) / (g.b : ℝ) ^ 6) :=
             mul_le_mul_of_nonneg_left hg_hi (by positivity)
         _ = 64 * ((m : ℝ) * (g.M : ℝ)) / (g.b : ℝ) ^ 4 := by field_simp
     have h2 : 2 * (g.t : ℝ) * (g.qa : ℝ) * (w : ℝ) <=
         2 * ((m : ℝ) * (g.M : ℝ)) / (g.b : ℝ) ^ 4 := by
       calc 2 * (g.t : ℝ) * (g.qa : ℝ) * (w : ℝ)
           = 2 * (g.qa : ℝ) * ((g.t : ℝ) * (w : ℝ)) := by ring
         _ <= 2 * (g.M : ℝ) * ((m : ℝ) / (g.b : ℝ) ^ 6) := mul_le_mul (by linarith only [ha_le_M]) hwt_le (by positivity) (by positivity)
         _ = 2 * ((m : ℝ) * (g.M : ℝ)) / (g.b : ℝ) ^ 6 := by ring
         _ <= 2 * ((m : ℝ) * (g.M : ℝ)) / (g.b : ℝ) ^ 4 := by
             apply div_le_div_of_nonneg_left (by positivity) (by positivity)
             exact pow_le_pow_right₀ hb1 (by norm_num)
     have h3 : 66 * ((m : ℝ) * (g.M : ℝ)) / (g.b : ℝ) ^ 4 <= 66 * X / (g.b : ℝ) ^ 4 :=
       div_le_div_of_nonneg_right (by linarith) (by positivity)
     linarith [show 64 * ((m : ℝ) * (g.M : ℝ)) / (g.b : ℝ) ^ 4 +
         2 * ((m : ℝ) * (g.M : ℝ)) / (g.b : ℝ) ^ 4 =
         66 * ((m : ℝ) * (g.M : ℝ)) / (g.b : ℝ) ^ 4 by ring]
 · convert hLG_cov using 1
   push_cast; field_simp
 · 
   rw [hLG_hit (p / 16)]
   refine hπ.trans ?_
   set E : ℝ := (m : ℝ) * Da / (64 * (g.b : ℝ) ^ 46)
   have hE_ge : 2 * η * X / v ^ 36 <= E := by
     rw [show E = (m : ℝ) * Da / (64 * (g.b : ℝ) ^ 46) by rfl,
       le_div_iff₀ (by positivity)]
     linarith [show 2 * η * X / v ^ 36 * (64 * (g.b : ℝ) ^ 46) =
       128 * (g.b : ℝ) ^ 46 * η * X / v ^ 36 by ring]
   have hE_nn : 0 <= E := by positivity
   have hpref_common : (g.t : ℝ) * (2 : ℝ) ^ g.qa <= Real.exp (2 * (g.t : ℝ) * (g.M : ℝ)) ∧
       (2 : ℝ) ^ (g.t * g.qa) <= Real.exp (2 * (g.t : ℝ) * (g.M : ℝ)) ∧
       (2 : ℝ) ^ g.t <= Real.exp (2 * (g.t : ℝ) * (g.M : ℝ)) := by
     have hta_le : g.t * g.qa <= g.t * g.M := Nat.mul_le_mul_left g.t ha_le_M_nat
     have hta2 : g.t * g.qa <= 2 * g.t * g.M := by rw [mul_assoc]; exact hta_le.trans (by omega)
     have h1 : g.t + g.qa <= 2 * g.t * g.M := by
       have : g.t <= g.t * g.M := Nat.le_mul_of_pos_right g.t hM_pos
       have : g.qa <= g.t * g.M :=
         ha_le_M_nat.trans (Nat.le_mul_of_pos_left g.M hgt_pos)
       rw [mul_assoc]; omega
     have h2 : g.t <= 2 * g.t * g.M := by
       have : g.t <= g.t * g.M := Nat.le_mul_of_pos_right g.t hM_pos
       rw [mul_assoc]; omega
     have hpow : ∀ k : ℕ, k <= 2 * g.t * g.M -> (2 : ℝ) ^ k <= Real.exp (2 * (g.t : ℝ) * (g.M : ℝ)) := by
       intro k hk
       calc (2 : ℝ) ^ k <= (2 : ℝ) ^ (2 * g.t * g.M) := pow_le_pow_right₀ (by norm_num) hk
         _ <= Real.exp ((2 * g.t * g.M : ℕ) : ℝ) := qgr _
         _ = Real.exp (2 * (g.t : ℝ) * (g.M : ℝ)) := by push_cast; rfl
     refine ⟨?_, hpow _ hta2, hpow _ h2⟩
     calc (g.t : ℝ) * (2 : ℝ) ^ g.qa
         <= (2 : ℝ) ^ g.t * (2 : ℝ) ^ g.qa :=
           mul_le_mul_of_nonneg_right (qja g.t) (by positivity)
       _ = (2 : ℝ) ^ (g.t + g.qa) := (pow_add 2 g.t g.qa).symm
       _ <= Real.exp (2 * (g.t : ℝ) * (g.M : ℝ)) := hpow _ h1
   have ht1 : qH ^ ⌈Da / 4⌉₊ <= Real.exp (-E) := by
     have h1 := qec (c := (m : ℝ) / (2 * (g.b : ℝ) ^ 46)) (by positivity) (Da / 4)
     have hq : qH = Real.exp (-((m : ℝ) / (2 * (g.b : ℝ) ^ 46))) := by simp only [qH]; ring_nf
     rw [hq]
     refine h1.trans (Real.exp_le_exp.mpr ?_)
     have : 0 <= (m : ℝ) * Da / (g.b : ℝ) ^ 46 := by positivity
     linarith [show -((m : ℝ) / (2 * (g.b : ℝ) ^ 46)) * (Da / 4) =
         -(1 / 8 : ℝ) * ((m : ℝ) * Da / (g.b : ℝ) ^ 46) by ring,
       show -E = -(1 / 64 : ℝ) * ((m : ℝ) * Da / (g.b : ℝ) ^ 46) by ring]
   have ht2 : ((1 / 2 : ℝ) ^ w) ^ ⌈(g.t : ℝ) * Da / 16⌉₊ <= Real.exp (-E) := by
     refine (qed w _).trans (Real.exp_le_exp.mpr ?_)
     have hce := Nat.le_ceil ((g.t : ℝ) * Da / 16)
     have hb40 : (1 : ℝ) <= (g.b : ℝ) ^ 40 := one_le_pow₀ hb1
     have hmd : (m : ℝ) * Da / (64 * (g.b : ℝ) ^ 46) <= (m : ℝ) * Da / (64 * (g.b : ℝ) ^ 6) :=
       div_le_div_of_nonneg_left (by positivity) (by positivity)
         (by linarith only [pow_le_pow_right₀ hb1 (show 6 <= 46 by norm_num)])
     have hwtD : (m : ℝ) * Da / (64 * (g.b : ℝ) ^ 6) <=
         (w : ℝ) * ((⌈(g.t : ℝ) * Da / 16⌉₊ : ℕ) : ℝ) / 2 := by
       have h1 : (m : ℝ) / (2 * (g.b : ℝ) ^ 6) * Da / 32 <=
           (w : ℝ) * (g.t : ℝ) * Da / 32 := by nlinarith only [hwt_ge, hDa_pos]
       have h2 : (w : ℝ) * (g.t : ℝ) * Da / 32 =
           (w : ℝ) * ((g.t : ℝ) * Da / 16) / 2 := by ring
       have h3 : (w : ℝ) * ((g.t : ℝ) * Da / 16) / 2 <=
           (w : ℝ) * ((⌈(g.t : ℝ) * Da / 16⌉₊ : ℕ) : ℝ) / 2 := by nlinarith only [hce, Nat.cast_nonneg (α := ℝ) w]
       linarith [show (m : ℝ) * Da / (64 * (g.b : ℝ) ^ 6) =
         (m : ℝ) / (2 * (g.b : ℝ) ^ 6) * Da / 32 by ring]
     linarith
   have ht3 : ((1 / 2 : ℝ) ^ (g.qa * w)) ^ ⌈(g.t : ℝ) / 4⌉₊ <= Real.exp (-E) := by
     refine (qed (g.qa * w) _).trans (Real.exp_le_exp.mpr ?_)
     have hce := Nat.le_ceil ((g.t : ℝ) / 4)
     have hDa_le_a : Da <= (g.qa : ℝ) := by
       rw [show Da = κ * (g.qa : ℝ) / (Real.log (g.qa : ℝ)) ^ 12 by rfl,
         div_le_iff₀ (by positivity)]
       exact mul_le_mul_of_nonneg_left hκ_loga haR.le |> fun h => by linarith only [h]
     have h1 : (m : ℝ) * Da / (16 * (g.b : ℝ) ^ 6) <=
         ((g.qa * w : ℕ) : ℝ) * ((⌈(g.t : ℝ) / 4⌉₊ : ℕ) : ℝ) / 2 := by
       push_cast
       have ha : (m : ℝ) / (2 * (g.b : ℝ) ^ 6) * Da / 8 <=
           (g.qa : ℝ) * ((w : ℝ) * (g.t : ℝ)) / 8 := by
         have hm' := mul_le_mul hwt_ge hDa_le_a hDa_pos.le (by positivity)
         linarith only [hm']
       have hb' : (g.qa : ℝ) * (w : ℝ) * ((g.t : ℝ) / 4) / 2 <=
           (g.qa : ℝ) * (w : ℝ) * ((⌈(g.t : ℝ) / 4⌉₊ : ℕ) : ℝ) / 2 := by nlinarith only [hce, show (0 : ℝ) <= (g.qa : ℝ) * (w : ℝ) by positivity]
       linarith [show (m : ℝ) * Da / (16 * (g.b : ℝ) ^ 6) =
         (m : ℝ) / (2 * (g.b : ℝ) ^ 6) * Da / 8 by ring]
     have h2 : E <= (m : ℝ) * Da / (16 * (g.b : ℝ) ^ 6) :=
       div_le_div_of_nonneg_left (by positivity) (by positivity) (by
         have hp := pow_le_pow_right₀ hb1 (show 6 <= 46 by norm_num)
         have hnn : (0 : ℝ) <= (g.b : ℝ) ^ 6 := by positivity
         linarith only [hp, hnn])
     linarith
   have ht4 : (2 * qF) ^ ⌈(g.t : ℝ) * Da / 16⌉₊ <= Real.exp (-E) := by
     set D : ℝ := (g.b : ℝ) ^ 30 * ((h : ℝ) + 2) ^ 12
     have hD_pos : 0 < D := by positivity
     have h2qF : 2 * qF <= Real.exp (-((m : ℝ) / (2 * D))) := by
       have h2le : (2 : ℝ) <= Real.exp ((m : ℝ) / (2 * D)) :=
         qei.trans (Real.exp_le_exp.mpr (by rw [le_div_iff₀ (by positivity)]; linarith))
       calc 2 * qF <= Real.exp ((m : ℝ) / (2 * D)) * Real.exp (-(m : ℝ) / D) :=
             mul_le_mul_of_nonneg_right h2le (Real.exp_pos _).le
         _ = Real.exp (-((m : ℝ) / (2 * D))) := by rw [<- Real.exp_add]; congr 1; ring
     have hpow := pow_le_pow_left₀ (by positivity) h2qF ⌈(g.t : ℝ) * Da / 16⌉₊
     refine hpow.trans ((qec (by positivity) _).trans (Real.exp_le_exp.mpr ?_))
     have hratio : (m : ℝ) * Da <= (m : ℝ) * (g.t : ℝ) * Da / (32 * D) := by
       rw [le_div_iff₀ (by positivity)]
       have ht_h' : 32 * D <= (g.t : ℝ) := by dsimp only [D]; rwa [<- mul_assoc]
       have hmul := mul_le_mul_of_nonneg_left ht_h' (show (0 : ℝ) <= (m : ℝ) * Da by positivity)
       linarith only [hmul]
     have hEle : E <= (m : ℝ) * Da := by
       rw [show E = (m : ℝ) * Da / (64 * (g.b : ℝ) ^ 46) by rfl, div_le_iff₀ (by positivity)]
       have h1b : (1 : ℝ) <= (g.b : ℝ) ^ 46 := one_le_pow₀ hb1
       have hmd : (0 : ℝ) <= (m : ℝ) * Da := by positivity
       nlinarith only [h1b, hmd]
     have heq' : -((m : ℝ) / (2 * D)) * ((g.t : ℝ) * Da / 16) =
       -((m : ℝ) * (g.t : ℝ) * Da / (32 * D)) := by ring
     linarith only [hratio, hEle, heq']
   set P0 := Real.exp (2 * (g.t : ℝ) * (g.M : ℝ))
   have hP0_nn : 0 <= P0 := (Real.exp_pos _).le
   have h4exp : (4 : ℝ) <= Real.exp 2 := by
     calc (4 : ℝ) = 2 ^ 2 := by norm_num
       _ <= Real.exp (2 : ℕ) := qgr 2
       _ = Real.exp 2 := by norm_num
   calc (g.t : ℝ) * (2 : ℝ) ^ g.qa * qH ^ ⌈Da / 4⌉₊ +
         (2 : ℝ) ^ (g.t * g.qa) * ((1 / 2 : ℝ) ^ w) ^ ⌈(g.t : ℝ) * Da / 16⌉₊ +
         (2 : ℝ) ^ g.t * ((1 / 2 : ℝ) ^ (g.qa * w)) ^ ⌈(g.t : ℝ) / 4⌉₊ +
         (2 : ℝ) ^ (g.t * g.qa) * (2 * qF) ^ ⌈(g.t : ℝ) * Da / 16⌉₊
       <= P0 * Real.exp (-E) + P0 * Real.exp (-E) + P0 * Real.exp (-E) + P0 * Real.exp (-E) := by
         refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
         · exact mul_le_mul hpref_common.1 ht1 (by positivity) hP0_nn
         · exact mul_le_mul hpref_common.2.1 ht2 (by positivity) hP0_nn
         · exact mul_le_mul hpref_common.2.2 ht3 (by positivity) hP0_nn
         · exact mul_le_mul hpref_common.2.1 ht4 (by positivity) hP0_nn
     _ = 4 * (P0 * Real.exp (-E)) := by ring
     _ <= Real.exp 2 * (Real.exp (2 * (g.t : ℝ) * (g.M : ℝ)) * Real.exp (-E)) :=
         mul_le_mul_of_nonneg_right h4exp (by positivity)
     _ = Real.exp (2 + 2 * (g.t : ℝ) * (g.M : ℝ) - E) := by
         rw [<- Real.exp_add, <- Real.exp_add]; congr 1; ring
     _ <= Real.exp (-η * X / v ^ 36) := by
         apply Real.exp_le_exp.mpr
         linarith only [hpref, hE_ge, show -η * X / v ^ 36 = -(η * X / v ^ 36) by ring,
           show 2 * η * X / v ^ 36 = 2 * (η * X / v ^ 36) by ring]

set_option maxHeartbeats 400000 in

theorem qgk
   (hS06 : ∀ᶠ b : ℕ in atTop, ∀ z : ℝ, (b : ℝ) ^ 100 <= z ->
     ∃ (m h g n : ℕ) (F : q9 b n),
       (1 - 1 / (b : ℝ) ^ 10) * z <= (m : ℝ) ∧ (m : ℝ) <= z ∧
       10 <= h ∧ (h : ℝ) <= Real.log (m : ℝ) ∧
       16 * (m : ℝ) / (b : ℝ) ^ 6 <= (g : ℝ) ∧
       (g : ℝ) <= 64 * (m : ℝ) / (b : ℝ) ^ 6 ∧
       F.leaves.card = b * m ∧
       (∀ j, (F.qae j).card = m ∧ (F.qac j).card = g) ∧
       F.Valid ∧ F.qbx (2 * (m : ℝ)) ∧
       qbr F.graph (1 / (b : ℝ) ^ 40) <=
         Real.exp (-(m : ℝ) / ((b : ℝ) ^ 30 * ((h : ℝ) + 2) ^ 12)))
   (hS07 : ∀ᶠ b : ℕ in atTop, ∃ κ : ℝ, 0 < κ ∧
     ∀ᶠ a : ℕ in atTop, ∃ (H : SimpleGraph (Fin a)) (P : Finset (Fin a)),
       Indep H P ∧ (1 - 2 / (b : ℝ)) * (a : ℝ) <= (P.card : ℝ) ∧
       (∀ v ∈ P, ∀ x y, x ≠ y -> H.Adj v x -> H.Adj v y -> H.Adj x y) ∧
       (∀ I : Finset (Fin a), Indep H I ->
         ((P.filter fun v => ∃ u ∈ I, H.Adj u v).card : ℝ) <=
           2 * (a : ℝ) / (b : ℝ)) ∧
       qcl H (κ * (a : ℝ) / (Real.log (a : ℝ)) ^ 12)) :
   ∀ᶠ b : ℕ in atTop,
     ∃ k0 p0 η : ℝ, 0 < k0 ∧ 0 < p0 ∧ p0 < 1 ∧ 0 < η ∧
       ∀ᶠ X : ℝ in atTop, ∃ (n A : ℕ) (F : q9 b n),
         F.Valid ∧ F.leaves.card = A ∧
         (1 - 1 / (b : ℝ) ^ 10) * (b : ℝ) * X <= (A : ℝ) ∧
         (A : ℝ) <= (b : ℝ) * X ∧
         (∀ j, (F.qae j).card * b = A ∧
           k0 * X <= ((F.qae j).card : ℝ) ∧
           k0 * X <= ((F.qac j).card : ℝ) ∧
           ((F.qac j).card : ℝ) <= 66 * X / (b : ℝ) ^ 4) ∧
         F.qbx (16 * (A : ℝ) / (b : ℝ)) ∧
         qbr F.graph p0 <= Real.exp (-η * X / (Real.log (Real.log X)) ^ 36) := by
 filter_upwards [hS06, hS07, qg.qg2, eventually_ge_atTop (100 : ℕ)]
   with b hbS06 hbS07 hbGrid hb
 obtain ⟨κ, hκ, hS07a⟩ := hbS07
 obtain ⟨A₀, hA₀⟩ := Filter.eventually_atTop.mp hS07a
 obtain ⟨Z₀, hZ₀⟩ := Filter.eventually_atTop.mp hbGrid
 have hbR : (100 : ℝ) <= (b : ℝ) := by exact_mod_cast hb
 have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith
 have hb1 : (1 : ℝ) <= (b : ℝ) := by linarith
 let k0 : ℝ := 1 / (b : ℝ) ^ 6
 let p : ℝ := 1 / (b : ℝ) ^ 40
 let p0 : ℝ := p / 16
 let C_D : ℝ := κ / (2 * (3 * (b : ℝ) ^ 9) ^ 12)
 let η : ℝ := C_D / (256 * (b : ℝ) ^ 46)
 have hp0_pos : 0 < p0 := by positivity
 have hp0_lt1 : p0 < 1 := by
   have : (1 : ℝ) <= (b : ℝ) ^ 40 := one_le_pow₀ hb1
   have hp1 : p <= 1 := by rw [div_le_one (by positivity)]; exact this
   show p / 16 < 1; linarith only [hp1]
 have hη_pos : 0 < η := by positivity
 refine ⟨k0, p0, η, by positivity, hp0_pos, hp0_lt1, hη_pos, ?_⟩
 rw [Filter.eventually_atTop]

 let V₀ : ℝ := max (max (max Z₀ ((A₀ : ℝ) + 10)) (max 400 (384 * (b : ℝ) ^ 9)))
   (max (max (Real.exp κ + 3) (4 * max (Real.log (2 * (b : ℝ) ^ 100)) 0 +
     4 * max (Real.log (4 * (b : ℝ) ^ 46 * Real.log (4 * (b : ℝ)))) 0))
   (max (4 * max (Real.log (4 * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12)) 0 + 100)
     (4 * max (Real.log (4 / η)) 0 + 12 + max (Real.log (32 * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12)) 0)))
 refine ⟨Real.exp (Real.exp V₀), fun X hX => ?_⟩
 have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX
 have hlogX_ge : Real.exp V₀ <= Real.log X := by
   rw [<- Real.log_exp (Real.exp V₀)]
   exact Real.log_le_log (Real.exp_pos _) hX
 have hlogX_pos : 0 < Real.log X := lt_of_lt_of_le (Real.exp_pos _) hlogX_ge
 let v : ℝ := Real.log (Real.log X)
 have hv_ge_V0 : V₀ <= v := by
   rw [<- Real.log_exp V₀]
   exact Real.log_le_log (Real.exp_pos _) hlogX_ge
 have hexpv_eq : Real.exp v = Real.log X := Real.exp_log hlogX_pos
 have hv_Z0 : Z₀ <= v := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
   (le_trans (le_max_left _ _) hv_ge_V0)
 have hv_A0 : (A₀ : ℝ) + 10 <= v := le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
   (le_trans (le_max_left _ _) hv_ge_V0)
 have hv_400 : 400 <= v := le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
   (le_trans (le_max_left _ _) hv_ge_V0)
 have hv_b9 : 384 * (b : ℝ) ^ 9 <= v := le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
   (le_trans (le_max_left _ _) hv_ge_V0)
 have hv_κ : Real.exp κ + 3 <= v := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
   (le_trans (le_max_right _ _) hv_ge_V0)
 have hv_c1 : 4 * max (Real.log (2 * (b : ℝ) ^ 100)) 0 +
     4 * max (Real.log (4 * (b : ℝ) ^ 46 * Real.log (4 * (b : ℝ)))) 0 <= v :=
   le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
     (le_trans (le_max_right _ _) hv_ge_V0)
 have hv_c2 : 4 * max (Real.log (4 * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12)) 0 + 100 <= v :=
   le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
     (le_trans (le_max_right _ _) hv_ge_V0)
 have hv_c3 : 4 * max (Real.log (4 / η)) 0 + 12 +
     max (Real.log (32 * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12)) 0 <= v :=
   le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
     (le_trans (le_max_right _ _) hv_ge_V0)
 have hv_pos : 0 < v := by linarith
 have hv_le_expv : v <= Real.exp v := by linarith [Real.add_one_le_exp v]

 obtain ⟨g, hgb, hgL, hgf, hgd, hgt, hgt_pos⟩ := hZ₀ v hv_Z0
 have hM_pos : 0 < g.M := g.M_pos
 have hMR : (0 : ℝ) < (g.M : ℝ) := Nat.cast_pos.mpr hM_pos
 have htR : (0 : ℝ) < (g.t : ℝ) := Nat.cast_pos.mpr hgt_pos

 have hf_le : (g.f : ℝ) <= (b : ℝ) ^ 5 * v ^ 2 := by
   rw [hgf]
   have hlt := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) <= (b : ℝ) ^ 4 * v ^ 2)).le
   have h1 : (1 : ℝ) <= (b : ℝ) ^ 4 * v ^ 2 := by
     have : (1 : ℝ) <= (b : ℝ) ^ 4 := one_le_pow₀ hb1
     nlinarith only [this, hv_400]
   have h2 : 2 * ((b : ℝ) ^ 4 * v ^ 2) <= (b : ℝ) ^ 5 * v ^ 2 := by
     rw [show (b : ℝ) ^ 5 * v ^ 2 = (b : ℝ) * ((b : ℝ) ^ 4 * v ^ 2) by ring]
     nlinarith only [hbR, h1]
   linarith
 have hf_ge : (b : ℝ) ^ 4 * v ^ 2 <= (g.f : ℝ) := by rw [hgf]; exact Nat.le_ceil _
 have hQ_le : (g.Q : ℝ) <= v ^ 3 := by
   change ((g.L * g.f : ℕ) : ℝ) <= v ^ 3
   push_cast; rw [hgL]; push_cast
   have hb7 : (b : ℝ) ^ 7 <= v := by
     have : (b : ℝ) ^ 7 <= (b : ℝ) ^ 9 := pow_le_pow_right₀ hb1 (by norm_num)
     linarith
   calc (b : ℝ) ^ 2 * (g.f : ℝ) <= (b : ℝ) ^ 2 * ((b : ℝ) ^ 5 * v ^ 2) :=
         mul_le_mul_of_nonneg_left hf_le (by positivity)
     _ = (b : ℝ) ^ 7 * v ^ 2 := by ring
     _ <= v * v ^ 2 := mul_le_mul_of_nonneg_right hb7 (by positivity)
     _ = v ^ 3 := by ring
 have hQ_pos : (0 : ℝ) < (g.Q : ℝ) := Nat.cast_pos.mpr g.Q_pos
 have hd_le : (g.d : ℝ) <= (b : ℝ) ^ 9 * v ^ 2 := by
   rw [hgd, hgL]; push_cast
   calc ((b : ℝ) ^ 2) ^ 2 * (g.f : ℝ) <= (b : ℝ) ^ 4 * ((b : ℝ) ^ 5 * v ^ 2) := by
         rw [show ((b : ℝ) ^ 2) ^ 2 = (b : ℝ) ^ 4 by ring]
         exact mul_le_mul_of_nonneg_left hf_le (by positivity)
     _ = (b : ℝ) ^ 9 * v ^ 2 := by ring
 have hlogM_le : Real.log (g.M : ℝ) <= 3 * (b : ℝ) ^ 9 * v ^ 3 := by
   change Real.log ((g.Q ^ g.d : ℕ) : ℝ) <= _
   rw [Nat.cast_pow, Real.log_pow]
   have hlogQ : Real.log (g.Q : ℝ) <= 3 * v := by
     calc Real.log (g.Q : ℝ) <= Real.log (v ^ 3) := Real.log_le_log hQ_pos hQ_le
       _ = (3 : ℕ) * Real.log v := Real.log_pow v 3
       _ <= 3 * v := by norm_num; linarith [Real.log_le_sub_one_of_pos hv_pos]
   have hlogQ_nn : 0 <= Real.log (g.Q : ℝ) := Real.log_nonneg (by exact_mod_cast g.Q_pos)
   calc (g.d : ℝ) * Real.log (g.Q : ℝ)
       <= ((b : ℝ) ^ 9 * v ^ 2) * (3 * v) := mul_le_mul hd_le hlogQ hlogQ_nn (by positivity)
     _ = 3 * (b : ℝ) ^ 9 * v ^ 3 := by ring
 have ht_ge : Real.exp (v ^ 2) <= (g.t : ℝ) := by rw [hgt]; exact Nat.le_ceil _
 have ht_le : (g.t : ℝ) <= Real.exp (2 * v ^ 2) := by
   rw [hgt]
   have h1 := (Nat.ceil_lt_add_one (Real.exp_pos (v ^ 2)).le).le
   have h2 : (1 : ℝ) <= Real.exp (v ^ 2) := Real.one_le_exp (by positivity)
   have h3 : (2 : ℝ) <= Real.exp (v ^ 2) := qei.trans (Real.exp_le_exp.mpr (by nlinarith only [hv_400]))
   calc (⌈Real.exp (v ^ 2)⌉₊ : ℝ) <= 2 * Real.exp (v ^ 2) := by linarith
     _ <= Real.exp (v ^ 2) * Real.exp (v ^ 2) := mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
     _ = Real.exp (2 * v ^ 2) := by rw [<- Real.exp_add]; ring_nf
 have hlogt_le : Real.log (g.t : ℝ) <= (b : ℝ) ^ 9 * v ^ 3 := by
   have h1 : Real.log (g.t : ℝ) <= 2 * v ^ 2 := by
     rw [<- Real.log_exp (2 * v ^ 2)]
     exact Real.log_le_log htR ht_le
   have h2 : (2 : ℝ) <= (b : ℝ) ^ 9 := by
     calc (2 : ℝ) <= (b : ℝ) ^ 1 := by linarith
       _ <= (b : ℝ) ^ 9 := pow_le_pow_right₀ hb1 (by norm_num)
   have h3 : 2 * v ^ 2 <= (b : ℝ) ^ 9 * v ^ 2 := mul_le_mul_of_nonneg_right h2 (by positivity)
   have h4 : (b : ℝ) ^ 9 * v ^ 2 <= (b : ℝ) ^ 9 * v ^ 3 := by
     rw [show (b : ℝ) ^ 9 * v ^ 3 = (b : ℝ) ^ 9 * v ^ 2 * v by ring]
     nlinarith only [hv_400, show (0 : ℝ) <= (b : ℝ) ^ 9 * v ^ 2 by positivity]
   linarith
 have hlogMt_le : Real.log ((g.M : ℝ) * (g.t : ℝ)) <= Real.log X / 4 := by
   rw [Real.log_mul hMR.ne' htR.ne', <- hexpv_eq]
   have h1 : 4 * (b : ℝ) ^ 9 * v ^ 3 <= v ^ 4 / 96 := by
     rw [le_div_iff₀ (by norm_num), show v ^ 4 = v * v ^ 3 by ring]
     nlinarith only [hv_b9, show (0 : ℝ) <= v ^ 3 by positivity]
   have h2 := qga hv_pos.le
   linarith

 have hd_pos : 1 <= g.d := by
   rw [hgd, hgL]
   have : 1 <= g.f := g.hf
   exact Nat.one_le_iff_ne_zero.mpr (by positivity)
 have hM_ge_Q : (g.Q : ℝ) <= (g.M : ℝ) := by
   change ((g.Q : ℕ) : ℝ) <= ((g.Q ^ g.d : ℕ) : ℝ)
   exact_mod_cast Nat.le_self_pow (by omega : g.d ≠ 0) g.Q
 have hM_ge_v : 2 * v <= (g.M : ℝ) := by
   have hQ_ge : 2 * v <= (g.Q : ℝ) := by
     change 2 * v <= ((g.L * g.f : ℕ) : ℝ)
     push_cast; rw [hgL]; push_cast
     have hb4 : (1 : ℝ) <= (b : ℝ) ^ 4 := one_le_pow₀ hb1
     have hfv : v ^ 2 <= (g.f : ℝ) := by nlinarith only [hf_ge, hb4, hv_400]
     have hb2 : (100 : ℝ) <= (b : ℝ) ^ 2 := by nlinarith only [hbR]
     nlinarith only [hfv, hb2, hv_400]
   linarith
 have ha_ge_halfM : (g.M : ℝ) / 2 <= (g.qa : ℝ) := by
   let p0i : Fin g.t := ⟨0, hgt_pos⟩
   have hge := g.qee p0i
   rw [g.qby p0i, hgb] at hge
   have hinv : 4 / (b : ℝ) <= 1 / 2 := by rw [div_le_div_iff₀ hb_pos (by norm_num)]; linarith only [hbR]
   nlinarith only [hge, hinv, hMR]
 have ha_le_M : (g.qa : ℝ) <= (g.M : ℝ) := by
   let p0i : Fin g.t := ⟨0, hgt_pos⟩
   rw [<- g.qby p0i, <- g.card_Pt]
   exact_mod_cast Finset.card_le_univ (g.blocks p0i)
 have ha_ge_v : v <= (g.qa : ℝ) := by linarith
 have ha_ge_A0 : A₀ <= g.qa := by
   exact_mod_cast (by linarith : (A₀ : ℝ) <= (g.qa : ℝ))
 have ha_ge_3 : (3 : ℝ) <= (g.qa : ℝ) := by linarith
 have hloga_pos : 0 < Real.log (g.qa : ℝ) := Real.log_pos (by linarith)
 have hloga_le : Real.log (g.qa : ℝ) <= 3 * (b : ℝ) ^ 9 * v ^ 3 :=
   (Real.log_le_log (by linarith) ha_le_M).trans hlogM_le

 have hlogX_half : Real.log X / 2 <= Real.log (X / (g.M : ℝ)) := by
   rw [Real.log_div hX_pos.ne' hMR.ne']
   have hlogM_le4 : Real.log (g.M : ℝ) <= Real.log X / 4 := by
     have hlogt_nn : 0 <= Real.log (g.t : ℝ) := Real.log_nonneg (by exact_mod_cast hgt_pos)
     rw [Real.log_mul hMR.ne' htR.ne'] at hlogMt_le
     linarith
   linarith
 have hXM_mt : 2 * (b : ℝ) ^ 100 * (g.t : ℝ) <= X / (g.M : ℝ) := by
   rw [le_div_iff₀ hMR]
   have h1 : Real.log (2 * (b : ℝ) ^ 100) <= Real.log X / 4 := by
     rw [<- hexpv_eq]
     have : 4 * max (Real.log (2 * (b : ℝ) ^ 100)) 0 <= v := by
       have : 0 <= max (Real.log (4 * (b : ℝ) ^ 46 * Real.log (4 * (b : ℝ)))) 0 := le_max_right _ _
       linarith
     linarith [le_max_left (Real.log (2 * (b : ℝ) ^ 100)) 0]
   have hlog : Real.log (2 * (b : ℝ) ^ 100 * (g.t : ℝ) * (g.M : ℝ)) <= Real.log X := by
     rw [show 2 * (b : ℝ) ^ 100 * (g.t : ℝ) * (g.M : ℝ) =
         (2 * (b : ℝ) ^ 100) * ((g.M : ℝ) * (g.t : ℝ)) by ring,
       Real.log_mul (by positivity) (by positivity)]
     linarith [hlogX_pos]
   exact (Real.log_le_log_iff (by positivity) hX_pos).mp hlog
 have hXM_b100 : (b : ℝ) ^ 100 <= X / (g.M : ℝ) := by
   have ht1 : (1 : ℝ) <= (g.t : ℝ) := by exact_mod_cast hgt_pos
   nlinarith only [hXM_mt, ht1, show (0 : ℝ) < (b : ℝ) ^ 100 by positivity]

 obtain ⟨m, h, gsz, nF, F_lg, hm_lo, hm_hi, _, hh_hi, hg_lo, hg_hi, _,
     hF_cols, hF_val, hF_cov, hF_hit⟩ := hbS06 (X / (g.M : ℝ)) hXM_b100
 obtain ⟨Hidx, P, _, hPcard, hPclique, hPcov, hTau⟩ := hA₀ g.qa ha_ge_A0
 have hb10 : (2 : ℝ) <= (b : ℝ) ^ 10 := by
   calc (2 : ℝ) <= (b : ℝ) ^ 1 := by linarith
     _ <= (b : ℝ) ^ 10 := pow_le_pow_right₀ hb1 (by norm_num)
 have hm_half : X / (g.M : ℝ) / 2 <= (m : ℝ) := by
   have hinv : 1 / (b : ℝ) ^ 10 <= 1 / 2 := one_div_le_one_div_of_le (by norm_num) hb10
   nlinarith only [hm_lo, hinv, show 0 < X / (g.M : ℝ) by positivity]
 have hm_t : 2 * (b : ℝ) ^ 6 * (g.t : ℝ) <= (m : ℝ) := by
   have hb94 : (2 : ℝ) <= (b : ℝ) ^ 94 := by
     calc (2 : ℝ) <= (b : ℝ) ^ 1 := by linarith
       _ <= (b : ℝ) ^ 94 := pow_le_pow_right₀ hb1 (by norm_num)
   have : 2 * (b : ℝ) ^ 6 * (g.t : ℝ) <= (b : ℝ) ^ 100 * (g.t : ℝ) := by
     rw [show (b : ℝ) ^ 100 * (g.t : ℝ) = (b : ℝ) ^ 94 * ((b : ℝ) ^ 6 * (g.t : ℝ)) by ring]
     nlinarith only [hb94, show (0 : ℝ) < (b : ℝ) ^ 6 * (g.t : ℝ) by positivity]
   linarith
 have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith [show (0 : ℝ) < 2 * (b : ℝ) ^ 6 * (g.t : ℝ) by positivity]
 have hm_exp : Real.exp (Real.log X / 2) / 2 <= (m : ℝ) := by
   have h1 : Real.exp (Real.log X / 2) <= X / (g.M : ℝ) := by
     rw [<- Real.exp_log (show 0 < X / (g.M : ℝ) by positivity)]
     exact Real.exp_le_exp.mpr hlogX_half
   linarith
 have hlog2m : Real.log X / 2 <= Real.log (2 * (m : ℝ)) := by
   rw [<- Real.log_exp (Real.log X / 2)]
   exact Real.log_le_log (Real.exp_pos _) (by linarith)
 have hm_big1 : 2 * (b : ℝ) ^ 46 * Real.log (4 * (b : ℝ)) <= (m : ℝ) := by
   have hpos : 0 < 4 * (b : ℝ) ^ 46 * Real.log (4 * (b : ℝ)) := by
     have : 0 < Real.log (4 * (b : ℝ)) := Real.log_pos (by linarith)
     positivity
   have h1 : Real.log (4 * (b : ℝ) ^ 46 * Real.log (4 * (b : ℝ))) <= Real.log X / 2 := by
     rw [<- hexpv_eq]
     have : 0 <= max (Real.log (2 * (b : ℝ) ^ 100)) 0 := le_max_right _ _
     linarith [le_max_left (Real.log (4 * (b : ℝ) ^ 46 * Real.log (4 * (b : ℝ)))) 0]
   have h2 : 4 * (b : ℝ) ^ 46 * Real.log (4 * (b : ℝ)) <= 2 * (m : ℝ) :=
     (Real.log_le_log_iff hpos (by positivity)).mp (h1.trans hlog2m)
   linarith
 have hh2_le : ((h : ℝ) + 2) <= 2 * Real.exp v := by
   have hM1 : (1 : ℝ) <= (g.M : ℝ) := by exact_mod_cast hM_pos
   have hm_le_X : (m : ℝ) <= X := hm_hi.trans (div_le_self hX_pos.le hM1)
   have hlogm : Real.log (m : ℝ) <= Real.exp v := by
     rw [hexpv_eq]; exact Real.log_le_log hm_pos hm_le_X
   linarith
 have hh2_pow : ((h : ℝ) + 2) ^ 12 <= (2 : ℝ) ^ 12 * Real.exp (12 * v) := by
   calc ((h : ℝ) + 2) ^ 12 <= (2 * Real.exp v) ^ 12 := pow_le_pow_left₀ (by positivity) hh2_le 12
     _ = (2 : ℝ) ^ 12 * (Real.exp v) ^ 12 := mul_pow _ _ _
     _ = (2 : ℝ) ^ 12 * Real.exp (12 * v) := by rw [<- Real.exp_nat_mul]; norm_num
 have h12v_le : 12 * v <= Real.exp v / 4 := by
   have h := qe1 hv_pos.le
   nlinarith only [h, hv_400]
 have hm_big2 : 2 * (b : ℝ) ^ 30 * ((h : ℝ) + 2) ^ 12 <= (m : ℝ) := by
   have hpos : 0 < 4 * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12 := by positivity
   have h1 : Real.log (4 * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12) <= Real.exp v / 4 := by
     have hml : 4 * Real.log (4 * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12) + 100 <= Real.exp v :=
       ((add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ 0) (by norm_num)) le_rfl).trans hv_c2).trans hv_le_expv
     have h4 : 4 * Real.log (4 * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12) <= Real.exp v :=
       (le_add_of_nonneg_right (by norm_num)).trans hml
     rw [le_div_iff₀ (by norm_num), mul_comm]; exact h4
   have h2 : Real.log (4 * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12) + 12 * v <= Real.log X / 2 := by
     rw [<- hexpv_eq]; linarith
   have h3 : 4 * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12 * Real.exp (12 * v) <= Real.exp (Real.log X / 2) := by
     calc 4 * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12 * Real.exp (12 * v)
         = Real.exp (Real.log (4 * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12)) * Real.exp (12 * v) := by
           rw [Real.exp_log hpos]
       _ = Real.exp (Real.log (4 * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12) + 12 * v) := (Real.exp_add _ _).symm
       _ <= Real.exp (Real.log X / 2) := Real.exp_le_exp.mpr h2
   have h4 : 4 * (b : ℝ) ^ 30 * ((h : ℝ) + 2) ^ 12 <=
       4 * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12 * Real.exp (12 * v) := by
     rw [show 4 * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12 * Real.exp (12 * v) =
       4 * (b : ℝ) ^ 30 * ((2 : ℝ) ^ 12 * Real.exp (12 * v)) by ring]
     exact mul_le_mul_of_nonneg_left hh2_pow (by positivity)
   linarith
 have ht_h : 32 * (b : ℝ) ^ 30 * ((h : ℝ) + 2) ^ 12 <= (g.t : ℝ) := by
   have hpos : 0 < 32 * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12 := by positivity
   have h1 : 12 * v + Real.log (32 * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12) <= v ^ 2 := by
     have hc : 12 + Real.log (32 * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12) <= v := by
       have ha0 : (0 : ℝ) <= 4 * max (Real.log (4 / η)) 0 :=
         mul_nonneg (by norm_num) (le_max_right _ 0)
       have hb0 := le_max_left (Real.log (32 * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12)) 0
       have hstep : 0 + 12 + Real.log (32 * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12) <=
           4 * max (Real.log (4 / η)) 0 + 12 + max (Real.log (32 * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12)) 0 :=
         add_le_add (add_le_add ha0 le_rfl) hb0
       rw [zero_add] at hstep
       exact hstep.trans hv_c3
     nlinarith only [hc, hv_400]
   have h2 : 32 * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12 * Real.exp (12 * v) <= Real.exp (v ^ 2) := by
     calc _ = Real.exp (Real.log (32 * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12)) * Real.exp (12 * v) := by
             rw [Real.exp_log hpos]
       _ = Real.exp (Real.log (32 * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12) + 12 * v) := (Real.exp_add _ _).symm
       _ <= Real.exp (v ^ 2) := Real.exp_le_exp.mpr (by linarith)
   calc 32 * (b : ℝ) ^ 30 * ((h : ℝ) + 2) ^ 12
       <= 32 * (b : ℝ) ^ 30 * ((2 : ℝ) ^ 12 * Real.exp (12 * v)) :=
         mul_le_mul_of_nonneg_left hh2_pow (by positivity)
     _ = 32 * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12 * Real.exp (12 * v) := by ring
     _ <= (g.t : ℝ) := h2.trans ht_ge
 have hκ_loga : κ <= (Real.log (g.qa : ℝ)) ^ 12 := by
   have h1 : κ <= Real.log (g.qa : ℝ) := by
     rw [<- Real.log_exp κ]
     exact Real.log_le_log (Real.exp_pos κ) (by linarith)
   have h2 : (1 : ℝ) <= Real.log (g.qa : ℝ) := by
     rw [<- Real.log_exp 1]
     exact Real.log_le_log (Real.exp_pos 1) (by
       have := Real.exp_one_lt_d9; linarith)
   calc κ <= (Real.log (g.qa : ℝ)) ^ 1 := by simpa using h1
     _ <= (Real.log (g.qa : ℝ)) ^ 12 := pow_le_pow_right₀ h2 (by norm_num)
 have hmD : 128 * (b : ℝ) ^ 46 * η * X / v ^ 36 <=
     (m : ℝ) * (κ * (g.qa : ℝ) / (Real.log (g.qa : ℝ)) ^ 12) := by
   have hloga12 : (Real.log (g.qa : ℝ)) ^ 12 <= (3 * (b : ℝ) ^ 9) ^ 12 * v ^ 36 := by
     calc (Real.log (g.qa : ℝ)) ^ 12
         <= (3 * (b : ℝ) ^ 9 * v ^ 3) ^ 12 := pow_le_pow_left₀ hloga_pos.le hloga_le 12
       _ = (3 * (b : ℝ) ^ 9) ^ 12 * v ^ 36 := by ring
   have hDa_ge : C_D * (g.M : ℝ) / v ^ 36 <=
       κ * (g.qa : ℝ) / (Real.log (g.qa : ℝ)) ^ 12 := by
     calc C_D * (g.M : ℝ) / v ^ 36
         = κ * ((g.M : ℝ) / 2) / ((3 * (b : ℝ) ^ 9) ^ 12 * v ^ 36) := by simp only [C_D]; ring
       _ <= κ * (g.qa : ℝ) / ((3 * (b : ℝ) ^ 9) ^ 12 * v ^ 36) :=
           div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha_ge_halfM hκ.le) (by positivity)
       _ <= κ * (g.qa : ℝ) / (Real.log (g.qa : ℝ)) ^ 12 :=
           div_le_div_of_nonneg_left (by positivity) (by positivity) hloga12
   calc 128 * (b : ℝ) ^ 46 * η * X / v ^ 36
       = (X / (g.M : ℝ) / 2) * (C_D * (g.M : ℝ) / v ^ 36) := by
         simp only [η]; field_simp; ring
     _ <= (m : ℝ) * (κ * (g.qa : ℝ) / (Real.log (g.qa : ℝ)) ^ 12) :=
         mul_le_mul hm_half hDa_ge (by positivity) hm_pos.le
 have hpref : 2 + 2 * (g.t : ℝ) * (g.M : ℝ) <= η * X / v ^ 36 := by
   have h1 : (1 : ℝ) <= (g.t : ℝ) * (g.M : ℝ) := by
     have : (1 : ℝ) <= (g.t : ℝ) := by exact_mod_cast hgt_pos
     have : (1 : ℝ) <= (g.M : ℝ) := by exact_mod_cast hM_pos
     exact one_le_mul_of_one_le_of_one_le ‹_› this
   have h4mt : 4 * (g.t : ℝ) * (g.M : ℝ) * v ^ 36 / η <= X := by
     have hlog4η : Real.log (4 / η) <= Real.log X / 4 := by
       rw [<- hexpv_eq]
       have ha0 : 4 * Real.log (4 / η) <= 4 * max (Real.log (4 / η)) 0 :=
         mul_le_mul_of_nonneg_left (le_max_left _ 0) (by norm_num)
       have hb0 : (0 : ℝ) <= max (Real.log (32 * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12)) 0 := le_max_right _ 0
       have hstep : 4 * Real.log (4 / η) + 0 + 0 <=
           4 * max (Real.log (4 / η)) 0 + 12 + max (Real.log (32 * (b : ℝ) ^ 30 * (2 : ℝ) ^ 12)) 0 :=
         add_le_add (add_le_add ha0 (by norm_num)) hb0
       rw [add_zero, add_zero] at hstep
       have h4 : 4 * Real.log (4 / η) <= Real.exp v := (hstep.trans hv_c3).trans hv_le_expv
       linarith only [h4]
     have h36v : Real.log (v ^ 36) <= Real.log X / 4 := by
       rw [Real.log_pow, <- hexpv_eq]
       have hlv : Real.log v <= v := by linarith only [Real.log_le_sub_one_of_pos hv_pos]
       have hsq := qe1 hv_pos.le
       push_cast
       nlinarith only [hlv, hsq, hv_400]
     have hlog : Real.log ((4 / η) * ((g.M : ℝ) * (g.t : ℝ)) * v ^ 36) <= Real.log X := by
       rw [Real.log_mul (by positivity) (by positivity),
         Real.log_mul (by positivity) (by positivity)]
       linarith only [hlog4η, hlogMt_le, h36v, hlogX_pos]
     have hex := (Real.log_le_log_iff (by positivity) hX_pos).mp hlog
     rwa [show (4 / η) * ((g.M : ℝ) * (g.t : ℝ)) * v ^ 36 =
       4 * (g.t : ℝ) * (g.M : ℝ) * v ^ 36 / η by ring] at hex
   have h4le : 4 * (g.t : ℝ) * (g.M : ℝ) <= η * X / v ^ 36 := by
     rw [le_div_iff₀ (by positivity)]
     have h := (div_le_iff₀ hη_pos).mp h4mt
     linarith only [h, mul_comm X η]
   linarith only [h1, h4le]
 exact qi8 hb g hgb hgL hgt_pos hX_pos rfl (by linarith) hκ hη_pos F_lg
   hm_lo hm_hi hh_hi hg_lo hg_hi (fun j => (hF_cols j).1) (fun j => (hF_cols j).2)
   hF_val hF_cov hF_hit Hidx P hPcard hPclique hPcov hTau
   hm_big1 hm_big2 hm_t ht_h hloga_pos hκ_loga hmD hpref

theorem qjo :
   ∀ᶠ b : ℕ in atTop,
     ∃ k0 p0 η : ℝ, 0 < k0 ∧ 0 < p0 ∧ p0 < 1 ∧ 0 < η ∧
       ∀ᶠ X : ℝ in atTop, ∃ (n A : ℕ) (F : q9 b n),
         F.Valid ∧ F.leaves.card = A ∧
         (1 - 1 / (b : ℝ) ^ 10) * (b : ℝ) * X <= (A : ℝ) ∧
         (A : ℝ) <= (b : ℝ) * X ∧
         (∀ j, (F.qae j).card * b = A ∧
           k0 * X <= ((F.qae j).card : ℝ) ∧
           k0 * X <= ((F.qac j).card : ℝ) ∧
           ((F.qac j).card : ℝ) <= 66 * X / (b : ℝ) ^ 4) ∧
         F.qbx (16 * (A : ℝ) / (b : ℝ)) ∧
         qbr F.graph p0 <= Real.exp (-η * X / (Real.log (Real.log X)) ^ 36) :=
 qgk qi4 qiq

end

end JSP496

end

section

namespace JSP496

open scoped BigOperators
open Filter
open OAI.LeanBlast.SecondKahnKalai
open qg (qi qu ql qh)

open scoped Classical

noncomputable section

def qe3 {g : qg} {lc : ℕ} {gc : Fin g.b -> ℕ}
   (p : Fin g.t) (x : g.Pt) (π : ql g.b lc gc)
   (T : Finset (g.qh lc gc)) : Finset (qi g.b lc gc) :=
 Finset.univ.filter fun w => g.qm p x π w ∈ T

def qr {g : qg} {lc : ℕ} {gc : Fin g.b -> ℕ}
   (H : SimpleGraph (qi g.b lc gc))
   (p : Fin g.t) (x : g.Pt) (π : ql g.b lc gc)
   (T : Finset (g.qh lc gc)) : Prop :=
 Hits H (qe3 p x π T)

private def q5 {g : qg} {lc : ℕ} {gc : Fin g.b -> ℕ}
   (p0 : ℝ) (T : Finset (g.qh lc gc)) (p : Fin g.t) (x : g.Pt) : Prop :=
 (∃ c : Fin g.b, (lc : ℝ) * p0 / 4 <=
     ((Finset.univ.filter fun i : Fin lc => qh.leaf x c i ∈ T).card : ℝ)) ∨
 (∃ c : Fin g.b, (gc c : ℝ) * p0 / 4 <=
     ((Finset.univ.filter fun i : Fin (gc c) =>
       qh.guard c (g.guardPt p x c) (g.binFin p x) i ∈ T).card : ℝ))

private theorem qg0 {g : qg} {lc : ℕ} {gc : Fin g.b -> ℕ}
   {k0 p0 ξ X : ℝ} (hk0 : 0 < k0) (hp0 : 0 < p0) (hX : 0 < X)
   (hlc : k0 * X <= (lc : ℝ)) (hgc : ∀ c, k0 * X <= (gc c : ℝ))
   {T : Finset (g.qh lc gc)} (hT : (T.card : ℝ) <= ξ * (g.M : ℝ) * X)
   (p : Fin g.t) :
   (((g.blocks p).filter fun x => q5 p0 T p x).card : ℝ) <=
     4 * ξ * (g.M : ℝ) / (p0 * k0) := by
 let S := (g.blocks p).filter fun x => q5 p0 T p x
 let slice : g.Pt -> Finset (g.qh lc gc) := fun x => T.filter fun v => g.inBlock p x v
 have hdisj : (S : Set g.Pt).PairwiseDisjoint slice := by
   intro x₁ _ x₂ _ hne
   dsimp only [Function.onFun]
   rw [Finset.disjoint_left]
   intro v hv₁ hv₂
   exact hne (g.qcr (Finset.mem_filter.mp hv₁).2 (Finset.mem_filter.mp hv₂).2)
 have hsub : S.biUnion slice ⊆ T := by
   intro v hv
   obtain ⟨x, _, hvx⟩ := Finset.mem_biUnion.mp hv
   exact (Finset.mem_filter.mp hvx).1
 have hcard_sum : ∑ x ∈ S, (slice x).card <= T.card := by
   rw [<- Finset.card_biUnion hdisj]
   exact Finset.card_le_card hsub
 have heach : ∀ x ∈ S, k0 * X * p0 / 4 <= ((slice x).card : ℝ) := by
   intro x hx
   have hxb : g.isBlock p x := by
     have hm := (Finset.mem_filter.mp hx).1
     simpa [qg.blocks] using hm
   have hmk := (Finset.mem_filter.mp hx).2
   rcases hmk with ⟨c, hc⟩ | ⟨c, hc⟩
   · let A := Finset.univ.filter fun i : Fin lc => qh.leaf x c i ∈ T
     let f : Fin lc -> g.qh lc gc := fun i => qh.leaf x c i
     have hfinj : Function.Injective f := fun i₁ i₂ h => by
       cases h; rfl
     have hAsub : A.image f ⊆ slice x := by
       intro v hv
       obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
       exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, ⟨hxb, rfl⟩⟩
     have hAle : A.card <= (slice x).card := by
       rw [<- Finset.card_image_of_injective A hfinj]
       exact Finset.card_le_card hAsub
     have hAleR : (A.card : ℝ) <= ((slice x).card : ℝ) := Nat.cast_le.mpr hAle
     nlinarith
   · let A := Finset.univ.filter fun i : Fin (gc c) =>
       qh.guard c (g.guardPt p x c) (g.binFin p x) i ∈ T
     let f : Fin (gc c) -> g.qh lc gc := fun i =>
       qh.guard c (g.guardPt p x c) (g.binFin p x) i
     have hfinj : Function.Injective f := fun i₁ i₂ h => by
       simp only [f, qh.guard.injEq] at h
       exact eq_of_heq h.2.2.2
     have hAsub : A.image f ⊆ slice x := by
       intro v hv
       obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
       exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, ⟨hxb, rfl⟩⟩
     have hAle : A.card <= (slice x).card := by
       rw [<- Finset.card_image_of_injective A hfinj]
       exact Finset.card_le_card hAsub
     have hAleR : (A.card : ℝ) <= ((slice x).card : ℝ) := Nat.cast_le.mpr hAle
     have hgcc := hgc c
     nlinarith
 have hsum_ge : (S.card : ℝ) * (k0 * X * p0 / 4) <= (T.card : ℝ) := by
   calc (S.card : ℝ) * (k0 * X * p0 / 4)
       = ∑ _x ∈ S, (k0 * X * p0 / 4) := by simp
     _ <= ∑ x ∈ S, ((slice x).card : ℝ) := Finset.sum_le_sum heach
     _ <= (T.card : ℝ) := by exact_mod_cast hcard_sum
 have hden : 0 < p0 * k0 := mul_pos hp0 hk0
 rw [le_div_iff₀ hden]
 have hXpos : 0 < X := hX
 nlinarith

theorem qgo (g : qg) {lc : ℕ} {gc : Fin g.b -> ℕ}
   (H : SimpleGraph (qi g.b lc gc))
   {k0 p0 qhit ξ X : ℝ} (hk0 : 0 < k0) (hp0 : 0 < p0) (hp1 : p0 <= 1)
   (hqhit0 : 0 <= qhit) (hX : 0 < X)
   (hlc : k0 * X <= (lc : ℝ)) (hgc : ∀ c, k0 * X <= (gc c : ℝ))
   (hqhit : 2 * qb p0 (Hits H) <= qhit)
   (htail : ∑ _c : Fin g.b, Real.exp (-((lc : ℝ) * p0) / 8) +
            ∑ c : Fin g.b, Real.exp (-((gc c : ℝ) * p0) / 8) <= 1 / 2)
   (ℓ : ℕ) (hℓ : 0 < ℓ)
   (hmark : 4 * ξ * (g.M : ℝ) / (p0 * k0) <= (g.qa : ℝ) / (8 * (ℓ : ℝ) ^ 3))
   (hunion : (2 : ℝ) ^ (Fintype.card (g.qh lc gc) + g.t * g.qa) *
       qhit ^ ⌈(g.t : ℝ) * (g.qa : ℝ) / (16 * (ℓ : ℝ) ^ 3)⌉₊ < 1) :
   ∃ π : Fin g.t -> g.Pt -> ql g.b lc gc,
     ∀ T : Finset (g.qh lc gc), (T.card : ℝ) <= ξ * (g.M : ℝ) * X ->
       (g.t : ℝ) / 2 <=
         ((Finset.univ.filter fun p : Fin g.t =>
           (((g.blocks p).filter fun x => qr H p x (π p x) T).card : ℝ) <=
             (g.qa : ℝ) / (4 * (ℓ : ℝ) ^ 3)).card : ℝ) := by
 let Ω := Fin g.t -> g.Pt -> ql g.b lc gc
 let μ := qd.uniform Ω
 let r_hit : ℕ := ⌈(g.t : ℝ) * (g.qa : ℝ) / (16 * (ℓ : ℝ) ^ 3)⌉₊
 let Fail : Finset (g.qh lc gc) -> Ω -> Prop := fun T π =>
   (T.card : ℝ) <= ξ * (g.M : ℝ) * X ∧
     ¬ ((g.t : ℝ) / 2 <=
       ((Finset.univ.filter fun p : Fin g.t =>
         (((g.blocks p).filter fun x => qr H p x (π p x) T).card : ℝ) <=
           (g.qa : ℝ) / (4 * (ℓ : ℝ) ^ 3)).card : ℝ))
 have hsingle : ∀ T : Finset (g.qh lc gc),
     μ.prob (Fail T) <= (2 : ℝ) ^ (g.t * g.qa) * qhit ^ r_hit := by
   intro T
   by_cases hT : (T.card : ℝ) <= ξ * (g.M : ℝ) * X
   · let allB : Finset (Fin g.t × g.Pt) :=
       Finset.univ.filter fun px => g.isBlock px.1 px.2
     have hallB_card : allB.card = g.t * g.qa := by
       have heq : allB = Finset.univ.biUnion (fun p : Fin g.t => (g.blocks p).image (Prod.mk p)) := by
         ext ⟨p, x⟩
         simp [allB, qg.blocks]
       rw [heq, Finset.card_biUnion]
       · calc ∑ p : Fin g.t, ((g.blocks p).image (Prod.mk p)).card
             = ∑ p : Fin g.t, (g.blocks p).card := by
               apply Finset.sum_congr rfl; intro p _
               exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
           _ = ∑ _p : Fin g.t, g.qa := by
               apply Finset.sum_congr rfl; intro p _; exact g.qby p
           _ = g.t * g.qa := by simp
       · intro p₁ _ p₂ _ hne
         dsimp only [Function.onFun]
         rw [Finset.disjoint_left]
         intro px h₁ h₂
         obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h₁
         obtain ⟨_, _, heq'⟩ := Finset.mem_image.mp h₂
         exact hne (Prod.mk.inj heq').1.symm
     let U : Finset (Fin g.t × g.Pt) := allB.filter fun px => ¬ q5 p0 T px.1 px.2
     have hU_le : U.card <= g.t * g.qa :=
       (Finset.card_filter_le _ _).trans hallB_card.le
     let eC : Ω ≃ (Fin g.t × g.Pt -> ql g.b lc gc) :=
       { toFun := fun π px => π px.1 px.2
         invFun := fun f p x => f (p, x)
         left_inv := fun _ => rfl
         right_inv := fun _ => rfl }
     have hfail_imp : ∀ π : Ω, Fail T π ->
         r_hit <= (U.filter fun px => qr H px.1 px.2 (eC π px) T).card := by
       intro π ⟨_, hnot⟩
       push Not at hnot
       let GoodP := Finset.univ.filter fun p : Fin g.t =>
         (((g.blocks p).filter fun x => qr H p x (π p x) T).card : ℝ) <=
           (g.qa : ℝ) / (4 * (ℓ : ℝ) ^ 3)
       let BadP := Finset.univ.filter fun p : Fin g.t =>
         (g.qa : ℝ) / (4 * (ℓ : ℝ) ^ 3) <
           (((g.blocks p).filter fun x => qr H p x (π p x) T).card : ℝ)
       have hBad_eq : BadP = Finset.univ.filter (fun p => p ∉ GoodP) := by
         ext p; simp [BadP, GoodP]
       have hadd : GoodP.card + BadP.card = g.t := by
         have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin g.t)))
           (p := fun p => p ∈ GoodP)
         rw [<- hBad_eq] at this
         simpa [GoodP] using this
       have hBad_gt : (g.t : ℝ) / 2 < (BadP.card : ℝ) := by
         have : (GoodP.card : ℝ) + (BadP.card : ℝ) = (g.t : ℝ) := by exact_mod_cast hadd
         linarith
       have hsubU : BadP.biUnion (fun p =>
           ((g.blocks p).filter fun x =>
             qr H p x (π p x) T ∧ ¬ q5 p0 T p x).image (Prod.mk p)) ⊆
           U.filter fun px => qr H px.1 px.2 (eC π px) T := by
         intro px hpx
         obtain ⟨p, _, hx⟩ := Finset.mem_biUnion.mp hpx
         obtain ⟨x, hx', rfl⟩ := Finset.mem_image.mp hx
         obtain ⟨hxb, hhit, hunm⟩ := Finset.mem_filter.mp hx'
         have hxb' : g.isBlock p x := by simpa [qg.blocks] using hxb
         exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
           ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxb'⟩, hunm⟩, hhit⟩
       have hcard_bi : (∑ p ∈ BadP,
           ((g.blocks p).filter fun x =>
             qr H p x (π p x) T ∧ ¬ q5 p0 T p x).card) <=
           (U.filter fun px => qr H px.1 px.2 (eC π px) T).card := by
         calc _ = ∑ p ∈ BadP, (((g.blocks p).filter fun x =>
                 qr H p x (π p x) T ∧ ¬ q5 p0 T p x).image (Prod.mk p)).card := by
               apply Finset.sum_congr rfl; intro p _
               exact (Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)).symm
           _ = (BadP.biUnion _).card := by
               rw [Finset.card_biUnion]
               intro p₁ _ p₂ _ hne
               dsimp only [Function.onFun]
               rw [Finset.disjoint_left]
               intro px h₁ h₂
               obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h₁
               obtain ⟨_, _, heq'⟩ := Finset.mem_image.mp h₂
               exact hne (Prod.mk.inj heq').1.symm
           _ <= _ := Finset.card_le_card hsubU
       have hp_each : ∀ p ∈ BadP, (g.qa : ℝ) / (8 * (ℓ : ℝ) ^ 3) <=
           (((g.blocks p).filter fun x =>
             qr H p x (π p x) T ∧ ¬ q5 p0 T p x).card : ℝ) := by
         intro p hp
         have hgt := (Finset.mem_filter.mp hp).2
         have hmk : (((g.blocks p).filter fun x => q5 p0 T p x).card : ℝ) <=
             (g.qa : ℝ) / (8 * (ℓ : ℝ) ^ 3) :=
           (qg0 hk0 hp0 hX hlc hgc hT p).trans hmark
         have hcov : ((g.blocks p).filter fun x => qr H p x (π p x) T) ⊆
             ((g.blocks p).filter fun x => q5 p0 T p x) ∪
             ((g.blocks p).filter fun x =>
               qr H p x (π p x) T ∧ ¬ q5 p0 T p x) := by
           intro x hx
           obtain ⟨hxb, hhit⟩ := Finset.mem_filter.mp hx
           by_cases hm : q5 p0 T p x
           · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxb, hm⟩)
           · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxb, hhit, hm⟩)
         have hcle : ((g.blocks p).filter fun x => qr H p x (π p x) T).card <=
             ((g.blocks p).filter fun x => q5 p0 T p x).card +
             ((g.blocks p).filter fun x =>
               qr H p x (π p x) T ∧ ¬ q5 p0 T p x).card :=
           (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
         have hcleR : (((g.blocks p).filter fun x => qr H p x (π p x) T).card : ℝ) <=
             (((g.blocks p).filter fun x => q5 p0 T p x).card : ℝ) +
             (((g.blocks p).filter fun x =>
               qr H p x (π p x) T ∧ ¬ q5 p0 T p x).card : ℝ) := by
           exact_mod_cast hcle
         have hℓpos : (0 : ℝ) < (ℓ : ℝ) ^ 3 := by positivity
         have : (g.qa : ℝ) / (4 * (ℓ : ℝ) ^ 3) - (g.qa : ℝ) / (8 * (ℓ : ℝ) ^ 3) =
             (g.qa : ℝ) / (8 * (ℓ : ℝ) ^ 3) := by ring
         linarith
       have htot : (g.t : ℝ) * (g.qa : ℝ) / (16 * (ℓ : ℝ) ^ 3) <=
           ((U.filter fun px => qr H px.1 px.2 (eC π px) T).card : ℝ) := by
         have ha_nn : 0 <= (g.qa : ℝ) / (8 * (ℓ : ℝ) ^ 3) := by positivity
         have hsumR : (BadP.card : ℝ) * ((g.qa : ℝ) / (8 * (ℓ : ℝ) ^ 3)) <=
             ∑ p ∈ BadP, (((g.blocks p).filter fun x =>
               qr H p x (π p x) T ∧ ¬ q5 p0 T p x).card : ℝ) := by
           calc _ = ∑ _p ∈ BadP, ((g.qa : ℝ) / (8 * (ℓ : ℝ) ^ 3)) := by simp
             _ <= _ := Finset.sum_le_sum hp_each
         have hcard_biR : (∑ p ∈ BadP, (((g.blocks p).filter fun x =>
               qr H p x (π p x) T ∧ ¬ q5 p0 T p x).card : ℝ)) <=
             ((U.filter fun px => qr H px.1 px.2 (eC π px) T).card : ℝ) := by
           exact_mod_cast hcard_bi
         have hmul : (g.t : ℝ) * (g.qa : ℝ) / (16 * (ℓ : ℝ) ^ 3) =
             ((g.t : ℝ) / 2) * ((g.qa : ℝ) / (8 * (ℓ : ℝ) ^ 3)) := by ring
         nlinarith
       exact Nat.ceil_le.mpr htot
     have hpx_prob : ∀ px ∈ U,
         (qd.uniform (ql g.b lc gc)).prob
           (fun σ => qr H px.1 px.2 σ T) <= qhit := by
       rintro ⟨p, x⟩ hpx
       have hunm := (Finset.mem_filter.mp hpx).2
       simp only [q5, not_or, not_exists, not_le] at hunm
       let Lp : Fin g.b -> Finset (Fin lc) :=
         fun c => Finset.univ.filter fun i => qh.leaf x c i ∈ T
       let Gp : ∀ c : Fin g.b, Finset (Fin (gc c)) :=
         fun c => Finset.univ.filter fun i =>
           qh.guard c (g.guardPt p x c) (g.binFin p x) i ∈ T
       have hev : (fun σ : ql g.b lc gc => qr H p x σ T) =
           (fun σ => Hits H (qaa σ Lp Gp)) := by
         funext σ
         simp only [qr, qe3, qcd, Lp, Gp]
       rw [hev]
       have hL' : ∀ c, ((Lp c).card : ℝ) < (lc : ℝ) * p0 / 2 := by
         intro c
         have h1 := hunm.1 c
         have h2 : 0 < (lc : ℝ) * p0 := mul_pos (lt_of_lt_of_le (mul_pos hk0 hX) hlc) hp0
         linarith
       have hG' : ∀ c, ((Gp c).card : ℝ) < (gc c : ℝ) * p0 / 2 := by
         intro c
         have h1 := hunm.2 c
         have h2 : 0 < (gc c : ℝ) * p0 := mul_pos (lt_of_lt_of_le (mul_pos hk0 hX) (hgc c)) hp0
         linarith
       exact (qds H hp0.le hp1 Lp Gp hL' hG' htail).trans hqhit
     calc μ.prob (Fail T)
         <= μ.prob (fun π => r_hit <= (U.filter fun px =>
             qr H px.1 px.2 (eC π px) T).card) := μ.q4 hfail_imp
       _ = (qd.uniform (Fin g.t × g.Pt -> ql g.b lc gc)).prob
             (fun f => r_hit <= (U.filter fun px => qr H px.1 px.2 (f px) T).card) :=
           qbg eC
             (fun f => r_hit <= (U.filter fun px => qr H px.1 px.2 (f px) T).card)
       _ = (qd.pi (fun _ : Fin g.t × g.Pt => qd.uniform (ql g.b lc gc))).prob
             (fun f => r_hit <= (U.filter fun px => qr H px.1 px.2 (f px) T).card) :=
           (qfe _).symm
       _ <= (2 : ℝ) ^ U.card * qhit ^ r_hit :=
           qci _ U (fun px σ => qr H px.1 px.2 σ T)
             r_hit hqhit0 hpx_prob
       _ <= (2 : ℝ) ^ (g.t * g.qa) * qhit ^ r_hit := by
           apply mul_le_mul_of_nonneg_right _ (pow_nonneg hqhit0 _)
           exact pow_le_pow_right₀ (by norm_num) hU_le
   · have hempty : μ.prob (Fail T) = 0 := le_antisymm
       (calc μ.prob (Fail T) <= μ.prob (fun _ => False) := μ.q4 (fun _ h => hT h.1)
         _ = 0 := by simp [qd.prob])
       (μ.qbf _)
     rw [hempty]
     positivity
 have htot_lt : μ.prob (fun π => ∃ T : Finset (g.qh lc gc), Fail T π) < 1 := by
   calc μ.prob (fun π => ∃ T : Finset (g.qh lc gc), Fail T π)
       <= ∑ T : Finset (g.qh lc gc), μ.prob (Fail T) := qaf μ _
     _ <= ∑ _T : Finset (g.qh lc gc), (2 : ℝ) ^ (g.t * g.qa) * qhit ^ r_hit :=
         Finset.sum_le_sum fun T _ => hsingle T
     _ = (2 : ℝ) ^ Fintype.card (g.qh lc gc) *
           ((2 : ℝ) ^ (g.t * g.qa) * qhit ^ r_hit) := by
         simp [Fintype.card_finset]
     _ = (2 : ℝ) ^ (Fintype.card (g.qh lc gc) + g.t * g.qa) * qhit ^ r_hit := by
         rw [pow_add, mul_assoc]
     _ < 1 := hunion
 obtain ⟨π, hπ⟩ := qa9 μ htot_lt
 refine ⟨π, fun T hT => ?_⟩
 by_contra hbad
 exact hπ ⟨T, hT, hbad⟩

private theorem qek {z : ℝ} (hz : 0 <= z) (k : ℕ) :
   z ^ k <= (Nat.factorial k : ℝ) * Real.exp z := by
 have h := Real.pow_div_factorial_le_exp z hz k
 have hf : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
 exact (div_le_iff₀ hf).mp h |>.trans_eq (mul_comm _ _)

private theorem qfd (C : ℝ) (_hC : 0 <= C) :
   ∀ z : ℝ, max 1 (240 * C + 1) <= z -> C * z ^ 4 <= Real.exp z / 2 := by
 intro z hz
 have hz1 : 1 <= z := le_trans (le_max_left _ _) hz
 have hzC : 240 * C + 1 <= z := le_trans (le_max_right _ _) hz
 have h5 := qek (by linarith : 0 <= z) 5
 have hfac : (Nat.factorial 5 : ℝ) = 120 := by norm_num [Nat.factorial]
 rw [hfac] at h5
 have hz4 : 0 <= z ^ 4 := by positivity
 have hstep : z ^ 5 = z * z ^ 4 := by ring
 nlinarith

private theorem qba :
   ∀ z : ℝ, 24 <= z -> z ^ 2 <= Real.exp z / 4 := by
 intro z hz
 have h3 := qek (by linarith : 0 <= z) 3
 have hfac : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
 rw [hfac] at h3
 have hz2 : 0 <= z ^ 2 := by positivity
 have hstep : z ^ 3 = z * z ^ 2 := by ring
 nlinarith

structure qim (b n : ℕ) where
 g : qg
 X : ℝ
 v : ℝ
 ℓ : ℕ
 r : ℕ
 d0 : ℕ
 q : ℕ
 hb_eq : g.b = b
 hℓ_eq : ℓ = Nat.sqrt b
 hℓ_ge : 2 <= ℓ
 hℓ_sq : ℓ ^ 2 <= b
 ht_pos : 0 < g.t
 hX_eq : X = (1 - 1 / (b : ℝ)) * (n : ℝ) / ((b : ℝ) * (g.M : ℝ))
 hv_eq : v = Real.log (Real.log X)
 hr_eq : r = g.qa / ℓ
 hd0_eq : d0 = r / ℓ ^ 2
 hq_eq : q = ⌊(g.M : ℝ) * X / ((b : ℝ) ^ 2 * (ℓ : ℝ) * (g.t : ℝ) * (ℓ : ℝ) ^ r)⌋₊
 hX_pos : 0 < X
 hv_pos : 0 < v
 ha_ge_half : (g.M : ℝ) / 2 <= (g.qa : ℝ)
 ha_ge_frac : (1 - 4 / (b : ℝ)) * (g.M : ℝ) <= (g.qa : ℝ)
 ha_le_M : g.qa <= g.M
 ha_large : 16 * b * ℓ ^ 3 <= g.qa
 hr_mul_le : r * ℓ <= g.qa
 hd0_mul_le : d0 * ℓ ^ 2 <= r
 hd0_ge_hit : (g.qa : ℝ) / (4 * (ℓ : ℝ) ^ 3) <= (d0 : ℝ)
 hq_pos : 0 < q
 hq_lower : (g.M : ℝ) * X / 2 <= (b : ℝ) ^ 2 * (ℓ : ℝ) * (g.t : ℝ) * (ℓ : ℝ) ^ r * (q : ℝ)
 hq_upper : (b : ℝ) ^ 2 * (ℓ : ℝ) * (g.t : ℝ) * (ℓ : ℝ) ^ r * (q : ℝ) <= (g.M : ℝ) * X

theorem qir :
   ∀ᶠ b : ℕ in atTop,
     1000 <= b ∧
     ∀ (k0 p0 η X0 : ℝ), 0 < k0 -> 0 < p0 -> p0 < 1 -> 0 < η ->
       let ℓ := Nat.sqrt b
       let ξ := min (p0 * k0 / (64 * (ℓ : ℝ) ^ 3)) (1 / (8 * (b : ℝ) ^ 2 * (ℓ : ℝ)))
       0 < ξ ∧
       ∀ᶠ n : ℕ in atTop, ∃ sc : qim b n,
         X0 <= sc.X ∧
         16 <= sc.X ∧
         2 * (b : ℝ) * Real.exp (-(k0 * sc.X * p0) / 8) <= 1 / 2 ∧
         4 * ξ * (sc.g.M : ℝ) / (p0 * k0) <= (sc.g.qa : ℝ) / (8 * (ℓ : ℝ) ^ 3) ∧
         (∀ V : ℕ, (V : ℝ) <= (1 + 66 / (b : ℝ) ^ 2) * (b : ℝ) * (sc.g.M : ℝ) * sc.X ->
           (2 : ℝ) ^ (V + sc.g.t * sc.g.qa) *
             (2 * Real.exp (-η * sc.X / sc.v ^ 36)) ^
               ⌈(sc.g.t : ℝ) * (sc.g.qa : ℝ) / (16 * (ℓ : ℝ) ^ 3)⌉₊ < 1) := by
 filter_upwards [qg.qg2, eventually_ge_atTop (1000 : ℕ)] with b hG01 hb
 refine ⟨hb, ?_⟩
 intro k0 p0 η X0 hk0 hp0 hp1 hη
 dsimp only
 set ℓ : ℕ := Nat.sqrt b with hℓ_def
 have hℓ_ge : 2 <= ℓ := by
   rw [hℓ_def]
   exact (Nat.le_sqrt).mpr (by omega)
 have hℓ_sq : ℓ ^ 2 <= b := by
   rw [hℓ_def, sq]; exact Nat.sqrt_le b
 have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
 have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
 set ξ : ℝ := min (p0 * k0 / (64 * (ℓ : ℝ) ^ 3)) (1 / (8 * (b : ℝ) ^ 2 * (ℓ : ℝ))) with hξ_def
 have hξ_pos : 0 < ξ := by
   apply lt_min <;> positivity
 refine ⟨hξ_pos, ?_⟩
 rw [Filter.eventually_atTop] at hG01
 obtain ⟨Z_g01, hZ_g01⟩ := hG01
 let K_t : ℝ := (2 * (b : ℝ) + 1) * (64 * (ℓ : ℝ) ^ 3) / η + 4 / η + 16
 obtain ⟨Z0, hZ0_g01, hZ0_100, hZ0_pow4, hZ0_kt, hZ0_logX, hZ0_b⟩ :
     ∃ Z0 : ℝ,
       Z_g01 <= Z0 ∧ 100 <= Z0 ∧
       max 1 (240 * (4 * (b : ℝ) ^ 14) + 1) <= Z0 ∧
       37 + K_t <= Z0 ∧
       Real.log (max 16 (max X0 (32 * (b : ℝ) / (k0 * p0) + 16))) <= Z0 ∧
       4 * (b : ℝ) + 100 <= Z0 := by
   refine ⟨Z_g01 ⊔ 100 ⊔ max 1 (240 * (4 * (b : ℝ) ^ 14) + 1) ⊔ (37 + K_t) ⊔
     Real.log (max 16 (max X0 (32 * (b : ℝ) / (k0 * p0) + 16))) ⊔ (4 * (b : ℝ) + 100),
     ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp
 let N0 : ℕ := ⌈Real.exp (Real.exp (Real.exp Z0))⌉₊ + 1
 rw [Filter.eventually_atTop]
 refine ⟨N0, fun n hn => ?_⟩
 have hnR : Real.exp (Real.exp (Real.exp Z0)) <= (n : ℝ) := by
   have : (⌈Real.exp (Real.exp (Real.exp Z0))⌉₊ : ℝ) <= (n : ℝ) := by exact_mod_cast (by omega : _ <= n)
   exact (Nat.le_ceil _).trans this
 set z : ℝ := Real.log (Real.log (Real.log (n : ℝ))) with hz_def
 have hlogn_ge : Real.exp (Real.exp Z0) <= Real.log (n : ℝ) := by
   rw [<- Real.log_exp (Real.exp (Real.exp Z0))]
   exact Real.log_le_log (Real.exp_pos _) hnR
 have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hlogn_ge
 have hlln_ge : Real.exp Z0 <= Real.log (Real.log (n : ℝ)) := by
   rw [<- Real.log_exp (Real.exp Z0)]
   exact Real.log_le_log (Real.exp_pos _) hlogn_ge
 have hlln_pos : 0 < Real.log (Real.log (n : ℝ)) := lt_of_lt_of_le (Real.exp_pos _) hlln_ge
 have hz_ge : Z0 <= z := by
   rw [hz_def, <- Real.log_exp Z0]
   exact Real.log_le_log (Real.exp_pos _) hlln_ge
 have hz_100 : 100 <= z := hZ0_100.trans hz_ge
 have hz_g01 : Z_g01 <= z := hZ0_g01.trans hz_ge
 have hz_exp : Real.log (Real.log (n : ℝ)) = Real.exp z := (Real.exp_log hlln_pos).symm
 have hln_exp : Real.log (n : ℝ) = Real.exp (Real.exp z) := by
   rw [<- hz_exp, Real.exp_log hlogn_pos]
 obtain ⟨g, hgb, hgL, hgf, hgd, hgt, hgt_pos⟩ := hZ_g01 z hz_g01
 set X : ℝ := (1 - 1 / (b : ℝ)) * (n : ℝ) / ((b : ℝ) * (g.M : ℝ)) with hX_def
 set v : ℝ := Real.log (Real.log X) with hv_def
 have hM_pos : (0 : ℝ) < (g.M : ℝ) := Nat.cast_pos.mpr g.M_pos
 have hb_ge1000 : (1000 : ℝ) <= (b : ℝ) := by exact_mod_cast hb
 have h1mb : (1 / 2 : ℝ) <= 1 - 1 / (b : ℝ) := by
   rw [le_sub_iff_add_le]
   have : 1 / (b : ℝ) <= 1 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
   linarith

 have hf_le : (g.f : ℝ) <= 2 * (b : ℝ) ^ 4 * z ^ 2 := by
   rw [hgf]
   have h1a : (1 : ℝ) <= (b : ℝ) ^ 4 := one_le_pow₀ (by linarith only [hb_ge1000])
   have h1b : (1 : ℝ) <= z ^ 2 := one_le_pow₀ (by linarith only [hz_100])
   have h1 : 1 <= (b : ℝ) ^ 4 * z ^ 2 := one_le_mul_of_one_le_of_one_le h1a h1b
   linarith only [h1, (Nat.ceil_lt_add_one (by linarith only [h1] : 0 <= (b : ℝ) ^ 4 * z ^ 2)).le]
 have hL_R : (g.L : ℝ) = (b : ℝ) ^ 2 := by rw [hgL]; push_cast; ring
 have hQ_le : (g.Q : ℝ) <= 2 * (b : ℝ) ^ 6 * z ^ 2 := by
   have hQ : (g.Q : ℝ) = (g.L : ℝ) * (g.f : ℝ) := by simp [qg.Q]
   rw [hQ, hL_R]
   exact (mul_le_mul_of_nonneg_left hf_le (by positivity)).trans_eq (by ring)
 have hd_le : (g.d : ℝ) <= 2 * (b : ℝ) ^ 8 * z ^ 2 := by
   have hd : (g.d : ℝ) = (g.L : ℝ) ^ 2 * (g.f : ℝ) := by rw [hgd]; push_cast; ring
   rw [hd, hL_R]
   exact (mul_le_mul_of_nonneg_left hf_le (by positivity)).trans_eq (by ring)
 have hlogM_le : Real.log (g.M : ℝ) <= Real.exp z / 2 := by
   have hMeq : (g.M : ℝ) = (g.Q : ℝ) ^ g.d := by simp [qg.M]
   rw [hMeq, Real.log_pow]
   have hlogQ : Real.log (g.Q : ℝ) <= (g.Q : ℝ) :=
     (Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr g.Q_pos)).trans (by linarith)
   have hprod : (g.d : ℝ) * Real.log (g.Q : ℝ) <= 4 * (b : ℝ) ^ 14 * z ^ 4 := by
     have hd_nn : 0 <= (g.d : ℝ) := Nat.cast_nonneg _
     have hQ_pos : 0 < (g.Q : ℝ) := Nat.cast_pos.mpr g.Q_pos
     have h1 : (g.d : ℝ) * Real.log (g.Q : ℝ) <= (g.d : ℝ) * (2 * (b : ℝ) ^ 6 * z ^ 2) :=
       mul_le_mul_of_nonneg_left (hlogQ.trans hQ_le) hd_nn
     have h2 : (g.d : ℝ) * (2 * (b : ℝ) ^ 6 * z ^ 2) <=
         (2 * (b : ℝ) ^ 8 * z ^ 2) * (2 * (b : ℝ) ^ 6 * z ^ 2) :=
       mul_le_mul_of_nonneg_right hd_le (by positivity)
     linarith
   refine hprod.trans (qfd (4 * (b : ℝ) ^ 14) (by positivity) z ?_)
   exact hZ0_pow4.trans hz_ge

 have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hnR
 have hX_pos : 0 < X := by
   rw [hX_def]; positivity
 have hexp_z_ge : 100 <= Real.exp z := by linarith only [hz_100, Real.add_one_le_exp z]
 have hexp_z_gt : 4 * (b : ℝ) + 100 <= Real.exp z := by
   have hzb : 4 * (b : ℝ) + 100 <= z := hZ0_b.trans hz_ge
   linarith only [hzb, Real.add_one_le_exp z]
 have hlogX_ge : Real.exp (Real.exp z) / 2 <= Real.log X := by
   have hXeq' : Real.log X = Real.log (1 - 1 / (b : ℝ)) + Real.log (n : ℝ) -
       Real.log (b : ℝ) - Real.log (g.M : ℝ) := by
     rw [hX_def, Real.log_div (by positivity) (by positivity),
       Real.log_mul (by linarith) hn_pos.ne', Real.log_mul hb_pos.ne' hM_pos.ne']
     ring
   rw [hXeq', hln_exp]
   have hlog_half : -(1 : ℝ) <= Real.log (1 - 1 / (b : ℝ)) := by
     have : Real.exp (-1) <= (1 / 2 : ℝ) := by
       rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
       linarith [Real.exp_one_gt_d9]
     rw [<- Real.log_exp (-1)]
     exact Real.log_le_log (Real.exp_pos _) (this.trans h1mb)
   have hlogb : Real.log (b : ℝ) <= (b : ℝ) :=
     (Real.log_le_sub_one_of_pos hb_pos).trans (by linarith)
   have hu_sq := qba (Real.exp z) (by linarith only [hexp_z_ge])
   have hez_le : Real.exp z <= (Real.exp z) ^ 2 / 4 := by nlinarith only [hexp_z_ge]
   linarith only [hlog_half, hlogb, hlogM_le, hu_sq, hez_le, hexp_z_gt, hexp_z_ge]

 have hlogX_ge_z : Real.exp z <= Real.log X := by
   have hu_sq := qba (Real.exp z) (by linarith only [hexp_z_ge])
   nlinarith only [hlogX_ge, hu_sq, hexp_z_ge]
 have hX_big_log : Real.log (max 16 (max X0 (32 * (b : ℝ) / (k0 * p0) + 16))) <= Real.log X := by
   have hz_log : Real.log (max 16 (max X0 (32 * (b : ℝ) / (k0 * p0) + 16))) <= z := hZ0_logX.trans hz_ge
   linarith only [hz_log, hlogX_ge_z, Real.add_one_le_exp z]
 have hX_big : max 16 (max X0 (32 * (b : ℝ) / (k0 * p0) + 16)) <= X := by
   have hpos : 0 < max 16 (max X0 (32 * (b : ℝ) / (k0 * p0) + 16)) := by positivity
   rw [<- Real.exp_log hpos, <- Real.exp_log hX_pos]
   exact Real.exp_le_exp.mpr hX_big_log
 have hX_16 : 16 <= X := (le_max_left _ _).trans hX_big
 have hX_X0 : X0 <= X := (le_max_left _ _).trans ((le_max_right _ _).trans hX_big)
 have hX_tail_req : 32 * (b : ℝ) / (k0 * p0) + 16 <= X :=
   (le_max_right _ _).trans ((le_max_right _ _).trans hX_big)

 have hX_le_n : X <= (n : ℝ) := by
   rw [hX_def]
   have hinv_nn : (0 : ℝ) <= 1 / (b : ℝ) := by positivity
   have h1 : (1 - 1 / (b : ℝ)) * (n : ℝ) <= (n : ℝ) := by nlinarith only [hinv_nn, hn_pos]
   have hM1 : (1 : ℝ) <= (g.M : ℝ) := by exact_mod_cast g.M_pos
   have h2 : (1 : ℝ) <= (b : ℝ) * (g.M : ℝ) := by nlinarith only [hb_ge1000, hM1]
   exact (div_le_iff₀ (mul_pos hb_pos hM_pos)).mpr (by nlinarith only [h1, h2, hn_pos])
 have hlogX_gt1 : 1 < Real.log X := by linarith only [hlogX_ge_z, hexp_z_ge]
 have hlogX_pos : 0 < Real.log X := by linarith only [hlogX_gt1]
 have hv_pos : 0 < v := Real.log_pos hlogX_gt1
 have hv_le : v <= Real.exp z := by
   rw [hv_def, <- hz_exp]
   exact Real.log_le_log hlogX_pos (Real.log_le_log hX_pos hX_le_n)

 let p0_fin : Fin g.t := ⟨0, hgt_pos⟩
 have ha_ge_frac : (1 - 4 / (b : ℝ)) * (g.M : ℝ) <= (g.qa : ℝ) := by
   have h := g.qee p0_fin
   rw [g.qby p0_fin, hgb] at h
   exact h
 have ha_ge_half : (g.M : ℝ) / 2 <= (g.qa : ℝ) := by
   have h4b : 4 / (b : ℝ) <= 1 / 2 :=
     (div_le_div_iff₀ hb_pos (by norm_num)).mpr (by linarith only [hb_ge1000])
   have hfac : (1 / 2 : ℝ) * (g.M : ℝ) <= (1 - 4 / (b : ℝ)) * (g.M : ℝ) :=
     mul_le_mul_of_nonneg_right (by linarith only [h4b]) hM_pos.le
   linarith only [hfac, ha_ge_frac]
 have ha_le_M : g.qa <= g.M := by
   rw [<- g.qby p0_fin]
   exact (Finset.card_le_univ _).trans_eq g.card_Pt
 have ha_large : 16 * b * ℓ ^ 3 <= g.qa := by
   have hℓ_le_b : ℓ <= b := by rw [hℓ_def]; exact Nat.sqrt_le_self b
   have hM_ge_f : ⌈(b : ℝ) ^ 4 * z ^ 2⌉₊ <= g.M := by
     rw [<- hgf]
     have h1' : g.f <= g.Q := Nat.le_mul_of_pos_left g.f g.L_pos
     have h2' : 1 <= g.d := by rw [hgd]; exact Nat.mul_pos (pow_pos g.L_pos 2) g.hf
     exact h1'.trans (Nat.le_self_pow (by omega) g.Q)
   have hf_ge : 32 * (b : ℝ) ^ 4 <= (g.M : ℝ) := by
     have hz2 : (32 : ℝ) <= z ^ 2 := by nlinarith only [hz_100]
     have h' : (32 : ℝ) * (b : ℝ) ^ 4 <= (b : ℝ) ^ 4 * z ^ 2 :=
       (mul_le_mul_of_nonneg_left hz2 (by positivity)).trans_eq' (by ring)
     have h'' : (b : ℝ) ^ 4 * z ^ 2 <= (⌈(b : ℝ) ^ 4 * z ^ 2⌉₊ : ℝ) := Nat.le_ceil _
     have h''' : (⌈(b : ℝ) ^ 4 * z ^ 2⌉₊ : ℝ) <= (g.M : ℝ) := by exact_mod_cast hM_ge_f
     linarith only [h', h'', h''']
   have hℓ3_le : (ℓ : ℝ) ^ 3 <= (b : ℝ) ^ 3 :=
     pow_le_pow_left₀ hℓ_pos.le (by exact_mod_cast hℓ_le_b) 3
   have h16 : (16 * (b : ℝ) * (ℓ : ℝ) ^ 3) <= 16 * (b : ℝ) ^ 4 :=
     (mul_le_mul_of_nonneg_left hℓ3_le (by positivity)).trans_eq (by ring)
   have h16R : ((16 * b * ℓ ^ 3 : ℕ) : ℝ) <= (g.qa : ℝ) := by
     push_cast; linarith only [h16, hf_ge, ha_ge_half]
   exact_mod_cast h16R
 set r : ℕ := g.qa / ℓ
 set d0 : ℕ := r / ℓ ^ 2
 have hr_mul_le : r * ℓ <= g.qa := Nat.div_mul_le_self _ _
 have hd0_mul_le : d0 * ℓ ^ 2 <= r := Nat.div_mul_le_self _ _
 have hd0_eq' : d0 = g.qa / ℓ ^ 3 := by
   rw [show d0 = (g.qa / ℓ) / ℓ ^ 2 from rfl, Nat.div_div_eq_div_mul, <- pow_succ']
 have hd0_ge_hit : (g.qa : ℝ) / (4 * (ℓ : ℝ) ^ 3) <= (d0 : ℝ) := by
   rw [hd0_eq']
   have hℓ3_pos : 0 < ℓ ^ 3 := by positivity
   have hdiv := Nat.div_add_mod g.qa (ℓ ^ 3)
   have hmod := Nat.mod_lt g.qa hℓ3_pos
   have h1 : g.qa <= ℓ ^ 3 * (g.qa / ℓ ^ 3) + ℓ ^ 3 := by omega
   have h1R : (g.qa : ℝ) <= (ℓ : ℝ) ^ 3 * ((g.qa / ℓ ^ 3 : ℕ) : ℝ) + (ℓ : ℝ) ^ 3 := by
     exact_mod_cast h1
   have ha4 : 4 * ℓ ^ 3 <= g.qa := le_trans (Nat.mul_le_mul_right _ (by omega : 4 <= 16 * b)) ha_large
   have ha4R : 4 * (ℓ : ℝ) ^ 3 <= (g.qa : ℝ) := by exact_mod_cast ha4
   rw [div_le_iff₀ (by positivity)]
   linarith only [h1R, ha4R]

 have ht_ge : Real.exp (z ^ 2) <= (g.t : ℝ) := by rw [hgt]; exact Nat.le_ceil _
 have ht_le : (g.t : ℝ) <= 2 * Real.exp (z ^ 2) := by
   rw [hgt]
   have he1 : (1 : ℝ) <= Real.exp (z ^ 2) := Real.one_le_exp (by positivity)
   linarith only [he1, (Nat.ceil_lt_add_one (Real.exp_pos (z ^ 2)).le).le]

 have hr_le_M : r <= g.M := (Nat.div_le_self _ _).trans ha_le_M
 have hℓ_le_b : (ℓ : ℝ) <= (b : ℝ) := by
   exact_mod_cast (show ℓ <= b by rw [hℓ_def]; exact Nat.sqrt_le_self b)
 have hword_den_le : (b : ℝ) ^ 2 * (ℓ : ℝ) * (g.t : ℝ) * (ℓ : ℝ) ^ r <= (g.M : ℝ) * X / 2 := by
   have hM1 : (1 : ℝ) <= (g.M : ℝ) := by exact_mod_cast g.M_pos
   suffices hs : 2 * (b : ℝ) ^ 2 * (ℓ : ℝ) * (g.t : ℝ) * (ℓ : ℝ) ^ r <= X by
     nlinarith only [hs, hM1, hX_pos]
   have hpos_lhs : 0 < 2 * (b : ℝ) ^ 2 * (ℓ : ℝ) * (g.t : ℝ) * (ℓ : ℝ) ^ r := by
     have : (0 : ℝ) < (g.t : ℝ) := Nat.cast_pos.mpr hgt_pos
     positivity
   rw [<- Real.exp_log hpos_lhs, <- Real.exp_log hX_pos]
   apply Real.exp_le_exp.mpr
   have hlog_lhs : Real.log (2 * (b : ℝ) ^ 2 * (ℓ : ℝ) * (g.t : ℝ) * (ℓ : ℝ) ^ r) <=
       Real.log (4 * (b : ℝ) ^ 3) + z ^ 2 + (g.M : ℝ) * (b : ℝ) := by
     have ht_posR : (0 : ℝ) < (g.t : ℝ) := Nat.cast_pos.mpr hgt_pos
     rw [Real.log_mul (by positivity) (by positivity),
       Real.log_mul (by positivity) ht_posR.ne', Real.log_pow]
     have h1 : Real.log (2 * (b : ℝ) ^ 2 * (ℓ : ℝ)) + Real.log (g.t : ℝ) <=
         Real.log (4 * (b : ℝ) ^ 3) + z ^ 2 := by
       have h1a : 2 * (b : ℝ) ^ 2 * (ℓ : ℝ) * (g.t : ℝ) <=
           (4 * (b : ℝ) ^ 3) * Real.exp (z ^ 2) := by
         have hb2ℓ : (b : ℝ) ^ 2 * (ℓ : ℝ) <= (b : ℝ) ^ 3 :=
           (mul_le_mul_of_nonneg_left hℓ_le_b (by positivity)).trans_eq (by ring)
         have hp : 2 * ((b : ℝ) ^ 2 * (ℓ : ℝ)) * (g.t : ℝ) <=
             (2 * (b : ℝ) ^ 3) * (2 * Real.exp (z ^ 2)) :=
           mul_le_mul (by linarith only [hb2ℓ]) ht_le ht_posR.le (by positivity)
         linarith only [hp]
       rw [<- Real.log_mul (by positivity) ht_posR.ne',
         <- Real.log_exp (z ^ 2), <- Real.log_mul (by positivity) (Real.exp_pos _).ne']
       exact Real.log_le_log (by positivity) h1a
     have h2 : (r : ℝ) * Real.log (ℓ : ℝ) <= (g.M : ℝ) * (b : ℝ) := by
       have hrR : (r : ℝ) <= (g.M : ℝ) := Nat.cast_le.mpr hr_le_M
       have hlℓ : Real.log (ℓ : ℝ) <= (b : ℝ) :=
         (Real.log_le_sub_one_of_pos hℓ_pos).trans (by linarith only [hℓ_le_b])
       have hlℓ_nn : 0 <= Real.log (ℓ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 <= ℓ))
       exact mul_le_mul hrR hlℓ hlℓ_nn hM_pos.le
     linarith only [h1, h2]
   have hM_exp : (g.M : ℝ) <= Real.exp (Real.exp z / 2) := by
     rw [<- Real.exp_log hM_pos]
     exact Real.exp_le_exp.mpr hlogM_le
   set u : ℝ := Real.exp z / 2
   have hu_ge : 2 * (b : ℝ) + 50 <= u := by simp only [u]; linarith only [hexp_z_gt]
   have heu_ge : 4 * (b : ℝ) <= Real.exp u := by
     have h2 := qek (by linarith only [hu_ge, hb_ge1000] : 0 <= u) 2
     have hfac : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
     rw [hfac] at h2
     nlinarith only [hu_ge, hb_ge1000, h2]
   have hMb_le : (g.M : ℝ) * (b : ℝ) <= Real.exp (Real.exp z) / 4 := by
     have hsq : Real.exp (Real.exp z) = Real.exp u * Real.exp u := by
       rw [<- Real.exp_add]; congr 1; simp only [u]; ring
     have hpr : (g.M : ℝ) * (4 * (b : ℝ)) <= Real.exp u * Real.exp u :=
       mul_le_mul hM_exp heu_ge (by positivity) (Real.exp_pos _).le
     linarith only [hsq, hpr]
   have hfirst_le : Real.log (4 * (b : ℝ) ^ 3) + z ^ 2 <= Real.exp (Real.exp z) / 4 := by
     have hlb3 : Real.log (4 * (b : ℝ) ^ 3) <= 4 * (b : ℝ) := by
       rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
       push_cast
       have hl4 : Real.log 4 <= 4 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
       have hlb : Real.log (b : ℝ) <= (b : ℝ) := (Real.log_le_sub_one_of_pos hb_pos).trans (by linarith only [hb_ge1000])
       linarith only [hl4, hlb, hb_ge1000]
     have hz2 : z ^ 2 <= Real.exp z / 4 := qba z (by linarith only [hz_100])
     have hez2 : Real.exp z <= Real.exp (Real.exp z) / 8 := by
       have hsq := qba (Real.exp z) (by linarith only [hexp_z_ge])
       nlinarith only [hsq, hexp_z_ge]
     linarith only [hlb3, hz2, hez2, hexp_z_gt]
   linarith only [hlog_lhs, hMb_le, hfirst_le, hlogX_ge]
 set q : ℕ := ⌊(g.M : ℝ) * X / ((b : ℝ) ^ 2 * (ℓ : ℝ) * (g.t : ℝ) * (ℓ : ℝ) ^ r)⌋₊
 set D_w : ℝ := (b : ℝ) ^ 2 * (ℓ : ℝ) * (g.t : ℝ) * (ℓ : ℝ) ^ r
 have hDw_pos : 0 < D_w := by
   have : (0 : ℝ) < (g.t : ℝ) := Nat.cast_pos.mpr hgt_pos
   positivity
 have hrat_ge : (2 : ℝ) <= (g.M : ℝ) * X / D_w := by
   rw [le_div_iff₀ hDw_pos]; linarith only [hword_den_le]
 have hq_pos : 0 < q := Nat.floor_pos.mpr (by linarith only [hrat_ge])
 have hq_lower : (g.M : ℝ) * X / 2 <= D_w * (q : ℝ) := by
   have hfl : (g.M : ℝ) * X / D_w - 1 < (q : ℝ) := Nat.sub_one_lt_floor _
   have hq_half : (g.M : ℝ) * X / D_w / 2 <= (q : ℝ) := by linarith only [hfl, hrat_ge]
   have := mul_le_mul_of_nonneg_left hq_half hDw_pos.le
   rw [show D_w * ((g.M : ℝ) * X / D_w / 2) = (g.M : ℝ) * X / 2 by field_simp] at this
   exact this
 have hq_upper : D_w * (q : ℝ) <= (g.M : ℝ) * X := by
   have hfl : (q : ℝ) <= (g.M : ℝ) * X / D_w := Nat.floor_le (by positivity)
   exact (le_div_iff₀' hDw_pos).mp hfl
 refine ⟨⟨g, X, v, ℓ, r, d0, q, hgb, hℓ_def, hℓ_ge, hℓ_sq, hgt_pos, hX_def, hv_def,
   rfl, rfl, rfl, hX_pos, hv_pos, ha_ge_half, ha_ge_frac, ha_le_M, ha_large, hr_mul_le,
   hd0_mul_le, hd0_ge_hit, hq_pos, hq_lower, hq_upper⟩, hX_X0, hX_16, ?_, ?_, ?_⟩
 · 
   have hkp : 0 < k0 * p0 := mul_pos hk0 hp0
   have hexp_ge : 4 * (b : ℝ) <= k0 * X * p0 / 8 := by
     have h1 := (div_le_iff₀ hkp).mp (by linarith only [hX_tail_req] : 32 * (b : ℝ) / (k0 * p0) <= X)
     have h2 : X * (k0 * p0) = k0 * X * p0 := by ring
     linarith only [h1, h2]
   have h1 : Real.exp (-(k0 * X * p0) / 8) <= 1 / (4 * (b : ℝ)) := by
     rw [neg_div, Real.exp_neg, one_div]
     exact inv_anti₀ (by positivity) (by linarith only [hexp_ge, Real.add_one_le_exp (k0 * X * p0 / 8)])
   calc 2 * (b : ℝ) * Real.exp (-(k0 * X * p0) / 8)
       <= 2 * (b : ℝ) * (1 / (4 * (b : ℝ))) := mul_le_mul_of_nonneg_left h1 (by positivity)
     _ = 1 / 2 := by field_simp; norm_num
 · 
   have hξ1 : ξ <= p0 * k0 / (64 * (ℓ : ℝ) ^ 3) := min_le_left _ _
   have hpk : 0 < p0 * k0 := mul_pos hp0 hk0
   have h1 : 4 * ξ / (p0 * k0) <= 1 / (16 * (ℓ : ℝ) ^ 3) := by
     rw [div_le_iff₀ hpk]
     have heq : p0 * k0 / (64 * (ℓ : ℝ) ^ 3) = (1 / (16 * (ℓ : ℝ) ^ 3)) * (p0 * k0) / 4 := by ring
     linarith only [hξ1, heq]
   calc 4 * ξ * (g.M : ℝ) / (p0 * k0)
       = (4 * ξ / (p0 * k0)) * (g.M : ℝ) := by ring
     _ <= (1 / (16 * (ℓ : ℝ) ^ 3)) * (g.M : ℝ) := mul_le_mul_of_nonneg_right h1 hM_pos.le
     _ <= (g.qa : ℝ) / (8 * (ℓ : ℝ) ^ 3) := by
         have hpos : (0 : ℝ) < 8 * (ℓ : ℝ) ^ 3 := by positivity
         rw [show (1 / (16 * (ℓ : ℝ) ^ 3)) * (g.M : ℝ) = ((g.M : ℝ) / 2) / (8 * (ℓ : ℝ) ^ 3) by ring]
         exact div_le_div_of_nonneg_right ha_ge_half hpos.le
 · 
   intro V hV
   have hv36_pos : 0 < v ^ 36 := pow_pos hv_pos 36
   have hv36_le : v ^ 36 <= Real.exp (36 * z) := by
     calc v ^ 36 <= (Real.exp z) ^ 36 := pow_le_pow_left₀ hv_pos.le hv_le 36
       _ = Real.exp (36 * z) := by rw [<- Real.exp_nat_mul]; norm_num
   have hz_kt : 37 + K_t <= z := hZ0_kt.trans hz_ge
   have hkt_nn : 0 <= K_t := by positivity
   have ht_div_v : K_t * v ^ 36 <= (g.t : ℝ) := by
     have hdiff : K_t <= z ^ 2 - 36 * z := by nlinarith only [hz_kt, hz_100]
     have h1 : K_t * Real.exp (36 * z) <= Real.exp (z ^ 2) := by
       calc K_t * Real.exp (36 * z)
           <= Real.exp (z ^ 2 - 36 * z) * Real.exp (36 * z) :=
             mul_le_mul_of_nonneg_right
               (by linarith only [hdiff, Real.add_one_le_exp (z ^ 2 - 36 * z)])
               (Real.exp_pos _).le
         _ = Real.exp (z ^ 2) := by rw [<- Real.exp_add]; ring_nf
     exact (mul_le_mul_of_nonneg_left hv36_le hkt_nn).trans (h1.trans ht_ge)
   have ht_le_X : (g.t : ℝ) <= X := by
     have hz2 := qba z (by linarith only [hz_100])
     have hlogt : z ^ 2 + 1 <= Real.log X := by linarith only [hz2, hexp_z_ge, hlogX_ge_z]
     calc (g.t : ℝ) <= 2 * Real.exp (z ^ 2) := ht_le
       _ <= Real.exp 1 * Real.exp (z ^ 2) :=
           mul_le_mul_of_nonneg_right (by linarith only [Real.exp_one_gt_d9]) (Real.exp_pos _).le
       _ = Real.exp (z ^ 2 + 1) := by rw [<- Real.exp_add]; ring_nf
       _ <= Real.exp (Real.log X) := Real.exp_le_exp.mpr hlogt
       _ = X := Real.exp_log hX_pos
   have hhalf_hit : 2 * Real.exp (-η * X / v ^ 36) <= Real.exp (-η * X / (2 * v ^ 36)) := by
     have h1 : (2 : ℝ) <= Real.exp (η * X / (2 * v ^ 36)) := by
       have h4 : 4 / η <= K_t := by
         have hnn : 0 <= (2 * (b : ℝ) + 1) * (64 * (ℓ : ℝ) ^ 3) / η := by positivity
         change 4 / η <= (2 * (b : ℝ) + 1) * (64 * (ℓ : ℝ) ^ 3) / η + 4 / η + 16
         linarith only [hnn]
       have hηkt : 4 <= η * K_t := (div_le_iff₀' hη).mp h4
       have h4v : 4 * v ^ 36 <= η * X := by
         have ha := mul_le_mul_of_nonneg_right hηkt hv36_pos.le
         have hb' := mul_le_mul_of_nonneg_left (ht_div_v.trans ht_le_X) hη.le
         linarith only [ha, hb']
       have hηx : 2 <= η * X / (2 * v ^ 36) := (le_div_iff₀ (by positivity)).mpr (by linarith only [h4v])
       linarith only [hηx, Real.add_one_le_exp (η * X / (2 * v ^ 36))]
     calc 2 * Real.exp (-η * X / v ^ 36)
         <= Real.exp (η * X / (2 * v ^ 36)) * Real.exp (-η * X / v ^ 36) :=
           mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
       _ = Real.exp (-η * X / (2 * v ^ 36)) := by
           rw [<- Real.exp_add]; congr 1; field_simp; ring
   set r_hit : ℕ := ⌈(g.t : ℝ) * (g.qa : ℝ) / (16 * (ℓ : ℝ) ^ 3)⌉₊
   have hV_le2 : (V : ℝ) + (g.t : ℝ) * (g.qa : ℝ) <= (2 * (b : ℝ) + 1) * (g.M : ℝ) * X := by
     have h66 : 66 / (b : ℝ) ^ 2 <= 1 :=
       (div_le_one (by positivity)).mpr (by nlinarith only [hb_ge1000])
     have hV1 : (V : ℝ) <= 2 * (b : ℝ) * (g.M : ℝ) * X := by
       have hnn : 0 <= (b : ℝ) * (g.M : ℝ) * X := by positivity
       nlinarith only [hV, h66, hnn]
     have ha_R : (g.qa : ℝ) <= (g.M : ℝ) := Nat.cast_le.mpr ha_le_M
     have hta : (g.t : ℝ) * (g.qa : ℝ) <= (g.M : ℝ) * X :=
       (mul_le_mul ht_le_X ha_R (Nat.cast_nonneg _) hX_pos.le).trans_eq (mul_comm _ _)
     linarith only [hV1, hta]
   have hlog2_lt1 : Real.log 2 < 1 := by linarith only [Real.log_two_lt_d9]
   have hlhs_exp : (2 : ℝ) ^ (V + g.t * g.qa) <=
       Real.exp ((2 * (b : ℝ) + 1) * (g.M : ℝ) * X * Real.log 2) := by
     have hlhs : (2 : ℝ) ^ (V + g.t * g.qa) =
         Real.exp (((V + g.t * g.qa : ℕ) : ℝ) * Real.log 2) := by
       rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
     rw [hlhs]
     apply Real.exp_le_exp.mpr
     push_cast
     exact mul_le_mul_of_nonneg_right hV_le2 (Real.log_nonneg (by norm_num : (1 : ℝ) <= 2))
   have hrhs_exp : (2 * Real.exp (-η * X / v ^ 36)) ^ r_hit <=
       Real.exp (-(η * X / (2 * v ^ 36)) * ((g.t : ℝ) * (g.qa : ℝ) / (16 * (ℓ : ℝ) ^ 3))) := by
     calc (2 * Real.exp (-η * X / v ^ 36)) ^ r_hit
         <= (Real.exp (-η * X / (2 * v ^ 36))) ^ r_hit :=
           pow_le_pow_left₀ (by positivity) hhalf_hit r_hit
       _ = Real.exp (-(η * X / (2 * v ^ 36)) * (r_hit : ℝ)) := by
           rw [<- Real.exp_nat_mul]; congr 1; ring
       _ <= Real.exp (-(η * X / (2 * v ^ 36)) *
             ((g.t : ℝ) * (g.qa : ℝ) / (16 * (ℓ : ℝ) ^ 3))) :=
           qhd (by positivity) _
   calc (2 : ℝ) ^ (V + g.t * g.qa) * (2 * Real.exp (-η * X / v ^ 36)) ^ r_hit
       <= Real.exp ((2 * (b : ℝ) + 1) * (g.M : ℝ) * X * Real.log 2) *
         Real.exp (-(η * X / (2 * v ^ 36)) *
           ((g.t : ℝ) * (g.qa : ℝ) / (16 * (ℓ : ℝ) ^ 3))) :=
         mul_le_mul hlhs_exp hrhs_exp (by positivity) (Real.exp_pos _).le
     _ = Real.exp ((2 * (b : ℝ) + 1) * (g.M : ℝ) * X * Real.log 2 -
           (η * X / (2 * v ^ 36)) *
             ((g.t : ℝ) * (g.qa : ℝ) / (16 * (ℓ : ℝ) ^ 3))) := by
         rw [<- Real.exp_add]; ring_nf
     _ < Real.exp 0 := by
         apply Real.exp_lt_exp.mpr
         have hkt_main : (2 * (b : ℝ) + 1) * (64 * (ℓ : ℝ) ^ 3) <= η * K_t := by
           have hnn : 0 <= 4 / η := by positivity
           have hle : (2 * (b : ℝ) + 1) * (64 * (ℓ : ℝ) ^ 3) / η <= K_t := by
             change _ <= (2 * (b : ℝ) + 1) * (64 * (ℓ : ℝ) ^ 3) / η + 4 / η + 16
             linarith only [hnn]
           exact (div_le_iff₀' hη).mp hle
         have ht_nn : (0 : ℝ) <= (g.t : ℝ) := Nat.cast_nonneg _
         have hta_ge : (g.t : ℝ) * (g.M : ℝ) / 2 <= (g.t : ℝ) * (g.qa : ℝ) :=
           (mul_le_mul_of_nonneg_left ha_ge_half ht_nn).trans_eq' (by ring)
         have hden_pos : 0 < 2 * v ^ 36 * (16 * (ℓ : ℝ) ^ 3) := by positivity
         have hterm : (2 * (b : ℝ) + 1) * (g.M : ℝ) * X <=
             (η * X / (2 * v ^ 36)) * ((g.t : ℝ) * (g.qa : ℝ) / (16 * (ℓ : ℝ) ^ 3)) := by
           rw [div_mul_div_comm, le_div_iff₀ hden_pos]
           have h1 : (2 * (b : ℝ) + 1) * (64 * (ℓ : ℝ) ^ 3) * v ^ 36 <= η * (g.t : ℝ) := by
             have h1a := mul_le_mul_of_nonneg_right hkt_main hv36_pos.le
             have h1b := mul_le_mul_of_nonneg_left ht_div_v hη.le
             linarith only [h1a, h1b, mul_assoc η K_t (v ^ 36)]
           have h2 := mul_le_mul_of_nonneg_right h1 (mul_pos (div_pos hM_pos (by norm_num : (0 : ℝ) < 2)) hX_pos).le
           have h3 := mul_le_mul_of_nonneg_left hta_ge (mul_pos hη hX_pos).le
           have heqL : (2 * (b : ℝ) + 1) * (g.M : ℝ) * X * (2 * v ^ 36 * (16 * (ℓ : ℝ) ^ 3)) =
               (2 * (b : ℝ) + 1) * (64 * (ℓ : ℝ) ^ 3) * v ^ 36 * ((g.M : ℝ) / 2 * X) := by ring
           have heqR : η * (g.t : ℝ) * ((g.M : ℝ) / 2 * X) =
               η * X * ((g.t : ℝ) * (g.M : ℝ) / 2) := by ring
           linarith only [h2, h3, heqL, heqR]
         have hpos_mx : 0 < (2 * (b : ℝ) + 1) * (g.M : ℝ) * X := by positivity
         nlinarith only [hlog2_lt1, hterm, hpos_mx]
     _ = 1 := Real.exp_zero

theorem qge
   (hI04 : ∀ᶠ b : ℕ in atTop,
     ∃ k0 p0 η : ℝ, 0 < k0 ∧ 0 < p0 ∧ p0 < 1 ∧ 0 < η ∧
       ∀ᶠ X : ℝ in atTop, ∃ (n A : ℕ) (F : q9 b n),
         F.Valid ∧ F.leaves.card = A ∧
         (1 - 1 / (b : ℝ) ^ 10) * (b : ℝ) * X <= (A : ℝ) ∧
         (A : ℝ) <= (b : ℝ) * X ∧
         (∀ j, (F.qae j).card * b = A ∧
           k0 * X <= ((F.qae j).card : ℝ) ∧
           k0 * X <= ((F.qac j).card : ℝ) ∧
           ((F.qac j).card : ℝ) <= 66 * X / (b : ℝ) ^ 4) ∧
         F.qbx (16 * (A : ℝ) / (b : ℝ)) ∧
         qbr F.graph p0 <= Real.exp (-η * X / (Real.log (Real.log X)) ^ 36)) :
   ∀ᶠ b : ℕ in atTop,
     1000 <= b ∧
     ∃ ξ : ℝ, 0 < ξ ∧ ξ <= 1 / (8 * (b : ℝ) ^ 2 * (Nat.sqrt b : ℝ)) ∧
       ∀ᶠ n : ℕ in atTop,
         ∃ (sc : qim b n) (lc : ℕ) (gc : Fin sc.g.b -> ℕ)
           (H : SimpleGraph (qi sc.g.b lc gc))
           (π : Fin sc.g.t -> sc.g.Pt -> ql sc.g.b lc gc),
           qu H ∧
           (1 - 1 / (b : ℝ) ^ 10) * (b : ℝ) * sc.X <= ((b * lc : ℕ) : ℝ) ∧
           ((b * lc : ℕ) : ℝ) <= (b : ℝ) * sc.X ∧
           (∀ c, (gc c : ℝ) <= 66 * sc.X / (b : ℝ) ^ 4) ∧
           qcj H (16 * (lc : ℝ)) ∧
           (Fintype.card (sc.g.qh lc gc) : ℝ) <=
             (1 + 66 / (b : ℝ) ^ 2) * (b : ℝ) * (sc.g.M : ℝ) * sc.X ∧
           (∀ T : Finset (sc.g.qh lc gc), (T.card : ℝ) <= ξ * (sc.g.M : ℝ) * sc.X ->
             (sc.g.t : ℝ) / 2 <=
               ((Finset.univ.filter fun p : Fin sc.g.t =>
                 (((sc.g.blocks p).filter fun x => qr H p x (π p x) T).card : ℝ) <=
                   (sc.g.qa : ℝ) / (4 * (sc.ℓ : ℝ) ^ 3)).card : ℝ)) := by
 filter_upwards [hI04, qir] with b hIb ⟨hb, hAs⟩
 obtain ⟨k0, p0, η, hk0, hp0, hp1, hη, hFX⟩ := hIb
 rw [Filter.eventually_atTop] at hFX
 obtain ⟨X0, hX0⟩ := hFX
 obtain ⟨hξ_pos, hEv⟩ := hAs k0 p0 η X0 hk0 hp0 hp1 hη
 refine ⟨hb, _, hξ_pos, min_le_right _ _, ?_⟩
 filter_upwards [hEv] with n ⟨sc, hXX0, _, htail_sc, hmark_sc, hunion_sc⟩
 obtain ⟨m, A, F, hFV, hFA, hAlo, hAhi, hFcl, hFcov, hFhit⟩ := hX0 sc.X hXX0
 have hb_pos : 0 < b := by omega
 have hb_posR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb_pos
 let lc : ℕ := (F.qae ⟨0, hb_pos⟩).card
 have hlc_eq : ∀ j : Fin b, (F.qae j).card = lc := by
   intro j
   have h1 := (hFcl j).1
   have h2 := (hFcl ⟨0, hb_pos⟩).1
   exact Nat.eq_of_mul_eq_mul_right hb_pos (h1.trans h2.symm)
 have hA_eq : b * lc = A := by
   rw [mul_comm]; exact (hFcl ⟨0, hb_pos⟩).1
 let gc0 : Fin b -> ℕ := fun j => (F.qac j).card
 have hcov_r : 16 * (A : ℝ) / (b : ℝ) = 16 * (lc : ℝ) := by
   rw [<- hA_eq]; push_cast; field_simp
 rw [hcov_r] at hFcov
 obtain ⟨H0, hH0V, hH0cov, hH0bern⟩ := qes F hFV hlc_eq (fun _ => rfl) hFcov

 have htransport :
     ∀ {b' : ℕ} (heq : b' = b),
       ∃ (gc : Fin b' -> ℕ) (H : SimpleGraph (qi b' lc gc)),
         qu H ∧
         qcj H (16 * (lc : ℝ)) ∧
         (∀ p, qb p (Hits H) = qbr F.graph p) ∧
         (∀ c, k0 * sc.X <= (gc c : ℝ) ∧ (gc c : ℝ) <= 66 * sc.X / (b : ℝ) ^ 4) := by
   rintro _ rfl
   exact ⟨gc0, H0, hH0V, hH0cov, hH0bern, fun j => ⟨(hFcl j).2.2.1, (hFcl j).2.2.2⟩⟩
 obtain ⟨gc, H, hHV, hHcov, hHbern, hgc_bds⟩ := htransport sc.hb_eq
 have hlc_ge : k0 * sc.X <= (lc : ℝ) := (hFcl ⟨0, hb_pos⟩).2.1
 have hgc_ge : ∀ c, k0 * sc.X <= (gc c : ℝ) := fun c => (hgc_bds c).1
 have hgc_le : ∀ c, (gc c : ℝ) <= 66 * sc.X / (b : ℝ) ^ 4 := fun c => (hgc_bds c).2
 have hV_card : (Fintype.card (sc.g.qh lc gc) : ℝ) <=
     (1 + 66 / (b : ℝ) ^ 2) * (b : ℝ) * (sc.g.M : ℝ) * sc.X := by
   rw [sc.g.qiu, sc.g.hL]
   have hgbR : (sc.g.b : ℝ) = (b : ℝ) := by exact_mod_cast sc.hb_eq
   push_cast
   rw [hgbR]
   have hsum_gc : ∑ c : Fin sc.g.b, (gc c : ℝ) <= (b : ℝ) * (66 * sc.X / (b : ℝ) ^ 4) := by
     calc ∑ c : Fin sc.g.b, (gc c : ℝ)
         <= ∑ _c : Fin sc.g.b, (66 * sc.X / (b : ℝ) ^ 4) := Finset.sum_le_sum fun c _ => hgc_le c
       _ = (sc.g.b : ℝ) * (66 * sc.X / (b : ℝ) ^ 4) := by simp
       _ = (b : ℝ) * (66 * sc.X / (b : ℝ) ^ 4) := by rw [sc.hb_eq]
   have hblc : (b : ℝ) * (lc : ℝ) <= (b : ℝ) * sc.X := by
     have : ((b * lc : ℕ) : ℝ) = (A : ℝ) := by exact_mod_cast hA_eq
     push_cast at this; linarith
   have hguard_term : (b : ℝ) ^ 2 * ∑ c : Fin sc.g.b, (gc c : ℝ) <=
       (66 / (b : ℝ) ^ 2) * (b : ℝ) * sc.X := by
     calc (b : ℝ) ^ 2 * ∑ c : Fin sc.g.b, (gc c : ℝ)
         <= (b : ℝ) ^ 2 * ((b : ℝ) * (66 * sc.X / (b : ℝ) ^ 4)) :=
           mul_le_mul_of_nonneg_left hsum_gc (by positivity)
       _ = (66 / (b : ℝ) ^ 2) * (b : ℝ) * sc.X := by field_simp
   have hM_nn : (0 : ℝ) <= (sc.g.M : ℝ) := Nat.cast_nonneg _
   nlinarith
 have htail' : ∑ _c : Fin sc.g.b, Real.exp (-((lc : ℝ) * p0) / 8) +
     ∑ c : Fin sc.g.b, Real.exp (-((gc c : ℝ) * p0) / 8) <= 1 / 2 := by
   have h1 : ∑ _c : Fin sc.g.b, Real.exp (-((lc : ℝ) * p0) / 8) <=
       (b : ℝ) * Real.exp (-(k0 * sc.X * p0) / 8) := by
     simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sc.hb_eq]
     apply mul_le_mul_of_nonneg_left _ hb_posR.le
     apply Real.exp_le_exp.mpr; nlinarith
   have h2 : ∑ c : Fin sc.g.b, Real.exp (-((gc c : ℝ) * p0) / 8) <=
       (b : ℝ) * Real.exp (-(k0 * sc.X * p0) / 8) := by
     calc ∑ c : Fin sc.g.b, Real.exp (-((gc c : ℝ) * p0) / 8)
         <= ∑ _c : Fin sc.g.b, Real.exp (-(k0 * sc.X * p0) / 8) :=
           Finset.sum_le_sum fun c _ => Real.exp_le_exp.mpr (by have := hgc_ge c; nlinarith)
       _ = (b : ℝ) * Real.exp (-(k0 * sc.X * p0) / 8) := by simp [sc.hb_eq]
   linarith
 have hqhit : 2 * qb p0 (Hits H) <=
     2 * Real.exp (-η * sc.X / sc.v ^ 36) := by
   rw [hHbern p0, sc.hv_eq]; linarith
 obtain ⟨π, hπ⟩ := qgo sc.g H hk0 hp0 hp1.le (by positivity) sc.hX_pos
   hlc_ge hgc_ge hqhit htail' sc.ℓ (by have := sc.hℓ_ge; omega)
   (by rw [sc.hℓ_eq]; exact hmark_sc)
   (by rw [sc.hℓ_eq]; exact hunion_sc (Fintype.card (sc.g.qh lc gc)) hV_card)
 refine ⟨sc, lc, gc, H, π, hHV, ?_, ?_, hgc_le, hHcov, hV_card, hπ⟩
 · rwa [hA_eq]
 · rwa [hA_eq]

end

end JSP496

end

section

namespace JSP496

open scoped BigOperators

open scoped Classical

noncomputable section

abbrev Word (r ℓ : ℕ) := Fin r -> ZMod ℓ

def hammingDist {r ℓ : ℕ} (w₁ w₂ : Word r ℓ) : ℕ :=
 (Finset.univ.filter fun i : Fin r => w₁ i ≠ w₂ i).card

theorem qii {r ℓ : ℕ} (w₁ w₂ : Word r ℓ) :
   hammingDist w₁ w₂ = hammingDist w₂ w₁ := by
 unfold hammingDist
 congr 1; ext i; simp [ne_comm]

structure qav (t r ℓ q : ℕ) where
 place : Fin t
 side : ZMod ℓ
 word : Word r ℓ
 copy : Fin q
 deriving DecidableEq

def qg4 (t r ℓ q : ℕ) :
   qav t r ℓ q ≃ Fin t × ZMod ℓ × Word r ℓ × Fin q where
 toFun n := (n.place, n.side, n.word, n.copy)
 invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩
 left_inv _ := rfl
 right_inv _ := rfl

instance instFintypeWordName (t r ℓ q : ℕ) [NeZero ℓ] : Fintype (qav t r ℓ q) :=
 Fintype.ofEquiv _ (qg4 t r ℓ q).symm

theorem qjn (t r ℓ q : ℕ) [NeZero ℓ] :
   Fintype.card (qav t r ℓ q) = t * ℓ * ℓ ^ r * q := by
 rw [Fintype.card_congr (qg4 t r ℓ q)]
 simp only [Fintype.card_prod, Fintype.card_fin, ZMod.card, Word, Fintype.card_pi,
   Finset.prod_const, Finset.card_univ]
 ring

abbrev qak (g : qg) (lc : ℕ) (gc : Fin g.b -> ℕ) (r ℓ q : ℕ) :=
 g.qh lc gc ⊕ (qav g.t r ℓ q × Fin g.b)

structure qbq (g : qg) (r ℓ : ℕ) where
 pt : Fin g.t -> Fin r -> ZMod ℓ -> g.Pt
 isBlock : ∀ p i α, g.isBlock p (pt p i α)
 inj : ∀ p i₁ α₁ i₂ α₂, pt p i₁ α₁ = pt p i₂ α₂ -> i₁ = i₂ ∧ α₁ = α₂

theorem qgx (g : qg) (r ℓ : ℕ) [NeZero ℓ]
   (h : r * ℓ <= g.qa) : Nonempty (qbq g r ℓ) := by
 have hex : ∀ p : Fin g.t, ∃ f : Fin r × ZMod ℓ ↪ {x : g.Pt // g.isBlock p x}, True := by
   intro p
   have hc1 : Fintype.card (Fin r × ZMod ℓ) = r * ℓ := by
     simp [Fintype.card_prod, ZMod.card]
   have hc2 : Fintype.card {x : g.Pt // g.isBlock p x} = g.qa := by
     rw [<- g.qby p, Fintype.card_subtype]; rfl
   have hle : Fintype.card (Fin r × ZMod ℓ) <= Fintype.card {x : g.Pt // g.isBlock p x} := by
     omega
   obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hle
   exact ⟨f, trivial⟩
 choose f _ using hex
 refine ⟨⟨fun p i α => (f p (i, α)).1, fun p i α => (f p (i, α)).2, ?_⟩⟩
 intro p i₁ α₁ i₂ α₂ heq
 have hsub : f p (i₁, α₁) = f p (i₂, α₂) := Subtype.ext heq
 have hp := (f p).injective hsub
 exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩

def qfp {t r ℓ q : ℕ} (d0 : ℕ) (n₁ n₂ : qav t r ℓ q) : Prop :=
 n₁ ≠ n₂ ∧ ¬ (n₁.place = n₂.place ∧ n₁.side ≠ n₂.side ∧ hammingDist n₁.word n₂.word <= d0)

theorem qh7 {t r ℓ q : ℕ} {d0 : ℕ} {n₁ n₂ : qav t r ℓ q}
   (h : qfp d0 n₁ n₂) : qfp d0 n₂ n₁ := by
 refine ⟨h.1.symm, ?_⟩
 rintro ⟨hp, hs, hd⟩
 rw [qii] at hd
 exact h.2 ⟨hp.symm, hs.symm, hd⟩

def retains {g : qg} {lc : ℕ} {gc : Fin g.b -> ℕ} {r ℓ : ℕ}
   (grp : qbq g r ℓ) (p : Fin g.t) (w : Word r ℓ) (v : g.qh lc gc) : Prop :=
 ∃ (i : Fin r) (α : ZMod ℓ), α ≠ w i ∧ g.inBlock p (grp.pt p i α) v

def qc3 {g : qg} {lc : ℕ} {gc : Fin g.b -> ℕ} {r ℓ q : ℕ}
   (grp : qbq g r ℓ) (v : g.qh lc gc) (nc : qav g.t r ℓ q × Fin g.b) :
   Prop :=
 match v with
 | .leaf _ c _ => c = nc.2 ∧ ¬ retains grp nc.1.place nc.1.word v
 | .guard c _ _ _ => c ≠ nc.2 ∧ ¬ retains grp nc.1.place nc.1.word v

def q7 {g : qg} {lc : ℕ} {gc : Fin g.b -> ℕ} {r ℓ q : ℕ}
   (G_grid : SimpleGraph (g.qh lc gc)) (grp : qbq g r ℓ) (d0 : ℕ) :
   SimpleGraph (qak g lc gc r ℓ q) where
 Adj u v := match u, v with
   | Sum.inl a, Sum.inl b => G_grid.Adj a b
   | Sum.inl a, Sum.inr b => qc3 grp a b
   | Sum.inr a, Sum.inl b => qc3 grp b a
   | Sum.inr (n₁, c₁), Sum.inr (n₂, c₂) => c₁ ≠ c₂ ∧ qfp d0 n₁ n₂
 symm := ⟨by
   rintro (a | ⟨n₁, c₁⟩) (b | ⟨n₂, c₂⟩) h
   · exact h.symm
   · exact h
   · exact h
   · exact ⟨h.1.symm, qh7 h.2⟩⟩
 loopless := ⟨by
   rintro (a | ⟨n, c⟩) h
   · exact G_grid.loopless.irrefl a h
   · exact h.1 rfl⟩

theorem qf0 {g : qg} {lc : ℕ} {gc : Fin g.b -> ℕ} {r ℓ q : ℕ}
   (G_grid : SimpleGraph (g.qh lc gc)) (grp : qbq g r ℓ) (d0 : ℕ)
   (hleaf : ∀ x₁ c₁ i₁ x₂ c₂ i₂, ¬ G_grid.Adj (.leaf x₁ c₁ i₁) (.leaf x₂ c₂ i₂))
   (hguard : ∀ c y₁ k₁ i₁ y₂ k₂ i₂, ¬ G_grid.Adj (.guard c y₁ k₁ i₁) (.guard c y₂ k₂ i₂)) :
   qbe (q7 G_grid grp d0 (q := q)) (g.b + 1) := by
 let col : qak g lc gc r ℓ q -> Fin (g.b + 1)
   | Sum.inl (.leaf _ _ _) => 0
   | Sum.inl (.guard c _ _ _) => c.succ
   | Sum.inr (_, c) => c.succ
 refine ⟨col, ?_⟩
 rintro (a | ⟨n₁, c₁⟩) (b | ⟨n₂, c₂⟩) h
 · cases a with
   | leaf x₁ c₁ i₁ =>
     cases b with
     | leaf x₂ c₂ i₂ => exact (hleaf _ _ _ _ _ _ h).elim
     | guard c₂ y₂ k₂ i₂ => exact (Fin.succ_ne_zero c₂).symm
   | guard c₁ y₁ k₁ i₁ =>
     cases b with
     | leaf x₂ c₂ i₂ => exact Fin.succ_ne_zero c₁
     | guard c₂ y₂ k₂ i₂ =>
       intro heq
       have hc : c₁ = c₂ := Fin.succ_injective _ heq
       subst hc
       exact hguard _ _ _ _ _ _ _ h
 · cases a with
   | leaf _ _ _ => exact (Fin.succ_ne_zero c₂).symm
   | guard c₁ _ _ _ =>
     intro heq
     exact h.1 (Fin.succ_injective _ heq)
 · cases b with
   | leaf _ _ _ => exact Fin.succ_ne_zero c₁
   | guard c₂ _ _ _ =>
     intro heq
     exact h.1 (Fin.succ_injective _ heq).symm
 · intro heq
   exact h.1 (Fin.succ_injective _ heq)

theorem qf3 {m : ℕ} (hm : 2 <= m) (c : Fin m) : ∃ c' : Fin m, c' ≠ c := by
 by_cases h0 : c.val = 0
 · refine ⟨⟨1, by omega⟩, fun h => ?_⟩
   have := congrArg Fin.val h; dsimp at this; omega
 · refine ⟨⟨0, by omega⟩, fun h => ?_⟩
   have := congrArg Fin.val h; dsimp at this; omega

private theorem qcp {g : qg} {lc : ℕ} {gc : Fin g.b -> ℕ}
   {r ℓ q : ℕ} {G_grid : SimpleGraph (g.qh lc gc)}
   {grp : qbq g r ℓ} {d0 : ℕ}
   {S : Finset (qak g lc gc r ℓ q)}
   (hS : MIS (q7 G_grid grp d0) S)
   (hleaf : ∀ x₁ c₁ i₁ x₂ c₂ i₂, ¬ G_grid.Adj (.leaf x₁ c₁ i₁) (.leaf x₂ c₂ i₂))
   (U : Finset g.Pt) (k : ℝ)
   (hgood : ∀ x ∈ U,
     ((Finset.univ.filter fun ci : Fin g.b × Fin lc =>
         ∃ u ∈ S, (q7 G_grid grp d0).Adj u (Sum.inl (.leaf x ci.1 ci.2))).card : ℝ) <=
       k) :
   (U.card : ℝ) * ((g.b : ℝ) * (lc : ℝ) - k) <= (S.card : ℝ) := by
 let keep (x : g.Pt) : Finset (qak g lc gc r ℓ q) :=
   (Finset.univ.filter fun ci : Fin g.b × Fin lc =>
     ∀ u ∈ S, ¬ (q7 G_grid grp d0).Adj u (Sum.inl (.leaf x ci.1 ci.2))).image
     fun ci => Sum.inl (.leaf x ci.1 ci.2)
 have hsub : U.biUnion keep ⊆ S := by
   intro v hv
   obtain ⟨x, _, hvx⟩ := Finset.mem_biUnion.mp hv
   obtain ⟨ci, hci, rfl⟩ := Finset.mem_image.mp hvx
   exact qh6 hS (Finset.mem_filter.mp hci).2
 have hdisj : Set.PairwiseDisjoint (U : Set g.Pt) keep := by
   intro x₁ _ x₂ _ hne
   change Disjoint _ _
   rw [Finset.disjoint_left]
   intro v hv₁ hv₂
   obtain ⟨ci₁, _, rfl⟩ := Finset.mem_image.mp hv₁
   obtain ⟨ci₂, _, heq⟩ := Finset.mem_image.mp hv₂
   simp only [Sum.inl.injEq, qg.qh.leaf.injEq] at heq
   exact hne heq.1.symm
 have hkeep_card : ∀ x ∈ U, (g.b : ℝ) * (lc : ℝ) - k <= ((keep x).card : ℝ) := by
   intro x hx
   have hinj : Function.Injective (fun ci : Fin g.b × Fin lc =>
       (Sum.inl (.leaf x ci.1 ci.2) : qak g lc gc r ℓ q)) := by
     intro a b hab
     simp only [Sum.inl.injEq, qg.qh.leaf.injEq] at hab
     exact Prod.ext hab.2.1 hab.2.2
   rw [show (keep x).card = (Finset.univ.filter fun ci : Fin g.b × Fin lc =>
       ∀ u ∈ S, ¬ (q7 G_grid grp d0).Adj u (Sum.inl (.leaf x ci.1 ci.2))).card from
     Finset.card_image_of_injective _ hinj]
   have hcomp := Finset.card_filter_add_card_filter_not
     (s := (Finset.univ : Finset (Fin g.b × Fin lc)))
     (p := fun ci : Fin g.b × Fin lc =>
       ∃ u ∈ S, (q7 G_grid grp d0).Adj u (Sum.inl (.leaf x ci.1 ci.2)))
   have hnot : (Finset.univ.filter fun ci : Fin g.b × Fin lc =>
         ¬ ∃ u ∈ S, (q7 G_grid grp d0).Adj u (Sum.inl (.leaf x ci.1 ci.2))) =
       Finset.univ.filter fun ci : Fin g.b × Fin lc =>
         ∀ u ∈ S, ¬ (q7 G_grid grp d0).Adj u (Sum.inl (.leaf x ci.1 ci.2)) := by
     ext ci; simp
   rw [hnot] at hcomp
   have htot : (Finset.univ : Finset (Fin g.b × Fin lc)).card = g.b * lc := by simp
   rw [htot] at hcomp
   have hcompR : ((Finset.univ.filter fun ci : Fin g.b × Fin lc =>
         ∃ u ∈ S, (q7 G_grid grp d0).Adj u (Sum.inl (.leaf x ci.1 ci.2))).card : ℝ) +
       ((Finset.univ.filter fun ci : Fin g.b × Fin lc =>
         ∀ u ∈ S, ¬ (q7 G_grid grp d0).Adj u (Sum.inl (.leaf x ci.1 ci.2))).card : ℝ) =
       (g.b : ℝ) * (lc : ℝ) := by exact_mod_cast hcomp
   linarith [hgood x hx]
 have _ := hleaf
 calc (U.card : ℝ) * ((g.b : ℝ) * (lc : ℝ) - k)
     = ∑ _x ∈ U, ((g.b : ℝ) * (lc : ℝ) - k) := by
         rw [Finset.sum_const, nsmul_eq_mul]
   _ <= ∑ x ∈ U, ((keep x).card : ℝ) := Finset.sum_le_sum hkeep_card
   _ = ((U.biUnion keep).card : ℝ) := by
         rw [Finset.card_biUnion hdisj]; push_cast; rfl
   _ <= (S.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub

theorem qjk {g : qg} {lc : ℕ} {gc : Fin g.b -> ℕ}
   {r ℓ q : ℕ} [NeZero ℓ]
   (G_grid : SimpleGraph (g.qh lc gc)) (grp : qbq g r ℓ) (d0 : ℕ)
   (hℓ : 2 <= ℓ) (hb_ge : 16 + ℓ <= g.b) (hd0 : d0 * ℓ ^ 2 <= r) (hrℓ : r * ℓ <= g.M)
   (hleaf : ∀ x₁ c₁ i₁ x₂ c₂ i₂, ¬ G_grid.Adj (.leaf x₁ c₁ i₁) (.leaf x₂ c₂ i₂))
   (hcov : ∀ I : Finset (g.qh lc gc), Indep G_grid I ->
     (∀ v ∈ I, ∀ x c i, v ≠ .leaf x c i) ->
     ∀ x : g.Pt,
       ((Finset.univ.filter fun ci : Fin g.b × Fin lc =>
           ∃ u ∈ I, G_grid.Adj u (.leaf x ci.1 ci.2)).card : ℝ) <= 16 * (lc : ℝ)) :
   qbk (q7 G_grid grp d0 (q := q))
     (((r : ℝ) - (r : ℝ) / (ℓ : ℝ)) * ((ℓ : ℝ) - 1) *
       (1 - (16 + (ℓ : ℝ)) / (g.b : ℝ)) * ((g.b : ℝ) * (lc : ℝ))) := by
 intro S hS
 have hb_pos : (0 : ℝ) < (g.b : ℝ) := by exact_mod_cast (by omega : 0 < g.b)
 have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
 have hℓ_ge : (2 : ℝ) <= (ℓ : ℝ) := by exact_mod_cast hℓ
 have hper_eq : (g.b : ℝ) * (lc : ℝ) - (16 + (ℓ : ℝ)) * (lc : ℝ) =
     (1 - (16 + (ℓ : ℝ)) / (g.b : ℝ)) * ((g.b : ℝ) * (lc : ℝ)) := by
   field_simp
 have hper_nn : 0 <= (g.b : ℝ) * (lc : ℝ) - (16 + (ℓ : ℝ)) * (lc : ℝ) := by
   have h1 : (16 + (ℓ : ℝ)) <= (g.b : ℝ) := by exact_mod_cast hb_ge
   nlinarith [Nat.cast_nonneg (α := ℝ) lc]
 let S_guard : Finset (g.qh lc gc) :=
   Finset.univ.filter fun v => Sum.inl v ∈ S ∧ ∀ x c i, v ≠ .leaf x c i
 have hSg_ind : Indep G_grid S_guard := by
   intro u hu v hv huv
   exact hS.1 (Sum.inl u) (Finset.mem_filter.mp hu).2.1
     (Sum.inl v) (Finset.mem_filter.mp hv).2.1 huv
 have hSg_nol : ∀ v ∈ S_guard, ∀ x c i, v ≠ .leaf x c i :=
   fun v hv => (Finset.mem_filter.mp hv).2.2
 let S_word : Finset (qav g.t r ℓ q × Fin g.b) :=
   Finset.univ.filter fun z => Sum.inr z ∈ S

 have hdom_bound : ∀ (x : g.Pt) (C : Finset (Fin g.b)), C.card <= ℓ ->
     (∀ (z : qav g.t r ℓ q × Fin g.b) (i : Fin lc), z ∈ S_word ->
       qc3 (gc := gc) grp (.leaf x z.2 i) z -> z.2 ∈ C) ->
     ((Finset.univ.filter fun ci : Fin g.b × Fin lc =>
         ∃ u ∈ S, (q7 G_grid grp d0).Adj u (Sum.inl (.leaf x ci.1 ci.2))).card : ℝ) <=
       (16 + (ℓ : ℝ)) * (lc : ℝ) := by
   intro x C hC hwin
   let Dg : Finset (Fin g.b × Fin lc) :=
     Finset.univ.filter fun ci => ∃ u ∈ S_guard, G_grid.Adj u (.leaf x ci.1 ci.2)
   let Dw : Finset (Fin g.b × Fin lc) := C ×ˢ (Finset.univ : Finset (Fin lc))
   have hsub : (Finset.univ.filter fun ci : Fin g.b × Fin lc =>
       ∃ u ∈ S, (q7 G_grid grp d0).Adj u (Sum.inl (.leaf x ci.1 ci.2))) ⊆ Dg ∪ Dw := by
     intro ci hci
     obtain ⟨u, huS, hadj⟩ := (Finset.mem_filter.mp hci).2
     rw [Finset.mem_union]
     rcases u with v | z
     · left
       refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, ?_, hadj⟩
       refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, huS, ?_⟩
       rintro x' c' i' rfl
       exact hleaf _ _ _ _ _ _ hadj
     · right
       have hzS : z ∈ S_word := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huS⟩
       rcases z with ⟨nm, cz⟩
       have hceq : ci.1 = cz := hadj.1
       subst hceq
       exact Finset.mem_product.mpr ⟨hwin (nm, ci.1) ci.2 hzS hadj, Finset.mem_univ _⟩
   have hc_le : (Finset.univ.filter fun ci : Fin g.b × Fin lc =>
       ∃ u ∈ S, (q7 G_grid grp d0).Adj u (Sum.inl (.leaf x ci.1 ci.2))).card <=
       Dg.card + C.card * lc := by
     calc _ <= (Dg ∪ Dw).card := Finset.card_le_card hsub
       _ <= Dg.card + Dw.card := Finset.card_union_le _ _
       _ = Dg.card + C.card * lc := by simp [Dw, Finset.card_product]
   have hc_leR : ((Finset.univ.filter fun ci : Fin g.b × Fin lc =>
       ∃ u ∈ S, (q7 G_grid grp d0).Adj u (Sum.inl (.leaf x ci.1 ci.2))).card : ℝ) <=
       (Dg.card : ℝ) + (C.card : ℝ) * (lc : ℝ) := by exact_mod_cast hc_le
   have hCg : (Dg.card : ℝ) <= 16 * (lc : ℝ) := hcov S_guard hSg_ind hSg_nol x
   have hCR : (C.card : ℝ) <= (ℓ : ℝ) := by exact_mod_cast hC
   nlinarith [Nat.cast_nonneg (α := ℝ) lc]
 have hall_pts_bound : (∀ x : g.Pt, ∃ C : Finset (Fin g.b), C.card <= ℓ ∧
     ∀ (z : qav g.t r ℓ q × Fin g.b) (i : Fin lc), z ∈ S_word ->
       qc3 (gc := gc) grp (.leaf x z.2 i) z -> z.2 ∈ C) ->
     ((r : ℝ) - (r : ℝ) / (ℓ : ℝ)) * ((ℓ : ℝ) - 1) *
       (1 - (16 + (ℓ : ℝ)) / (g.b : ℝ)) * ((g.b : ℝ) * (lc : ℝ)) <= (S.card : ℝ) := by
   intro hall
   have h1 := qcp hS hleaf Finset.univ ((16 + (ℓ : ℝ)) * (lc : ℝ))
     (fun x _ => by obtain ⟨C, hC, hw⟩ := hall x; exact hdom_bound x C hC hw)
   rw [Finset.card_univ, g.card_Pt] at h1
   have hMge : ((r : ℝ) - (r : ℝ) / (ℓ : ℝ)) * ((ℓ : ℝ) - 1) <= (g.M : ℝ) := by
     have hrℓR : (r : ℝ) * (ℓ : ℝ) <= (g.M : ℝ) := by exact_mod_cast hrℓ
     have hdiv_nn : 0 <= (r : ℝ) / (ℓ : ℝ) := div_nonneg (Nat.cast_nonneg _) hℓ_pos.le
     have hr_nn : 0 <= (r : ℝ) := Nat.cast_nonneg _
     nlinarith
   rw [mul_assoc, <- hper_eq]
   exact (mul_le_mul_of_nonneg_right hMge hper_nn).trans h1
 by_cases hmulti_glob : ∃ z₁ z₂ : qav g.t r ℓ q × Fin g.b,
     z₁ ∈ S_word ∧ z₂ ∈ S_word ∧ z₁.2 ≠ z₂.2
 · 
   obtain ⟨p₀, hp₀⟩ := qcs
     (fun z : qav g.t r ℓ q × Fin g.b => z.1.place)
     (fun z => z.2)
     (fun z => z ∈ S_word)
     (fun z₁ z₂ h₁ h₂ hc => by
       have hna := hS.1 (Sum.inr z₁) (Finset.mem_filter.mp h₁).2
         (Sum.inr z₂) (Finset.mem_filter.mp h₂).2
       by_cases heq : z₁.1 = z₂.1
       · exact congrArg qav.place heq
       · by_contra hnp
         exact hna ⟨hc, heq, fun ⟨hp, _, _⟩ => hnp hp⟩)
     hmulti_glob
   let multiSides : Finset (ZMod ℓ) :=
     Finset.univ.filter fun j =>
       ∃ z₁ z₂ : qav g.t r ℓ q × Fin g.b,
         z₁ ∈ S_word ∧ z₁.1.side = j ∧ z₂ ∈ S_word ∧ z₂.1.side = j ∧ z₁.2 ≠ z₂.2
   let monoColors : Finset (Fin g.b) :=
     (S_word.filter fun z => z.1.side ∉ multiSides).image Prod.snd
   have hmono_card : monoColors.card <= ℓ := by
     have heach : ∀ j : ZMod ℓ, j ∉ multiSides ->
         ∃ c : Fin g.b, ∀ z ∈ S_word, z.1.side = j -> z.2 = c := by
       intro j hj
       by_cases hex : ∃ z ∈ S_word, z.1.side = j
       · obtain ⟨z₀, hz₀, hs₀⟩ := hex
         refine ⟨z₀.2, fun z hz hs => ?_⟩
         by_contra hc
         exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, z₀, hz, hs, hz₀, hs₀, hc⟩)
       · refine ⟨⟨0, by omega⟩, fun z hz hs => (hex ⟨z, hz, hs⟩).elim⟩
     choose fc hfc using fun j : {j : ZMod ℓ // j ∉ multiSides} => heach j.1 j.2
     have hsub : monoColors ⊆ Finset.univ.image fc := by
       intro c hc
       obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hc
       rcases Finset.mem_filter.mp hz with ⟨hzS, hznm⟩
       exact Finset.mem_image.mpr ⟨⟨z.1.side, hznm⟩, Finset.mem_univ _, (hfc ⟨z.1.side, hznm⟩ z hzS rfl).symm⟩
     calc monoColors.card <= (Finset.univ.image fc).card := Finset.card_le_card hsub
       _ <= Fintype.card {j : ZMod ℓ // j ∉ multiSides} := Finset.card_image_le
       _ <= Fintype.card (ZMod ℓ) := Fintype.card_subtype_le _
       _ = ℓ := ZMod.card ℓ
   by_cases hms : multiSides.Nonempty
   · 
     have hlock_side : ∀ j : {j : ZMod ℓ // j ∈ multiSides},
         ∃ nm : qav g.t r ℓ q, ∀ z ∈ S_word, z.1.side = j.1 -> z.1 = nm := by
       intro ⟨j, hj⟩
       obtain ⟨z₁, z₂, h₁, hs₁, h₂, hs₂, hc⟩ := (Finset.mem_filter.mp hj).2
       obtain ⟨nm, hnm⟩ := qcs
         (fun z : qav g.t r ℓ q × Fin g.b => z.1)
         (fun z => z.2)
         (fun z => z ∈ S_word ∧ z.1.side = j)
         (fun a b ⟨ha, has⟩ ⟨hb, hbs⟩ hab => by
           have hna := hS.1 (Sum.inr a) (Finset.mem_filter.mp ha).2
             (Sum.inr b) (Finset.mem_filter.mp hb).2
           by_contra hne
           exact hna ⟨hab, hne, fun ⟨_, hsne, _⟩ => hsne (has.trans hbs.symm)⟩)
         ⟨z₁, z₂, ⟨h₁, hs₁⟩, ⟨h₂, hs₂⟩, hc⟩
       exact ⟨nm, fun z hz hs => hnm z ⟨hz, hs⟩⟩
     choose nmOf hnmOf using hlock_side
     obtain ⟨j₀, hj₀⟩ := hms
     let w₀ : Word r ℓ := (nmOf ⟨j₀, hj₀⟩).word
     have hdist : ∀ (j : ZMod ℓ) (hj : j ∈ multiSides),
         hammingDist (nmOf ⟨j, hj⟩).word w₀ <= d0 := by
       intro j hj
       by_cases hjj : j = j₀
       · subst hjj
         simp [w₀, hammingDist]
       · obtain ⟨z₁, z₂, h₁, hs₁, h₂, hs₂, hc₁₂⟩ := (Finset.mem_filter.mp hj₀).2
         obtain ⟨y₁, _, hy₁, hys₁, _⟩ := (Finset.mem_filter.mp hj).2
         have e1 : z₁.1 = nmOf ⟨j₀, hj₀⟩ := hnmOf ⟨j₀, hj₀⟩ z₁ h₁ hs₁
         have e2 : z₂.1 = nmOf ⟨j₀, hj₀⟩ := hnmOf ⟨j₀, hj₀⟩ z₂ h₂ hs₂
         have ey : y₁.1 = nmOf ⟨j, hj⟩ := hnmOf ⟨j, hj⟩ y₁ hy₁ hys₁
         have hpick : ∀ z ∈ S_word, z.1 = nmOf ⟨j₀, hj₀⟩ -> z.1.side = j₀ -> y₁.2 ≠ z.2 ->
             hammingDist (nmOf ⟨j, hj⟩).word w₀ <= d0 := by
           intro z hz ez hzs hcd
           have hna := hS.1 (Sum.inr y₁) (Finset.mem_filter.mp hy₁).2
             (Sum.inr z) (Finset.mem_filter.mp hz).2
           have hne : y₁.1 ≠ z.1 := fun h => hjj (by rw [<- hys₁, h, hzs])
           by_contra hgt
           exact hna ⟨hcd, hne, fun ⟨_, _, hd⟩ => hgt (by simpa [ey, ez, w₀] using hd)⟩
         by_cases hcy : y₁.2 = z₁.2
         · exact hpick z₂ h₂ e2 hs₂ (fun h => hc₁₂ (hcy.symm.trans h))
         · exact hpick z₁ h₁ e1 hs₁ hcy
     let badCoords : Finset (Fin r) :=
       Finset.univ.filter fun i =>
         ∃ (j : ZMod ℓ) (hj : j ∈ multiSides), (nmOf ⟨j, hj⟩).word i ≠ w₀ i
     have hbad_card : badCoords.card <= (ℓ - 1) * d0 := by
       let diff (j : ZMod ℓ) : Finset (Fin r) :=
         if hj : j ∈ multiSides then
           Finset.univ.filter fun i => (nmOf ⟨j, hj⟩).word i ≠ w₀ i
         else ∅
       have hsub : badCoords ⊆ (multiSides.erase j₀).biUnion diff := by
         intro i hi
         obtain ⟨j, hj, hne⟩ := (Finset.mem_filter.mp hi).2
         have hjj : j ≠ j₀ := fun h => by subst h; exact hne rfl
         exact Finset.mem_biUnion.mpr
           ⟨j, Finset.mem_erase.mpr ⟨hjj, hj⟩, by
             simp only [diff, hj, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]; exact hne⟩
       calc badCoords.card <= ((multiSides.erase j₀).biUnion diff).card := Finset.card_le_card hsub
         _ <= ∑ j ∈ multiSides.erase j₀, (diff j).card := Finset.card_biUnion_le
         _ <= ∑ _j ∈ multiSides.erase j₀, d0 := by
               apply Finset.sum_le_sum
               intro j hj
               have hjm := Finset.mem_of_mem_erase hj
               simp only [diff, hjm, ↓reduceDIte]
               exact hdist j hjm
         _ = (multiSides.erase j₀).card * d0 := by rw [Finset.sum_const, smul_eq_mul]
         _ <= (ℓ - 1) * d0 := by
               apply Nat.mul_le_mul_right
               have h1 : (multiSides.erase j₀).card = multiSides.card - 1 :=
                 Finset.card_erase_of_mem hj₀
               have h2 : multiSides.card <= ℓ := by
                 simpa [ZMod.card] using Finset.card_le_univ multiSides
               omega
     let goodPairs : Finset (Fin r × ZMod ℓ) :=
       (Finset.univ.filter fun i => i ∉ badCoords).sigma
         (fun i => Finset.univ.filter fun α : ZMod ℓ => α ≠ w₀ i) |>.map
         ⟨fun x => (x.1, x.2), fun a b h => by
           cases a; cases b; simp only [Prod.mk.injEq] at h; exact Sigma.ext h.1 (heq_of_eq h.2)⟩
     let U : Finset g.Pt := goodPairs.image fun ia => grp.pt p₀ ia.1 ia.2
     have hU_card : U.card = (r - badCoords.card) * (ℓ - 1) := by
       rw [Finset.card_image_of_injective _ (fun a b h => by
         have := grp.inj p₀ a.1 a.2 b.1 b.2 h; exact Prod.ext this.1 this.2)]
       simp only [goodPairs, Finset.card_map, Finset.card_sigma]
       have hfib : ∀ i : Fin r, (Finset.univ.filter fun α : ZMod ℓ => α ≠ w₀ i).card = ℓ - 1 := by
         intro i
         rw [show (Finset.univ.filter fun α : ZMod ℓ => α ≠ w₀ i) = Finset.univ.erase (w₀ i) by
           ext α; simp]
         rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
       rw [Finset.sum_congr rfl fun i _ => hfib i, Finset.sum_const, smul_eq_mul]
       congr 1
       rw [show (Finset.univ.filter fun i : Fin r => i ∉ badCoords) = Finset.univ \ badCoords by
         ext i; simp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
         Fintype.card_fin]
     have h1 := qcp hS hleaf U ((16 + (ℓ : ℝ)) * (lc : ℝ)) (by
       intro x hx
       obtain ⟨⟨i, α⟩, hia, rfl⟩ := Finset.mem_image.mp hx
       simp only [goodPairs, Finset.mem_map, Finset.mem_sigma, Finset.mem_filter,
         Finset.mem_univ, true_and] at hia
       obtain ⟨⟨i', α'⟩, ⟨hi_good, hα_ne⟩, heq⟩ := hia
       have hi_eq : i' = i := congrArg Prod.fst heq
       have hα_eq : α' = α := congrArg Prod.snd heq
       subst i'; subst α'
       refine hdom_bound (grp.pt p₀ i α) monoColors hmono_card ?_
       intro z idx hzS hadj
       have hzp : z.1.place = p₀ := hp₀ z hzS
       have hnotm : z.1.side ∉ multiSides := by
         intro hzm
         have hznm : z.1 = nmOf ⟨z.1.side, hzm⟩ := hnmOf ⟨z.1.side, hzm⟩ z hzS rfl
         have hweq : z.1.word i = w₀ i := by
           rw [hznm]
           by_contra hne
           exact hi_good (Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.1.side, hzm, hne⟩)
         have hret : retains (gc := gc) grp z.1.place z.1.word (.leaf (grp.pt p₀ i α) z.2 idx) := by
           refine ⟨i, α, hweq.symm ▸ hα_ne, ?_⟩
           rw [hzp]
           exact ⟨grp.isBlock p₀ i α, rfl⟩
         exact hadj.2 hret
       exact Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hzS, hnotm⟩, rfl⟩)
     have hbad_le_r : badCoords.card <= r := by simpa using Finset.card_le_univ badCoords
     have hU_ge : ((r : ℝ) - (r : ℝ) / (ℓ : ℝ)) * ((ℓ : ℝ) - 1) <= (U.card : ℝ) := by
       rw [hU_card, Nat.cast_mul, Nat.cast_sub hbad_le_r, Nat.cast_sub (by omega : 1 <= ℓ),
         Nat.cast_one]
       apply mul_le_mul_of_nonneg_right _ (by linarith)
       have hd0R : (d0 : ℝ) * (ℓ : ℝ) ^ 2 <= (r : ℝ) := by exact_mod_cast hd0
       have hbR : (badCoords.card : ℝ) <= (ℓ : ℝ) * (d0 : ℝ) := by
         have hle : badCoords.card <= ℓ * d0 := hbad_card.trans (Nat.mul_le_mul_right d0 (by omega))
         exact_mod_cast hle
       have hdl : (d0 : ℝ) * (ℓ : ℝ) <= (r : ℝ) / (ℓ : ℝ) := by
         rw [le_div_iff₀ hℓ_pos]; linarith
       linarith
     rw [mul_assoc, <- hper_eq]
     exact (mul_le_mul_of_nonneg_right hU_ge hper_nn).trans h1
   · 
     apply hall_pts_bound
     intro x
     refine ⟨monoColors, hmono_card, fun z _ hzS _ => ?_⟩
     have hnotm : z.1.side ∉ multiSides := fun hm => hms ⟨z.1.side, hm⟩
     exact Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hzS, hnotm⟩, rfl⟩
 · 
   apply hall_pts_bound
   intro x
   by_cases hex : S_word.Nonempty
   · obtain ⟨z₀, hz₀⟩ := hex
     refine ⟨{z₀.2}, by simp; omega, fun z _ hzS _ => ?_⟩
     simp only [Finset.mem_singleton]
     by_contra hc
     exact hmulti_glob ⟨z, z₀, hzS, hz₀, hc⟩
   · refine ⟨∅, by simp, fun z _ hzS _ => (hex ⟨z, hzS⟩).elim⟩

end

end JSP496

end

section

namespace JSP496

open scoped BigOperators

open scoped Classical

noncomputable section

def qdu {g : qg} {lc : ℕ} {gc : Fin g.b -> ℕ} {r ℓ q : ℕ}
   (H : SimpleGraph (qg.qi g.b lc gc))
   (π : Fin g.t -> g.Pt -> qg.ql g.b lc gc)
   (P : Finset (qak g lc gc r ℓ q)) (p : Fin g.t) (x : g.Pt) : Prop :=
 ∀ M : Finset (qg.qi g.b lc gc), MIS H M ->
   ∃ w ∈ M, (Sum.inl (g.qm p x (π p x) w) : qak g lc gc r ℓ q) ∈ P

private theorem qew {α ι : Type*} [Fintype ι] [DecidableEq α]
   (P : Finset α) (F : ι -> Finset α)
   (hdisj : ∀ a b, a ≠ b -> Disjoint (F a) (F b))
   (hlt : P.card < Fintype.card ι) :
   ∃ a : ι, Disjoint (F a) P := by
 by_contra hall
 push Not at hall
 have hpick : ∀ a : ι, ∃ x, x ∈ F a ∧ x ∈ P := fun a => Finset.not_disjoint_iff.mp (hall a)
 choose f hf using hpick
 have hinj : Function.Injective f := by
   intro a b hab
   by_contra hne
   exact Finset.disjoint_left.mp (hdisj a b hne) (hf a).1 (hab ▸ (hf b).1)
 have hle : (Finset.univ.image f).card <= P.card :=
   Finset.card_le_card fun x hx => by
     obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
     exact (hf a).2
 rw [Finset.card_image_of_injective _ hinj, Finset.card_univ] at hle
 omega

theorem qfv {g : qg} {lc : ℕ} {gc : Fin g.b -> ℕ}
   {r ℓ q : ℕ} [NeZero ℓ]
   (H : SimpleGraph (qg.qi g.b lc gc))
   (π : Fin g.t -> g.Pt -> qg.ql g.b lc gc)
   (G_grid : SimpleGraph (g.qh lc gc))
   (hsep : ∀ {p : Fin g.t} {x₁ x₂ : g.Pt}, g.isBlock p x₁ -> g.isBlock p x₂ ->
     ∀ w₁ w₂ : qg.qi g.b lc gc,
       G_grid.Adj (g.qm p x₁ (π p x₁) w₁) (g.qm p x₂ (π p x₂) w₂) ↔
         x₁ = x₂ ∧ H.Adj w₁ w₂)
   (grp : qbq g r ℓ) (d0 : ℕ)
   (P : Finset (qak g lc gc r ℓ q))
   (GoodP : Finset (Fin g.t))
   (hgood : ∀ p ∈ GoodP,
     (Finset.univ.filter fun i : Fin r =>
       ∃ α : ZMod ℓ, qdu H π P p (grp.pt p i α)).card <= d0)
   (hlt : P.card < GoodP.card * ℓ ^ r * q) :
   ∃ S : Finset (qak g lc gc r ℓ q),
     MIS (q7 G_grid grp d0) S ∧ Disjoint S P := by
 have hb2 : 2 <= g.b := by have := g.hb; omega
 let bad (p : Fin g.t) : Finset (Fin r) :=
   Finset.univ.filter fun i : Fin r => ∃ α : ZMod ℓ, qdu H π P p (grp.pt p i α)
 let tupleName (p : Fin g.t) (y : Word r ℓ) (k : Fin q) (j : ZMod ℓ) : qav g.t r ℓ q :=
   ⟨p, j, qax (bad p) y j, k⟩
 let tupleVerts (idx : {p : Fin g.t // p ∈ GoodP} × Word r ℓ × Fin q) :
     Finset (qak g lc gc r ℓ q) :=
   (Finset.univ : Finset (ZMod ℓ × Fin g.b)).image fun jc =>
     Sum.inr (tupleName idx.1.1 idx.2.1 idx.2.2 jc.1, jc.2)
 have hdisj : ∀ a b, a ≠ b -> Disjoint (tupleVerts a) (tupleVerts b) := by
   rintro ⟨⟨p₁, _⟩, y₁, k₁⟩ ⟨⟨p₂, _⟩, y₂, k₂⟩ hne
   rw [Finset.disjoint_left]
   intro v hv₁ hv₂
   obtain ⟨⟨j₁, c₁⟩, _, rfl⟩ := Finset.mem_image.mp hv₁
   obtain ⟨⟨j₂, c₂⟩, _, heq⟩ := Finset.mem_image.mp hv₂
   simp only [Sum.inr.injEq, Prod.mk.injEq, tupleName, qav.mk.injEq] at heq
   rcases heq with ⟨⟨rfl, rfl, hw, rfl⟩, rfl⟩
   have hy : y₁ = y₂ := (qhb (bad p₂) j₂).1 hw.symm
   subst hy
   exact hne rfl
 have hcard_idx : Fintype.card ({p : Fin g.t // p ∈ GoodP} × Word r ℓ × Fin q) =
     GoodP.card * ℓ ^ r * q := by
   simp only [Fintype.card_prod, Fintype.card_coe, Word, Fintype.card_pi, ZMod.card,
     Finset.prod_const, Finset.card_univ, Fintype.card_fin]
   ring
 obtain ⟨⟨⟨p, hp⟩, y, k⟩, htuple_disj⟩ :=
   qew P tupleVerts hdisj (hcard_idx.symm ▸ hlt)
 let nm : ZMod ℓ -> qav g.t r ℓ q := tupleName p y k
 have hnm_notP : ∀ (j : ZMod ℓ) (c : Fin g.b),
     (Sum.inr (nm j, c) : qak g lc gc r ℓ q) ∉ P := fun j c =>
   Finset.disjoint_left.mp htuple_disj
     (Finset.mem_image.mpr ⟨(j, c), Finset.mem_univ _, rfl⟩)

 let retainedPairs : Finset (Fin r × ZMod ℓ) :=
   Finset.univ.filter fun ia => ia.1 ∉ bad p ∧ ia.2 ≠ y ia.1
 have hloc_ex : ∀ ia : {ia : Fin r × ZMod ℓ // ia ∈ retainedPairs},
     ∃ M : Finset (qg.qi g.b lc gc), MIS H M ∧
       ∀ w ∈ M, (Sum.inl (g.qm p (grp.pt p ia.1.1 ia.1.2)
         (π p (grp.pt p ia.1.1 ia.1.2)) w) : qak g lc gc r ℓ q) ∉ P := by
   rintro ⟨⟨i, α⟩, hia⟩
   have hi : i ∉ bad p := (Finset.mem_filter.mp hia).2.1
   have hnh : ¬ qdu H π P p (grp.pt p i α) :=
     fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, α, h⟩)
   unfold qdu at hnh
   push Not at hnh
   exact hnh
 choose Mloc hMloc_mis hMloc_notP using hloc_ex
 let W_sel : Finset (qak g lc gc r ℓ q) := tupleVerts (⟨p, hp⟩, y, k)
 let blockVerts (ia : {ia : Fin r × ZMod ℓ // ia ∈ retainedPairs}) :
     Finset (qak g lc gc r ℓ q) :=
   (Mloc ia).image fun w =>
     Sum.inl (g.qm p (grp.pt p ia.1.1 ia.1.2) (π p (grp.pt p ia.1.1 ia.1.2)) w)
 let G_sel : Finset (qak g lc gc r ℓ q) := Finset.univ.biUnion blockVerts
 refine ⟨W_sel ∪ G_sel, ⟨?_, ?_⟩, ?_⟩
 · 
   have hW_ind : ∀ u ∈ W_sel, ∀ v ∈ W_sel, ¬ (q7 G_grid grp d0).Adj u v := by
     intro u hu v hv hadj
     obtain ⟨⟨j₁, c₁⟩, _, rfl⟩ := Finset.mem_image.mp hu
     obtain ⟨⟨j₂, c₂⟩, _, rfl⟩ := Finset.mem_image.mp hv
     rcases hadj with ⟨_, hne, hnot⟩
     by_cases hjj : j₁ = j₂
     · subst hjj; exact hne rfl
     · apply hnot
       refine ⟨rfl, hjj, ?_⟩
       exact (Finset.card_le_card (qh2 (bad p) y j₁ j₂)).trans (hgood p hp)
   have hG_ind : ∀ u ∈ G_sel, ∀ v ∈ G_sel, ¬ (q7 G_grid grp d0).Adj u v := by
     intro u hu v hv hadj
     obtain ⟨ia₁, _, hu₁⟩ := Finset.mem_biUnion.mp hu
     obtain ⟨ia₂, _, hv₂⟩ := Finset.mem_biUnion.mp hv
     obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_image.mp hu₁
     obtain ⟨w₂, hw₂, rfl⟩ := Finset.mem_image.mp hv₂
     obtain ⟨hpt, hHadj⟩ := (hsep (grp.isBlock p ia₁.1.1 ia₁.1.2)
       (grp.isBlock p ia₂.1.1 ia₂.1.2) w₁ w₂).mp hadj
     have ⟨ei, eα⟩ := grp.inj p ia₁.1.1 ia₁.1.2 ia₂.1.1 ia₂.1.2 hpt
     have eia : ia₁ = ia₂ := Subtype.ext (Prod.ext ei eα)
     subst eia
     exact (hMloc_mis ia₁).1 w₁ hw₁ w₂ hw₂ hHadj
   have hWG_ind : ∀ u ∈ W_sel, ∀ v ∈ G_sel, ¬ (q7 G_grid grp d0).Adj u v := by
     intro u hu v hv hadj
     obtain ⟨⟨j, c⟩, _, rfl⟩ := Finset.mem_image.mp hu
     obtain ⟨ia, _, hv'⟩ := Finset.mem_biUnion.mp hv
     obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hv'
     have hia := (Finset.mem_filter.mp ia.2).2
     have hret : retains grp p (qax (bad p) y j)
         (g.qm p (grp.pt p ia.1.1 ia.1.2) (π p (grp.pt p ia.1.1 ia.1.2)) w) := by
       refine ⟨ia.1.1, ia.1.2, ?_,
         g.qag (grp.isBlock p ia.1.1 ia.1.2) _ w⟩
       simpa [qax, hia.1] using hia.2
     cases hbe : g.qm p (grp.pt p ia.1.1 ia.1.2) (π p (grp.pt p ia.1.1 ia.1.2)) w with
     | leaf x cv idx =>
       rw [hbe] at hret
       exact (by simpa [q7, hbe, qc3, tupleName] using hadj :
         cv = c ∧ ¬ retains grp p (qax (bad p) y j) (.leaf x cv idx)).2 hret
     | guard cv yv kv idx =>
       rw [hbe] at hret
       exact (by simpa [q7, hbe, qc3, tupleName] using hadj :
         cv ≠ c ∧ ¬ retains grp p (qax (bad p) y j) (.guard cv yv kv idx)).2 hret
   intro u hu v hv hadj
   rcases Finset.mem_union.mp hu with huW | huG <;>
     rcases Finset.mem_union.mp hv with hvW | hvG
   · exact hW_ind u huW v hvW hadj
   · exact hWG_ind u huW v hvG hadj
   · exact hWG_ind v hvW u huG hadj.symm
   · exact hG_ind u huG v hvG hadj
 · 
   intro u hu
   rcases u with v | ⟨nm', c'⟩
   · by_cases hret : ∃ (i : Fin r) (α : ZMod ℓ),
         i ∉ bad p ∧ α ≠ y i ∧ g.inBlock p (grp.pt p i α) v
     · obtain ⟨i, α, hi, hα, hin⟩ := hret
       let ia : {ia : Fin r × ZMod ℓ // ia ∈ retainedPairs} :=
         ⟨(i, α), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hα⟩⟩
       obtain ⟨w, hw_eq⟩ := g.qdl (π p (grp.pt p i α)) hin
       have hw_notM : w ∉ Mloc ia := fun hwM => hu <| Finset.mem_union_right _ <|
         Finset.mem_biUnion.mpr ⟨ia, Finset.mem_univ _,
           Finset.mem_image.mpr ⟨w, hwM, hw_eq ▸ rfl⟩⟩
       obtain ⟨w', hw'M, hHadj⟩ := (hMloc_mis ia).2 w hw_notM
       refine ⟨Sum.inl (g.qm p (grp.pt p i α) (π p (grp.pt p i α)) w'),
         Finset.mem_union_right _ <| Finset.mem_biUnion.mpr ⟨ia, Finset.mem_univ _,
           Finset.mem_image.mpr ⟨w', hw'M, rfl⟩⟩, ?_⟩
       rw [<- hw_eq]
       exact (hsep (grp.isBlock p i α) (grp.isBlock p i α) w' w).mpr ⟨rfl, hHadj⟩
     · have hrej : ∃ j : ZMod ℓ, ¬ retains grp p (qax (bad p) y j) v := by
         by_cases hbad_v : ∃ (i : Fin r) (α : ZMod ℓ), i ∈ bad p ∧ g.inBlock p (grp.pt p i α) v
         · obtain ⟨i, α, hi, hin⟩ := hbad_v
           obtain ⟨j, hj⟩ := (qf1 (bad p) y i hi).2 α
           refine ⟨j, ?_⟩
           rintro ⟨i', α', hne, hin'⟩
           have hpt := g.qcr hin hin'
           obtain ⟨rfl, rfl⟩ := grp.inj p i α i' α' hpt
           exact hne hj.symm
         · refine ⟨0, ?_⟩
           rintro ⟨i, α, hne, hin⟩
           have hi : i ∉ bad p := fun hib => hbad_v ⟨i, α, hib, hin⟩
           have hα : α ≠ y i := by simpa [qax, hi] using hne
           exact hret ⟨i, α, hi, hα, hin⟩
       obtain ⟨j, hj⟩ := hrej
       cases v with
       | leaf x cv idx =>
         exact ⟨Sum.inr (nm j, cv),
           Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(j, cv), Finset.mem_univ _, rfl⟩),
           rfl, hj⟩
       | guard cv yv kv idx =>
         obtain ⟨c, hc⟩ := qf3 hb2 cv
         exact ⟨Sum.inr (nm j, c),
           Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(j, c), Finset.mem_univ _, rfl⟩),
           hc.symm, hj⟩
   · obtain ⟨c, hc⟩ := qf3 hb2 c'
     by_cases hpp : nm'.place = p
     · refine ⟨Sum.inr (nm nm'.side, c),
         Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(nm'.side, c), Finset.mem_univ _, rfl⟩),
         hc, ?_, ?_⟩
       · intro heq
         apply hu
         refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(nm'.side, c'), Finset.mem_univ _, ?_⟩)
         exact congrArg Sum.inr (Prod.ext heq rfl)
       · rintro ⟨_, hsne, _⟩
         exact hsne rfl
     · refine ⟨Sum.inr (nm 0, c),
         Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(0, c), Finset.mem_univ _, rfl⟩),
         hc, fun heq => hpp (congrArg qav.place heq).symm,
         fun ⟨hpeq, _, _⟩ => hpp hpeq.symm⟩
 · 
   rw [Finset.disjoint_union_left]
   refine ⟨htuple_disj, Finset.disjoint_left.mpr ?_⟩
   intro v hv
   obtain ⟨ia, _, hv'⟩ := Finset.mem_biUnion.mp hv
   obtain ⟨w, hwM, rfl⟩ := Finset.mem_image.mp hv'
   exact hMloc_notP ia w hwM

end

end JSP496

end

section

namespace JSP496

open Filter
open scoped BigOperators

open scoped Classical

noncomputable section

private theorem qay {x y : ℝ} (hx : 0 <= x) (hy : 0 <= y) :
   1 - (x + y) <= (1 - x) * (1 - y) := by
 nlinarith only [mul_nonneg hx hy]

private theorem qho {α β : Type*} {G : SimpleGraph β} {s : ℕ}
   (e : α ≃ β) (h : qbe G s) : qbe (G.comap e) s := by
 obtain ⟨col, hcol⟩ := h
 exact ⟨col ∘ e, fun u v huv => hcol (e u) (e v) huv⟩

private theorem qg7 {α β : Type*} [DecidableEq α] [DecidableEq β]
   {G : SimpleGraph β} (e : α ≃ β) (S : Finset α) :
   MIS (G.comap e) S ↔ MIS G (S.map e.toEmbedding) := by
 constructor
 · rintro ⟨hI, hM⟩
   refine ⟨?_, ?_⟩
   · intro a ha b hb hab
     obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ha
     obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hb
     exact hI u hu v hv hab
   · intro b hb
     have hu : e.symm b ∉ S := fun h =>
       hb (Finset.mem_map.mpr ⟨e.symm b, h, by simp⟩)
     obtain ⟨v, hv, hvb⟩ := hM (e.symm b) hu
     refine ⟨e v, Finset.mem_map.mpr ⟨v, hv, rfl⟩, ?_⟩
     simpa using hvb
 · rintro ⟨hI, hM⟩
   refine ⟨?_, ?_⟩
   · intro u hu v hv huv
     exact hI (e u) (Finset.mem_map_of_mem _ hu) (e v) (Finset.mem_map_of_mem _ hv) huv
   · intro u hu
     have heu : e u ∉ S.map e.toEmbedding := fun h => by
       obtain ⟨v, hv, hve⟩ := Finset.mem_map.mp h
       exact hu (e.injective hve ▸ hv)
     obtain ⟨b, hb, hbu⟩ := hM (e u) heu
     obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hb
     exact ⟨v, hv, hbu⟩

private theorem qjb {α β : Type*} {G : SimpleGraph β} {r : ℝ}
   (e : α ≃ β) (h : qbk G r) : qbk (G.comap e) r := by
 intro S hS
 have hm : MIS G (S.map e.toEmbedding) := (qg7 e S).mp hS
 simpa [Finset.card_map] using h _ hm

private theorem qi9 {α β : Type*} {G : SimpleGraph β} {r : ℝ}
   (e : α ≃ β) (h : qcn G r) : qcn (G.comap e) r := by
 intro T hT
 have hT' : Hits G (T.map e.toEmbedding) := by
   intro S hS
   have hpre : MIS (G.comap e) (S.map e.symm.toEmbedding) := by
     rw [qg7]
     convert hS using 1
     ext b; simp
   obtain ⟨u, hu, huT⟩ := hT _ hpre
   obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hu
   exact ⟨b, hb, Finset.mem_map.mpr ⟨e.symm b, huT, by simp⟩⟩
 simpa [Finset.card_map] using h _ hT'

private theorem qjq {b ℓ M a r lc n : ℕ} {X c : ℝ}
   (hb : 1000 <= b) (hℓ_ge : 2 <= ℓ) (hℓ_sq : ℓ ^ 2 <= b)
   (hc : 0 < c) (hc_bound : c <= 1 - 100 / (ℓ : ℝ))
   (hM_pos : 0 < M) (hX_pos : 0 < X)
   (hX_eq : X = (1 - 1 / (b : ℝ)) * (n : ℝ) / ((b : ℝ) * (M : ℝ)))
   (hr_eq : r = a / ℓ)
   (ha_frac : (1 - 4 / (b : ℝ)) * (M : ℝ) <= (a : ℝ))
   (ha_large : 16 * b * ℓ ^ 3 <= a)
   (hblc : (1 - 1 / (b : ℝ) ^ 10) * (b : ℝ) * X <= ((b * lc : ℕ) : ℝ)) :
   c * (n : ℝ) <=
     ((r : ℝ) - (r : ℝ) / (ℓ : ℝ)) * ((ℓ : ℝ) - 1) *
       (1 - (16 + (ℓ : ℝ)) / (b : ℝ)) * ((b : ℝ) * (lc : ℝ)) := by
 have hbR : (1000 : ℝ) <= (b : ℝ) := by exact_mod_cast hb
 have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith only [hbR]
 have hb1 : (1 : ℝ) <= (b : ℝ) := by linarith only [hbR]
 have hℓR : (2 : ℝ) <= (ℓ : ℝ) := by exact_mod_cast hℓ_ge
 have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by linarith only [hℓR]
 have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
 have hℓ_sqR : (ℓ : ℝ) ^ 2 <= (b : ℝ) := by exact_mod_cast hℓ_sq
 have hℓ_le_b : (ℓ : ℝ) <= (b : ℝ) := by nlinarith only [hℓR, hℓ_sqR]
 have hinv_b : 1 / (b : ℝ) <= 1 / (ℓ : ℝ) :=
   one_div_le_one_div_of_le hℓ_pos hℓ_le_b
 have hinv_b10 : 1 / (b : ℝ) ^ 10 <= 1 / (ℓ : ℝ) :=
   (one_div_le_one_div_of_le hb_pos (by
     simpa using pow_le_pow_right₀ hb1 (show 1 <= 10 by norm_num))).trans hinv_b
 have hℓ_div_b : (ℓ : ℝ) / (b : ℝ) <= 1 / (ℓ : ℝ) := by
   rw [div_le_div_iff₀ hb_pos hℓ_pos, one_mul, <- sq]; exact hℓ_sqR
 have hinv_ℓ : 1 / (ℓ : ℝ) <= 1 / 2 := one_div_le_one_div_of_le (by norm_num) hℓR

 have ha_mod : a < r * ℓ + ℓ := by
   rw [hr_eq, mul_comm]; exact Nat.lt_mul_div_succ a (by omega)
 have hℓ2_le_a : ℓ ^ 2 <= a := by
   have : 1 <= 16 * b * ℓ := Nat.one_le_iff_ne_zero.mpr (by positivity)
   calc ℓ ^ 2 = 1 * ℓ ^ 2 := (one_mul _).symm
     _ <= (16 * b * ℓ) * ℓ ^ 2 := Nat.mul_le_mul_right _ this
     _ = 16 * b * ℓ ^ 3 := by ring
     _ <= a := ha_large
 have hℓ2_le_aR : (ℓ : ℝ) ^ 2 <= (a : ℝ) := by exact_mod_cast hℓ2_le_a
 have hrℓ_ge : (1 - 1 / (ℓ : ℝ)) * (a : ℝ) <= (r : ℝ) * (ℓ : ℝ) := by
   have h1 : (a : ℝ) - (ℓ : ℝ) <= (r : ℝ) * (ℓ : ℝ) := by
     have : (a : ℝ) <= (r : ℝ) * (ℓ : ℝ) + (ℓ : ℝ) := by exact_mod_cast ha_mod.le
     linarith only [this]
   have h2 : (ℓ : ℝ) <= (a : ℝ) / (ℓ : ℝ) := by
     rw [le_div_iff₀ hℓ_pos, <- sq]; exact hℓ2_le_aR
   linarith only [h1, h2, show (1 - 1 / (ℓ : ℝ)) * (a : ℝ) = (a : ℝ) - (a : ℝ) / (ℓ : ℝ) by ring]

 have hf1_eq : ((r : ℝ) - (r : ℝ) / (ℓ : ℝ)) * ((ℓ : ℝ) - 1) =
     (r : ℝ) * (ℓ : ℝ) * (1 - 1 / (ℓ : ℝ)) ^ 2 := by
   field_simp
 have h3ℓ : 1 - 3 / (ℓ : ℝ) <= (1 - 1 / (ℓ : ℝ)) * (1 - 1 / (ℓ : ℝ)) ^ 2 := by
   have h1 := qay (x := 1 / (ℓ : ℝ)) (y := 1 / (ℓ : ℝ))
     (by positivity) (by positivity)
   have h2 : 1 - 2 / (ℓ : ℝ) <= (1 - 1 / (ℓ : ℝ)) ^ 2 := by
     rw [sq]; linarith only [h1, show 1 / (ℓ : ℝ) + 1 / (ℓ : ℝ) = 2 / (ℓ : ℝ) by ring]
   have h3 := qay (x := 1 / (ℓ : ℝ)) (y := 2 / (ℓ : ℝ))
     (by positivity) (by positivity)
   have h4 : (1 - 1 / (ℓ : ℝ)) * (1 - 2 / (ℓ : ℝ)) <=
       (1 - 1 / (ℓ : ℝ)) * (1 - 1 / (ℓ : ℝ)) ^ 2 :=
     mul_le_mul_of_nonneg_left h2 (by linarith only [hinv_ℓ])
   linarith only [h3, h4, show 1 / (ℓ : ℝ) + 2 / (ℓ : ℝ) = 3 / (ℓ : ℝ) by ring]
 have ha_nn : (0 : ℝ) <= (a : ℝ) := Nat.cast_nonneg a
 have h16_nn : 0 <= 1 - (16 + (ℓ : ℝ)) / (b : ℝ) := by
   rw [sub_nonneg, div_le_one hb_pos]
   have h16 : (16 : ℝ) <= (b : ℝ) / 2 := by linarith only [hbR]
   have hℓ_half : (ℓ : ℝ) <= (b : ℝ) / 2 := by nlinarith only [hℓR, hℓ_sqR]
   linarith only [h16, hℓ_half]
 have h3ℓ_nn : 0 <= 1 - 100 / (ℓ : ℝ) := by linarith only [hc, hc_bound]

 have h_a_bound : (1 - 3 / (ℓ : ℝ)) * (1 - 4 / (b : ℝ)) * (M : ℝ) <=
     ((r : ℝ) - (r : ℝ) / (ℓ : ℝ)) * ((ℓ : ℝ) - 1) := by
   rw [hf1_eq]
   have hsub : (1 - 3 / (ℓ : ℝ)) * (a : ℝ) <= (r : ℝ) * (ℓ : ℝ) * (1 - 1 / (ℓ : ℝ)) ^ 2 := by
     calc (1 - 3 / (ℓ : ℝ)) * (a : ℝ)
         <= ((1 - 1 / (ℓ : ℝ)) * (1 - 1 / (ℓ : ℝ)) ^ 2) * (a : ℝ) :=
           mul_le_mul_of_nonneg_right h3ℓ ha_nn
       _ = (1 - 1 / (ℓ : ℝ)) * (a : ℝ) * (1 - 1 / (ℓ : ℝ)) ^ 2 := by ring
       _ <= (r : ℝ) * (ℓ : ℝ) * (1 - 1 / (ℓ : ℝ)) ^ 2 :=
           mul_le_mul_of_nonneg_right hrℓ_ge (sq_nonneg _)
   have h3_le : 1 - 100 / (ℓ : ℝ) <= 1 - 3 / (ℓ : ℝ) := by
     have : 3 / (ℓ : ℝ) <= 100 / (ℓ : ℝ) :=
       div_le_div_of_nonneg_right (by norm_num) hℓ_pos.le
     linarith only [this]
   calc (1 - 3 / (ℓ : ℝ)) * (1 - 4 / (b : ℝ)) * (M : ℝ)
       = (1 - 3 / (ℓ : ℝ)) * ((1 - 4 / (b : ℝ)) * (M : ℝ)) := by ring
     _ <= (1 - 3 / (ℓ : ℝ)) * (a : ℝ) :=
         mul_le_mul_of_nonneg_left ha_frac (by linarith only [h3ℓ_nn, h3_le])
     _ <= (r : ℝ) * (ℓ : ℝ) * (1 - 1 / (ℓ : ℝ)) ^ 2 := hsub
 have hbMX : (b : ℝ) * (M : ℝ) * X = (1 - 1 / (b : ℝ)) * (n : ℝ) := by
   rw [hX_eq]; field_simp
 have h4b_nn : 0 <= 1 - 4 / (b : ℝ) := by
   rw [sub_nonneg, div_le_one hb_pos]; linarith only [hbR]
 have hb10_nn : 0 <= 1 - 1 / (b : ℝ) ^ 10 := by
   rw [sub_nonneg, div_le_one (by positivity)]; exact one_le_pow₀ hb1
 have h1b_nn : 0 <= 1 - 1 / (b : ℝ) := by
   rw [sub_nonneg, div_le_one hb_pos]; exact hb1
 have hblc' : (1 - 1 / (b : ℝ) ^ 10) * (b : ℝ) * X <= (b : ℝ) * (lc : ℝ) := by
   simpa [Nat.cast_mul] using hblc
 have h3_nn : 0 <= 1 - 3 / (ℓ : ℝ) := by
   have : 3 / (ℓ : ℝ) <= 100 / (ℓ : ℝ) := div_le_div_of_nonneg_right (by norm_num) hℓ_pos.le
   linarith only [h3ℓ_nn, this]
 have hprod_ge : c <= (1 - 3 / (ℓ : ℝ)) * (1 - 4 / (b : ℝ)) *
     (1 - (16 + (ℓ : ℝ)) / (b : ℝ)) * (1 - 1 / (b : ℝ) ^ 10) * (1 - 1 / (b : ℝ)) := by
   have p1 := qay (x := 3 / (ℓ : ℝ)) (y := 4 / (b : ℝ))
     (by positivity) (by positivity)
   have p2 := (qay (x := 3 / (ℓ : ℝ) + 4 / (b : ℝ))
       (y := (16 + (ℓ : ℝ)) / (b : ℝ)) (by positivity) (by positivity)).trans
     (mul_le_mul_of_nonneg_right p1 h16_nn)
   have p3 := (qay
       (x := 3 / (ℓ : ℝ) + 4 / (b : ℝ) + (16 + (ℓ : ℝ)) / (b : ℝ))
       (y := 1 / (b : ℝ) ^ 10) (by positivity) (by positivity)).trans
     (mul_le_mul_of_nonneg_right p2 hb10_nn)
   have p4 := (qay
       (x := 3 / (ℓ : ℝ) + 4 / (b : ℝ) + (16 + (ℓ : ℝ)) / (b : ℝ) + 1 / (b : ℝ) ^ 10)
       (y := 1 / (b : ℝ)) (by positivity) (by positivity)).trans
     (mul_le_mul_of_nonneg_right p3 h1b_nn)
   have hsum : 3 / (ℓ : ℝ) + 4 / (b : ℝ) + (16 + (ℓ : ℝ)) / (b : ℝ) +
       1 / (b : ℝ) ^ 10 + 1 / (b : ℝ) <= 100 / (ℓ : ℝ) := by
     have heq : (16 + (ℓ : ℝ)) / (b : ℝ) = 16 / (b : ℝ) + (ℓ : ℝ) / (b : ℝ) := add_div _ _ _
     rw [heq]
     linarith only [hinv_b, hinv_b10, hℓ_div_b, hℓ_pos,
       show 4 / (b : ℝ) = 4 * (1 / (b : ℝ)) by ring,
       show 16 / (b : ℝ) = 16 * (1 / (b : ℝ)) by ring,
       show 3 / (ℓ : ℝ) = 3 * (1 / (ℓ : ℝ)) by ring,
       show 100 / (ℓ : ℝ) = 100 * (1 / (ℓ : ℝ)) by ring,
       show (0 : ℝ) <= 1 / (ℓ : ℝ) by positivity]
   linarith only [hc_bound, hsum, p4]
 have h1 : (1 - 3 / (ℓ : ℝ)) * (1 - 4 / (b : ℝ)) * (M : ℝ) *
       (1 - (16 + (ℓ : ℝ)) / (b : ℝ)) <=
     ((r : ℝ) - (r : ℝ) / (ℓ : ℝ)) * ((ℓ : ℝ) - 1) * (1 - (16 + (ℓ : ℝ)) / (b : ℝ)) :=
   mul_le_mul_of_nonneg_right h_a_bound h16_nn
 have h2 : (1 - 3 / (ℓ : ℝ)) * (1 - 4 / (b : ℝ)) * (1 - (16 + (ℓ : ℝ)) / (b : ℝ)) *
       (1 - 1 / (b : ℝ) ^ 10) * ((b : ℝ) * (M : ℝ) * X) <=
     ((r : ℝ) - (r : ℝ) / (ℓ : ℝ)) * ((ℓ : ℝ) - 1) *
       (1 - (16 + (ℓ : ℝ)) / (b : ℝ)) * ((b : ℝ) * (lc : ℝ)) := by
   have hlhs : (1 - 3 / (ℓ : ℝ)) * (1 - 4 / (b : ℝ)) * (1 - (16 + (ℓ : ℝ)) / (b : ℝ)) *
         (1 - 1 / (b : ℝ) ^ 10) * ((b : ℝ) * (M : ℝ) * X) =
       ((1 - 3 / (ℓ : ℝ)) * (1 - 4 / (b : ℝ)) * (M : ℝ) * (1 - (16 + (ℓ : ℝ)) / (b : ℝ))) *
         ((1 - 1 / (b : ℝ) ^ 10) * (b : ℝ) * X) := by ring
   rw [hlhs]
   exact mul_le_mul h1 hblc' (mul_nonneg (mul_nonneg hb10_nn hb_pos.le) hX_pos.le)
     ((mul_nonneg (mul_nonneg (mul_nonneg h3_nn h4b_nn) hMR.le) h16_nn).trans h1)
 rw [hbMX] at h2
 calc c * (n : ℝ)
     <= ((1 - 3 / (ℓ : ℝ)) * (1 - 4 / (b : ℝ)) * (1 - (16 + (ℓ : ℝ)) / (b : ℝ)) *
         (1 - 1 / (b : ℝ) ^ 10) * (1 - 1 / (b : ℝ))) * (n : ℝ) :=
       mul_le_mul_of_nonneg_right hprod_ge (Nat.cast_nonneg n)
   _ = (1 - 3 / (ℓ : ℝ)) * (1 - 4 / (b : ℝ)) * (1 - (16 + (ℓ : ℝ)) / (b : ℝ)) *
         (1 - 1 / (b : ℝ) ^ 10) * ((1 - 1 / (b : ℝ)) * (n : ℝ)) := by ring
   _ <= _ := h2

theorem qid :
   ∀ c : ℝ, 0 < c -> c < 1 ->
     ∃ (δ : ℝ) (s : ℕ), 0 < δ ∧ 0 < s ∧
       ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
         qbe G s ∧ qbk G (c * (n : ℝ)) ∧ qcn G (δ * (n : ℝ)) := by
 intro c hc hc1
 let B₀ : ℕ := max 1000 ((⌈100 / (1 - c)⌉₊ + 1) ^ 2)
 have hO01 := (qge qjo).and (eventually_ge_atTop B₀)
 obtain ⟨b, ⟨hb1000, ξ, hξ_pos, _, hEv_n⟩, hbB₀⟩ := Filter.Eventually.exists hO01
 have hbR : (1000 : ℝ) <= (b : ℝ) := by exact_mod_cast hb1000
 have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith only [hbR]
 have h1b_pos : 0 < 1 - 1 / (b : ℝ) := by
   have : 1 / (b : ℝ) <= 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith only [hbR])
   linarith only [this]
 let δ : ℝ := min (ξ * (1 - 1 / (b : ℝ)) / (b : ℝ)) ((1 - 1 / (b : ℝ)) / (8 * (b : ℝ) ^ 4))
 have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
 have hℓb_ge : ⌈100 / (1 - c)⌉₊ + 1 <= Nat.sqrt b :=
   Nat.le_sqrt'.mpr ((le_max_right _ _).trans hbB₀)
 have hℓb_pos : (0 : ℝ) < (Nat.sqrt b : ℝ) := by exact_mod_cast (by omega : 0 < Nat.sqrt b)
 have hc_bound : c <= 1 - 100 / (Nat.sqrt b : ℝ) := by
   have h1 : 100 / (1 - c) <= (Nat.sqrt b : ℝ) :=
     (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈100 / (1 - c)⌉₊ <= Nat.sqrt b))
   have h2 : 100 <= (Nat.sqrt b : ℝ) * (1 - c) := (div_le_iff₀ (by linarith only [hc1])).mp h1
   have h3 : 100 / (Nat.sqrt b : ℝ) <= 1 - c := (div_le_iff₀ hℓb_pos).mpr (by linarith only [h2])
   linarith only [h3]
 refine ⟨δ, b + 1, hδ_pos, Nat.succ_pos b, ?_⟩
 filter_upwards [hEv_n] with n ⟨sc, lc, gc, H, π, hHV, hblc_lo, _, _, hHcov, hV_card, hπ⟩
 have : NeZero sc.ℓ := ⟨by have := sc.hℓ_ge; omega⟩
 obtain ⟨grp⟩ := qgx sc.g sc.r sc.ℓ sc.hr_mul_le
 let G_grid := sc.g.qa0 H π
 let G_out := q7 G_grid grp sc.d0 (q := sc.q)
 let N_out : ℕ := Fintype.card (qak sc.g lc gc sc.r sc.ℓ sc.q)
 have hM_pos : 0 < sc.g.M := sc.g.M_pos
 have hMR : (0 : ℝ) < (sc.g.M : ℝ) := Nat.cast_pos.mpr hM_pos
 have hℓ_pos : (0 : ℝ) < (sc.ℓ : ℝ) := Nat.cast_pos.mpr (by have := sc.hℓ_ge; omega)
 have hℓ_sqR : (sc.ℓ : ℝ) ^ 2 <= (b : ℝ) := by exact_mod_cast sc.hℓ_sq
 have hℓ_le_b : (sc.ℓ : ℝ) <= (b : ℝ) := by
   have : (2 : ℝ) <= (sc.ℓ : ℝ) := by exact_mod_cast sc.hℓ_ge
   nlinarith only [this, hℓ_sqR]
 have hbMX : (b : ℝ) * (sc.g.M : ℝ) * sc.X = (1 - 1 / (b : ℝ)) * (n : ℝ) := by
   rw [sc.hX_eq]; field_simp
 have hMX : (sc.g.M : ℝ) * sc.X = (1 - 1 / (b : ℝ)) * (n : ℝ) / (b : ℝ) := by
   rw [sc.hX_eq]; field_simp

 have hN_card_eq : N_out = Fintype.card (sc.g.qh lc gc) +
     sc.g.b * sc.ℓ * sc.g.t * sc.ℓ ^ sc.r * sc.q := by
   simp only [N_out, Fintype.card_sum, Fintype.card_prod, qjn,
     Fintype.card_fin]
   ring
 have hN_pos : 0 < N_out := by
   rw [hN_card_eq, sc.hb_eq]
   have h1 : 0 < b * sc.ℓ * sc.g.t * sc.ℓ ^ sc.r * sc.q := by
     have := sc.ht_pos; have := sc.hℓ_ge; have := sc.hq_pos; positivity
   omega
 have hN_le : N_out <= n := by
   suffices h : (N_out : ℝ) <= (n : ℝ) by exact_mod_cast h
   rw [hN_card_eq, sc.hb_eq]; push_cast
   have hwords : (b : ℝ) * (sc.ℓ : ℝ) * (sc.g.t : ℝ) * (sc.ℓ : ℝ) ^ sc.r * (sc.q : ℝ) <=
       (sc.g.M : ℝ) * sc.X / (b : ℝ) := by
     rw [le_div_iff₀ hb_pos]
     simpa [show (b : ℝ) * (sc.ℓ : ℝ) * (sc.g.t : ℝ) * (sc.ℓ : ℝ) ^ sc.r * (sc.q : ℝ) * (b : ℝ) =
       (b : ℝ) ^ 2 * (sc.ℓ : ℝ) * (sc.g.t : ℝ) * (sc.ℓ : ℝ) ^ sc.r * (sc.q : ℝ) by ring]
       using sc.hq_upper
   have hsum : (Fintype.card (sc.g.qh lc gc) : ℝ) +
         (b : ℝ) * (sc.ℓ : ℝ) * (sc.g.t : ℝ) * (sc.ℓ : ℝ) ^ sc.r * (sc.q : ℝ) <=
       (1 + 67 / (b : ℝ) ^ 2) * (1 - 1 / (b : ℝ)) * (n : ℝ) := by
     calc _ <= (1 + 66 / (b : ℝ) ^ 2) * (b : ℝ) * (sc.g.M : ℝ) * sc.X +
             (sc.g.M : ℝ) * sc.X / (b : ℝ) := add_le_add hV_card hwords
       _ = (1 + 67 / (b : ℝ) ^ 2) * ((b : ℝ) * (sc.g.M : ℝ) * sc.X) := by field_simp; ring
       _ = (1 + 67 / (b : ℝ) ^ 2) * (1 - 1 / (b : ℝ)) * (n : ℝ) := by rw [hbMX]; ring
   have hfac : (1 + 67 / (b : ℝ) ^ 2) * (1 - 1 / (b : ℝ)) <= 1 := by
     have hdiff : 1 - (1 + 67 / (b : ℝ) ^ 2) * (1 - 1 / (b : ℝ)) =
         ((b : ℝ) * ((b : ℝ) - 67) + 67) / (b : ℝ) ^ 3 := by field_simp; ring
     have hnn : 0 <= ((b : ℝ) * ((b : ℝ) - 67) + 67) / (b : ℝ) ^ 3 :=
       div_nonneg (by nlinarith only [hbR]) (by positivity)
     linarith only [hdiff, hnn]
   nlinarith only [hsum, hfac, Nat.cast_nonneg (α := ℝ) n]

 have hleaf_ind : ∀ x₁ c₁ i₁ x₂ c₂ i₂, ¬ G_grid.Adj (.leaf x₁ c₁ i₁) (.leaf x₂ c₂ i₂) :=
   fun x₁ c₁ i₁ x₂ c₂ i₂ => sc.g.qdr hHV π x₁ x₂ c₁ c₂ i₁ i₂
 have hguard_ind : ∀ c y₁ k₁ i₁ y₂ k₂ i₂, ¬ G_grid.Adj (.guard c y₁ k₁ i₁) (.guard c y₂ k₂ i₂) :=
   fun c y₁ k₁ i₁ y₂ k₂ i₂ => sc.g.qct hHV π c y₁ y₂ k₁ k₂ i₁ i₂
 have hMP_out : qbe G_out (b + 1) := by
   obtain ⟨col, hcol⟩ := qf0 G_grid grp sc.d0 (q := sc.q) hleaf_ind hguard_ind
   exact ⟨fun v => (col v).cast (congrArg Nat.succ sc.hb_eq),
     fun u v huv heq => hcol u v huv (Fin.ext (by simpa using congrArg Fin.val heq))⟩

 have hMIS_raw := qjk G_grid grp sc.d0 (q := sc.q) sc.hℓ_ge
   (by
     rw [sc.hb_eq]
     have : (sc.ℓ : ℝ) <= (b : ℝ) / 2 := by
       have h2 : (2 : ℝ) <= (sc.ℓ : ℝ) := by exact_mod_cast sc.hℓ_ge
       nlinarith only [h2, hℓ_sqR]
     exact_mod_cast (by linarith only [this, hbR] : 16 + (sc.ℓ : ℝ) <= (b : ℝ)))
   sc.hd0_mul_le (sc.hr_mul_le.trans sc.ha_le_M)
   hleaf_ind
   (by
     intro I hI hInl x
     have hIg : ∀ u ∈ I, ¬ u.isLeaf := by
       intro u hu hl
       cases u with
       | leaf x' c' i' => exact hInl _ hu x' c' i' rfl
       | guard _ _ _ _ => exact hl
     have heq : (Finset.univ.filter fun ci : Fin sc.g.b × Fin lc =>
         ∃ u ∈ I, G_grid.Adj u (.leaf x ci.1 ci.2)) =
         sc.g.qab H π I x := by
       ext ci
       simp only [qg.qab, Finset.mem_filter, Finset.mem_univ, true_and,
         G_grid]
       exact exists_congr fun u => and_congr_right fun _ => SimpleGraph.adj_comm _ _ _
     rw [heq]
     refine (sc.g.qeb hHV hHcov π hI hIg x).trans ?_
     rw [max_eq_right]
     linarith only [Nat.cast_nonneg (α := ℝ) lc])
 have hMIS_out : qbk G_out (c * (n : ℝ)) := by
   have hfb := qjq hb1000 sc.hℓ_ge sc.hℓ_sq hc
     (by rwa [sc.hℓ_eq] : c <= 1 - 100 / (sc.ℓ : ℝ))
     hM_pos sc.hX_pos sc.hX_eq sc.hr_eq
     (by simpa [sc.hb_eq] using sc.ha_ge_frac) sc.ha_large hblc_lo
   rw [sc.hb_eq] at hMIS_raw
   exact fun S hS => hfb.trans (hMIS_raw S hS)

 have hTau_out : qcn G_out (δ * (n : ℝ)) := by
   intro P hP
   by_contra hlt
   push Not at hlt
   let T : Finset (sc.g.qh lc gc) := Finset.univ.filter fun v => Sum.inl v ∈ P
   have hT_card : T.card <= P.card := by
     have himg : T.image (Sum.inl : sc.g.qh lc gc -> qak sc.g lc gc sc.r sc.ℓ sc.q) ⊆ P := by
       intro u hu
       obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
       exact (Finset.mem_filter.mp hv).2
     rw [<- Finset.card_image_of_injective T (Sum.inl_injective (β := qav sc.g.t sc.r sc.ℓ sc.q × Fin sc.g.b))]
     exact Finset.card_le_card himg
   have hT_le : (T.card : ℝ) <= ξ * (sc.g.M : ℝ) * sc.X := by
     have hδ1 : δ <= ξ * (1 - 1 / (b : ℝ)) / (b : ℝ) := min_le_left _ _
     have h1 : (T.card : ℝ) <= (P.card : ℝ) := by exact_mod_cast hT_card
     have h2 : δ * (n : ℝ) <= ξ * (1 - 1 / (b : ℝ)) / (b : ℝ) * (n : ℝ) :=
       mul_le_mul_of_nonneg_right hδ1 (Nat.cast_nonneg n)
     have h3 : ξ * (1 - 1 / (b : ℝ)) / (b : ℝ) * (n : ℝ) = ξ * (sc.g.M : ℝ) * sc.X := by
       rw [mul_assoc ξ, hMX]; ring
     linarith only [h1, hlt, h2, h3]
   let GoodP : Finset (Fin sc.g.t) := Finset.univ.filter fun p : Fin sc.g.t =>
     (((sc.g.blocks p).filter fun x => qr H p x (π p x) T).card : ℝ) <=
       (sc.g.qa : ℝ) / (4 * (sc.ℓ : ℝ) ^ 3)
   have hGood_card : (sc.g.t : ℝ) / 2 <= (GoodP.card : ℝ) := hπ T hT_le
   have hgood : ∀ p ∈ GoodP,
       (Finset.univ.filter fun i : Fin sc.r =>
         ∃ α : ZMod sc.ℓ, qdu H π P p (grp.pt p i α)).card <= sc.d0 := by
     intro p hp
     let S_bad := Finset.univ.filter fun i : Fin sc.r =>
       ∃ α : ZMod sc.ℓ, qdu H π P p (grp.pt p i α)
     have hpick : ∀ i : {i : Fin sc.r // i ∈ S_bad},
         ∃ α : ZMod sc.ℓ, qdu H π P p (grp.pt p i.1 α) :=
       fun i => (Finset.mem_filter.mp i.2).2
     choose αf hαf using hpick
     let f : {i : Fin sc.r // i ∈ S_bad} -> sc.g.Pt := fun i => grp.pt p i.1 (αf i)
     have hf_inj : Function.Injective f := fun i₁ i₂ heq =>
       Subtype.ext (grp.inj p i₁.1 (αf i₁) i₂.1 (αf i₂) heq).1
     have hf_sub : S_bad.attach.image f ⊆
         (sc.g.blocks p).filter fun x => qr H p x (π p x) T := by
       intro x hx
       obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
       refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
         grp.isBlock p i.1 (αf i)⟩, ?_⟩
       intro M hM
       obtain ⟨w, hwM, hwP⟩ := hαf i M hM
       exact ⟨w, hwM, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwP⟩⟩⟩
     have hle_nat : S_bad.card <=
         ((sc.g.blocks p).filter fun x => qr H p x (π p x) T).card := by
       calc S_bad.card = S_bad.attach.card := Finset.card_attach.symm
         _ = (S_bad.attach.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
         _ <= _ := Finset.card_le_card hf_sub
     have hle_r : (S_bad.card : ℝ) <= (sc.d0 : ℝ) :=
       (by exact_mod_cast hle_nat : (S_bad.card : ℝ) <= _).trans
         ((Finset.mem_filter.mp hp).2.trans sc.hd0_ge_hit)
     exact_mod_cast hle_r
   have hP_lt_nat : P.card < GoodP.card * sc.ℓ ^ sc.r * sc.q := by
     suffices h : (P.card : ℝ) < (GoodP.card : ℝ) * (sc.ℓ : ℝ) ^ sc.r * (sc.q : ℝ) by
       exact_mod_cast h
     have hδ2 : δ <= (1 - 1 / (b : ℝ)) / (8 * (b : ℝ) ^ 4) := min_le_right _ _
     have hstep1 : δ * (n : ℝ) <= (sc.g.M : ℝ) * sc.X / (8 * (b : ℝ) ^ 3) := by
       calc δ * (n : ℝ) <= (1 - 1 / (b : ℝ)) / (8 * (b : ℝ) ^ 4) * (n : ℝ) :=
             mul_le_mul_of_nonneg_right hδ2 (Nat.cast_nonneg n)
         _ = (sc.g.M : ℝ) * sc.X / (8 * (b : ℝ) ^ 3) := by rw [hMX]; field_simp
     have hstep2 : (sc.g.M : ℝ) * sc.X / (8 * (b : ℝ) ^ 3) <=
         (sc.g.M : ℝ) * sc.X / (4 * (b : ℝ) ^ 2 * (sc.ℓ : ℝ)) := by
       apply div_le_div_of_nonneg_left (mul_nonneg hMR.le sc.hX_pos.le) (by positivity)
       nlinarith only [hℓ_le_b, hℓ_pos, show (0 : ℝ) < (b : ℝ) ^ 2 by positivity,
         show (b : ℝ) ^ 3 = (b : ℝ) ^ 2 * (b : ℝ) by ring]
     have hstep3 : (sc.g.M : ℝ) * sc.X / (4 * (b : ℝ) ^ 2 * (sc.ℓ : ℝ)) <=
         ((sc.g.t : ℝ) / 2) * (sc.ℓ : ℝ) ^ sc.r * (sc.q : ℝ) := by
       rw [div_le_iff₀ (by positivity)]
       linarith only [sc.hq_lower,
         show (sc.g.t : ℝ) / 2 * (sc.ℓ : ℝ) ^ sc.r * (sc.q : ℝ) *
           (4 * (b : ℝ) ^ 2 * (sc.ℓ : ℝ)) =
           4 * ((b : ℝ) ^ 2 * (sc.ℓ : ℝ) * (sc.g.t : ℝ) * (sc.ℓ : ℝ) ^ sc.r * (sc.q : ℝ) / 2)
           by ring]
     have hstep4 : ((sc.g.t : ℝ) / 2) * (sc.ℓ : ℝ) ^ sc.r * (sc.q : ℝ) <=
         (GoodP.card : ℝ) * (sc.ℓ : ℝ) ^ sc.r * (sc.q : ℝ) :=
       mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hGood_card (by positivity))
         (by positivity)
     linarith only [hlt, hstep1, hstep2, hstep3, hstep4]
   obtain ⟨S, hS_mis, hS_disj⟩ := qfv H π G_grid
     (fun hx₁ hx₂ w₁ w₂ => sc.g.qdo hHV π hx₁ hx₂ w₁ w₂)
     grp sc.d0 P GoodP hgood hP_lt_nat
   obtain ⟨v, hvS, hvP⟩ := hP S hS_mis
   exact Finset.disjoint_left.mp hS_disj hvS hvP

 let e : Fin N_out ≃ qak sc.g lc gc sc.r sc.ℓ sc.q := (Fintype.equivFin _).symm
 let G₁ : SimpleGraph (Fin N_out) := G_out.comap e
 obtain ⟨G, hG_mis, hG_tau, _, hG_mp⟩ := qh3 G₁ hN_pos hN_le
 exact ⟨G, hG_mp _ (qho e hMP_out),
   hG_mis _ (qjb e hMIS_out),
   (hG_tau _).mp (qi9 e hTau_out)⟩

end

end JSP496

end


theorem OMA.disproof : ¬ (type_of% @Erdos611.erdos_611.parts.i) :=
 JSP496.qh1 (JSP496.qh0 JSP496.qid)
