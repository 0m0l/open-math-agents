import OMAStatements.S_arxiv_2509_18788
import Mathlib

-- Problem: arxiv-2509.18788
-- Credit: @mjkang-estrella

/-!
# The arboreal-gas bunkbed inequality is false

Let `E` be the linear functional on polynomials in edge variables sending a monomial to
`1[u₁ ↔ v₁] - 1[u₁ ↔ v₂]` if its edges form a forest and to `0` otherwise.  Then the difference of the
two sides of the conjecture is `E (∏ₑ (1 + λ Xₑ))`.

The graph: a path `x₀, …, x₁₅` (`u = x₀`, `v = x₁₅`); eight hubs `c₀, …, c₇`; `M` pendant vertices at each hub;
and, for each `k < 16`, `N` vertices adjacent to `xₖ` and to the hub `c_{w k}`, where `w` is the word
`0 1 2 3 4 5 6 7 3 2 1 0 7 6 5 4`.  If the inequality held for all `λ, M, N`, then letting `M → ∞`, then
`N → ∞`, then `λ → 0` would give a nonnegative number, which is computed (by the kernel, with a small verified
transfer-matrix evaluator) to be `-544`.
-/


namespace OMA.Aux_S_arxiv_2509_18788
open Classical MvPolynomial
variable {W : Type}

noncomputable def gr (m : Sym2 W →₀ ℕ) : SimpleGraph W := SimpleGraph.fromEdgeSet {e | m e ≠ 0}
def ok (m : Sym2 W →₀ ℕ) : Prop := (∀ e, m e ≤ 1) ∧ (∀ e, m e ≠ 0 → ¬ e.IsDiag) ∧ (gr m).IsAcyclic
def cn (m : Sym2 W →₀ ℕ) (a b : W) : Prop := (gr m).Reachable a b

lemma gr_add (m : Sym2 W →₀ ℕ) (a b : W) :
    gr (m + Finsupp.single s(a,b) 1) = gr m ⊔ SimpleGraph.edge a b := by
  ext x y
  simp only [gr, SimpleGraph.edge, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_setOf_eq,
    Finsupp.add_apply, Finsupp.single_apply, Set.mem_singleton_iff]
  by_cases h : s(a,b) = s(x,y)
  · rw [if_pos h]; simp [h]
  · rw [if_neg h]; simp [Ne.symm h]

lemma cn_refl (m : Sym2 W →₀ ℕ) (a : W) : cn m a a := SimpleGraph.Reachable.refl _
lemma cn_symm {m : Sym2 W →₀ ℕ} {a b : W} (h : cn m a b) : cn m b a := SimpleGraph.Reachable.symm h
lemma cn_trans {m : Sym2 W →₀ ℕ} {a b c : W} (h : cn m a b) (h' : cn m b c) : cn m a c :=
  SimpleGraph.Reachable.trans h h'

lemma cn_mono {m : Sym2 W →₀ ℕ} (a b : W) {x y : W} (h : cn m x y) :
    cn (m + Finsupp.single s(a,b) 1) x y := by
  unfold cn at *; rw [gr_add]; exact h.mono le_sup_left

lemma cn_new (m : Sym2 W →₀ ℕ) (a b : W) : cn (m + Finsupp.single s(a,b) 1) a b := by
  by_cases h : a = b
  · subst h; exact cn_refl _ _
  unfold cn; rw [gr_add]
  apply SimpleGraph.Adj.reachable
  simp [SimpleGraph.edge, h]

lemma cn_add (m : Sym2 W →₀ ℕ) (a b x y : W) :
    cn (m + Finsupp.single s(a,b) 1) x y ↔
      cn m x y ∨ (cn m x a ∧ cn m b y) ∨ (cn m x b ∧ cn m a y) := by
  constructor
  · intro h
    have key : ∀ u v, (gr (m + Finsupp.single s(a,b) 1)).Adj u v →
        cn m u v ∨ (cn m u a ∧ cn m b v) ∨ (cn m u b ∧ cn m a v) := by
      intro u v huv
      rw [gr_add, SimpleGraph.sup_adj] at huv
      rcases huv with huv | huv
      · exact Or.inl huv.reachable
      · simp only [SimpleGraph.edge, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at huv
        rcases huv with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
        · exact Or.inr (Or.inl ⟨cn_refl _ _, cn_refl _ _⟩)
        · exact Or.inr (Or.inr ⟨cn_refl _ _, cn_refl _ _⟩)
    obtain ⟨p⟩ := h
    induction p with
    | nil => exact Or.inl (cn_refl _ _)
    | cons huv p ih =>
      rcases key _ _ huv with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases ih with h3 | ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact Or.inl (cn_trans h1 h3)
      · exact Or.inr (Or.inl ⟨cn_trans h1 h3, h4⟩)
      · exact Or.inr (Or.inr ⟨cn_trans h1 h3, h4⟩)
      · exact Or.inr (Or.inl ⟨h1, cn_trans h2 h3⟩)
      · exact Or.inr (Or.inl ⟨h1, h4⟩)
      · exact Or.inl (cn_trans h1 h4)
      · exact Or.inr (Or.inr ⟨h1, cn_trans h2 h3⟩)
      · exact Or.inl (cn_trans h1 h4)
      · exact Or.inr (Or.inr ⟨h1, h4⟩)
  · rintro (h | ⟨h, h'⟩ | ⟨h, h'⟩)
    · exact cn_mono _ _ h
    · exact cn_trans (cn_mono _ _ h) (cn_trans (cn_new _ _ _) (cn_mono _ _ h'))
    · exact cn_trans (cn_mono _ _ h) (cn_trans (cn_symm (cn_new _ _ _)) (cn_mono _ _ h'))

lemma ok_add (m : Sym2 W →₀ ℕ) (a b : W) :
    ok (m + Finsupp.single s(a,b) 1) ↔ ok m ∧ ¬ cn m a b := by
  have hval : ∀ e, (m + Finsupp.single s(a,b) 1 : Sym2 W →₀ ℕ) e = m e + if s(a,b) = e then 1 else 0 := by
    intro e; rw [Finsupp.add_apply, Finsupp.single_apply]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hab : a ≠ b := by
      have := h2 s(a,b) (by rw [hval]; simp)
      simpa using this
    have hm0 : m s(a,b) = 0 := by
      have := h1 s(a,b); rw [hval] at this; simp at this; exact this
    rw [gr_add, SimpleGraph.isAcyclic_sup_fromEdgeSet_iff] at h3
    refine ⟨⟨fun e => ?_, fun e he => h2 e ?_, h3.1⟩, fun hc => ?_⟩
    · have := h1 e; rw [hval] at this; omega
    · rw [hval]; omega
    · rcases h3.2 hc with h | h
      · exact hab h
      · simp [gr, hm0] at h
  · rintro ⟨⟨h1, h2, h3⟩, hc⟩
    have hab : a ≠ b := fun h => hc (h ▸ cn_refl _ _)
    have hm0 : m s(a,b) = 0 := by
      by_contra h
      exact hc (SimpleGraph.Adj.reachable (by simp [gr, h, hab]))
    refine ⟨fun e => ?_, fun e he => ?_, ?_⟩
    · rw [hval]; split_ifs with h
      · subst h; omega
      · simpa using h1 e
    · rw [hval] at he
      by_cases h : s(a,b) = e
      · subst h; simpa using hab
      · rw [if_neg h] at he; exact h2 e (by simpa using he)
    · rw [gr_add, SimpleGraph.isAcyclic_sup_fromEdgeSet_iff]
      exact ⟨h3, fun h => absurd h hc⟩

lemma ok_zero : ok (0 : Sym2 W →₀ ℕ) := by
  refine ⟨by simp, by simp, ?_⟩
  have : gr (0 : Sym2 W →₀ ℕ) = ⊥ := by ext; simp [gr]
  rw [this]; exact SimpleGraph.isAcyclic_bot
lemma cn_zero (a b : W) : cn (0 : Sym2 W →₀ ℕ) a b ↔ a = b := by
  have : gr (0 : Sym2 W →₀ ℕ) = ⊥ := by ext; simp [gr]
  unfold cn; rw [this]; simp

/-- induction by adding one edge at a time -/
lemma edge_ind {P : (Sym2 W →₀ ℕ) → Prop} (h0 : P 0)
    (h1 : ∀ m a b, P m → P (m + Finsupp.single s(a,b) 1)) (m) : P m := by
  induction m using Finsupp.induction_linear with
  | zero => exact h0
  | add f g hf hg =>
    clear hf
    -- strengthen
    have : ∀ g : Sym2 W →₀ ℕ, ∀ f, P f → P (f + g) := by
      intro g
      induction g using Finsupp.induction_linear with
      | zero => intro f hf; simpa using hf
      | add g1 g2 h1 h2 => intro f hf; rw [← add_assoc]; exact h2 _ (h1 _ hf)
      | single e n =>
        intro f hf
        induction n with
        | zero => simpa using hf
        | succ n ih =>
          rw [Finsupp.single_add, ← add_assoc]
          induction e using Sym2.ind with
          | _ a b => exact h1 _ _ _ ih
    have h' := this (f + g) 0 h0
    simpa using h'
  | single e n =>
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      rw [Finsupp.single_add]
      induction e using Sym2.ind with
      | _ a b => exact h1 _ _ _ ih

section ev
variable (u v v' : W)
noncomputable def val (m : Sym2 W →₀ ℕ) : ℝ :=
  if ok m then (if cn m u v then 1 else 0) - (if cn m u v' then 1 else 0) else 0

noncomputable def ev : MvPolynomial (Sym2 W) ℝ →ₗ[ℝ] ℝ :=
  (MvPolynomial.basisMonomials (Sym2 W) ℝ).constr ℝ (val u v v')

lemma ev_mon (m : Sym2 W →₀ ℕ) (c : ℝ) : ev u v v' (monomial m c) = c * val u v v' m := by
  have : (monomial m c : MvPolynomial (Sym2 W) ℝ) = c • (MvPolynomial.basisMonomials (Sym2 W) ℝ) m := by
    simp [smul_monomial]
  rw [this, map_smul, ev, Module.Basis.constr_basis, smul_eq_mul]
end ev

/-- the edge variable -/
noncomputable def x (a b : W) : MvPolynomial (Sym2 W) ℝ := X s(a,b)
lemma x_comm (a b : W) : x a b = x b a := by unfold x; rw [Sym2.eq_swap]
lemma mon_x (m : Sym2 W →₀ ℕ) (c : ℝ) (a b : W) :
    monomial m c * x a b = monomial (m + Finsupp.single s(a,b) 1) c := by
  unfold x; rw [X, monomial_mul, mul_one]

/-- linear functionals agreeing on monomials -/
lemma lin_ext {f g : MvPolynomial (Sym2 W) ℝ →ₗ[ℝ] ℝ} (h : ∀ m c, f (monomial m c) = g (monomial m c)) (p) :
    f p = g p := by
  induction p using MvPolynomial.induction_on' with
  | monomial m c => exact h m c
  | add p q hp hq => rw [map_add, map_add, hp, hq]

variable (u v v' : W)

lemma cn_congr_left {m : Sym2 W →₀ ℕ} {a b c : W} (h : cn m a b) : cn m a c ↔ cn m b c :=
  ⟨fun k => cn_trans (cn_symm h) k, fun k => cn_trans h k⟩
lemma cn_congr_right {m : Sym2 W →₀ ℕ} {a b c : W} (h : cn m a b) : cn m c a ↔ cn m c b :=
  ⟨fun k => cn_trans k h, fun k => cn_trans k (cn_symm h)⟩

lemma ev_sq (p : MvPolynomial (Sym2 W) ℝ) (a b : W) : ev u v v' (p * (x a b * x a b)) = 0 := by
  have := lin_ext (f := (ev u v v').comp (LinearMap.mulRight ℝ (x a b * x a b))) (g := 0) (fun m c => by
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.zero_apply]
    rw [← mul_assoc, mon_x, mon_x, ev_mon, val, if_neg, mul_zero]
    rw [ok_add]; exact fun h => h.2 (cn_new _ _ _)) p
  exact this

lemma ev_slide (p : MvPolynomial (Sym2 W) ℝ) (a b c : W) :
    ev u v v' (p * (x a b * x a c)) = ev u v v' (p * (x a b * x b c)) := by
  have := lin_ext (f := (ev u v v').comp (LinearMap.mulRight ℝ (x a b * x a c)))
    (g := (ev u v v').comp (LinearMap.mulRight ℝ (x a b * x b c))) (fun m r => by
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply]
    rw [← mul_assoc, ← mul_assoc, mon_x, mon_x, mon_x, ev_mon, ev_mon]
    congr 1
    have h := cn_new m a b
    generalize m + Finsupp.single s(a,b) 1 = n at h ⊢
    have h1 : ok (n + Finsupp.single s(a,c) 1) ↔ ok (n + Finsupp.single s(b,c) 1) := by
      rw [ok_add, ok_add, cn_congr_left h]
    have h2 : ∀ y z, cn (n + Finsupp.single s(a,c) 1) y z ↔ cn (n + Finsupp.single s(b,c) 1) y z := by
      intro y z; rw [cn_add, cn_add, cn_congr_left h, cn_congr_right h]
    simp only [val, h1, h2]) p
  exact this

/-- polynomials not using the point y -/
def Free (y : W) (p : MvPolynomial (Sym2 W) ℝ) : Prop := p ∈ supported ℝ {e : Sym2 W | y ∉ e}
lemma Free.mul {y : W} {p q} (hp : Free y p) (hq : Free y q) : Free y (p * q) := Subalgebra.mul_mem _ hp hq
lemma Free.add {y : W} {p q} (hp : Free y p) (hq : Free y q) : Free y (p + q) := Subalgebra.add_mem _ hp hq
lemma Free.one {y : W} : Free y 1 := Subalgebra.one_mem _
lemma Free.C {y : W} (c : ℝ) : Free y (C c) := Subalgebra.algebraMap_mem _ c
lemma Free.pow {y : W} {p} (hp : Free y p) (n : ℕ) : Free y (p ^ n) := Subalgebra.pow_mem _ hp n
lemma Free.prod {y : W} {ι : Type*} {s : Finset ι} {f : ι → _} (h : ∀ i ∈ s, Free y (f i)) :
    Free y (∏ i ∈ s, f i) := Subalgebra.prod_mem _ h
lemma Free.x {y a b : W} (ha : y ≠ a) (hb : y ≠ b) : Free y (x a b) := by
  unfold OMA.Aux_S_arxiv_2509_18788.x Free; exact X_mem_supported.2 (by simp [ha, hb])

lemma iso_mon {y : W} (m : Sym2 W →₀ ℕ) : (∀ e, m e ≠ 0 → y ∉ e) → ∀ a, cn m a y → a = y := by
  induction m using edge_ind with
  | h0 => intro _ a h; exact (cn_zero _ _).1 h
  | h1 m a b ih =>
    intro h c hc
    have hm : ∀ e, m e ≠ 0 → y ∉ e := fun e he => h e (by rw [Finsupp.add_apply]; omega)
    have hab := h s(a,b) (by simp)
    simp only [Sym2.mem_iff, not_or] at hab
    rcases (cn_add _ _ _ _ _).1 hc with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ih hm _ h1
    · exact absurd (ih hm _ h2).symm hab.2
    · exact absurd (ih hm _ h2).symm hab.1

lemma free_ind {y : W} {f g : MvPolynomial (Sym2 W) ℝ →ₗ[ℝ] ℝ}
    (h : ∀ m c, (∀ e, m e ≠ 0 → y ∉ e) → f (monomial m c) = g (monomial m c)) {p} (hp : Free y p) : f p = g p := by
  unfold Free at hp
  rw [mem_supported] at hp
  rw [p.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm => h m _ fun e he => ?_
  exact hp (by simpa using (mem_vars e).2 ⟨m, hm, by simpa using he⟩)

lemma ev_leaf {y : W} {p : MvPolynomial (Sym2 W) ℝ} (hp : Free y p) {a : W} (ha : a ≠ y)
    (hu : u ≠ y) (hv : v ≠ y) (hv' : v' ≠ y) : ev u v v' (p * x a y) = ev u v v' p := by
  have := free_ind (y := y) (f := (ev u v v').comp (LinearMap.mulRight ℝ (x a y)))
    (g := ev u v v') (fun m r hm => by
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply]
    rw [mon_x, ev_mon, ev_mon]
    congr 1
    have iso := iso_mon m hm
    have h1 : ok (m + Finsupp.single s(a,y) 1) ↔ ok m := by
      rw [ok_add]; exact ⟨fun h => h.1, fun h => ⟨h, fun k => ha (iso _ k)⟩⟩
    have h2 : ∀ z, z ≠ y → (cn (m + Finsupp.single s(a,y) 1) u z ↔ cn m u z) := by
      intro z hz; rw [cn_add]
      refine ⟨?_, Or.inl⟩
      rintro (h | ⟨_, h⟩ | ⟨h, _⟩)
      · exact h
      · exact absurd (iso _ (cn_symm h)) hz
      · exact absurd (iso _ h) hu
    simp only [val, h1, h2 v hv, h2 v' hv']) hp
  simpa using this

/-- transport along injective maps -/
lemma map_inj {W' : Type} {f : W → W'} (hf : Function.Injective f) (m : Sym2 W →₀ ℕ) :
    (ok (m.mapDomain (Sym2.map f)) ↔ ok m) ∧ ∀ a b, cn (m.mapDomain (Sym2.map f)) (f a) (f b) ↔ cn m a b := by
  induction m using edge_ind with
  | h0 =>
    rw [Finsupp.mapDomain_zero]
    exact ⟨iff_of_true ok_zero ok_zero, fun a b => by rw [cn_zero, cn_zero, hf.eq_iff]⟩
  | h1 m a b ih =>
    have : (m + Finsupp.single s(a,b) 1).mapDomain (Sym2.map f)
        = m.mapDomain (Sym2.map f) + Finsupp.single s(f a, f b) 1 := by
      rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Sym2.map_mk]
    rw [this]
    refine ⟨by rw [ok_add, ok_add, ih.1, ih.2], fun c d => by simp only [cn_add, ih.2]⟩

lemma ev_map {W' : Type} {f : W → W'} (hf : Function.Injective f) (p) :
    ev (f u) (f v) (f v') (rename (Sym2.map f) p) = ev u v v' p := by
  have := lin_ext (f := (ev (f u) (f v) (f v')).comp (rename (R := ℝ) (Sym2.map f)).toLinearMap)
    (g := ev u v v') (fun m r => by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    rw [rename_monomial, ev_mon, ev_mon]
    simp only [val, (map_inj hf m).1, (map_inj hf m).2]) p
  simpa using this

lemma ev_neg (p) : ev u v' v p = - ev u v v' p := by
  have := lin_ext (f := ev u v' v) (g := - ev u v v') (fun m r => by
    simp only [LinearMap.neg_apply]
    rw [ev_mon, ev_mon]; simp only [val]; split_ifs <;> ring) p
  simpa using this

lemma ev_end (p : MvPolynomial (Sym2 W) ℝ) : ev u v v' (p * x v v') = 0 := by
  have := lin_ext (f := (ev u v v').comp (LinearMap.mulRight ℝ (x v v'))) (g := 0) (fun m c => by
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.zero_apply]
    rw [mon_x, ev_mon, val, cn_congr_right (cn_new m v v')]; simp) p
  simpa using this
end OMA.Aux_S_arxiv_2509_18788

namespace OMA.Aux_S_arxiv_2509_18788
open Classical MvPolynomial
inductive Vx | x (k : ℕ) | c (h : ℕ) | z (h i : ℕ) | y (k i : ℕ)
deriving DecidableEq
open Vx
abbrev W0 := Vx × Fin 2
abbrev Pol := MvPolynomial (Sym2 W0) ℝ
noncomputable abbrev E : Pol →ₗ[ℝ] ℝ := ev ((Vx.x 0,0):W0) (Vx.x 15,0) (Vx.x 15,1)

lemma E_C (c : ℝ) (p : Pol) : E (C c * p) = c * E p := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

lemma E_add (p q : Pol) : E (p + q) = E p + E q := map_add _ _ _

/-- the ideal of relations -/
noncomputable def I : Ideal Pol where
  carrier := {p | ∀ r, E (r * p) = 0}
  add_mem' := by intro a b ha hb r; rw [mul_add, map_add, ha, hb, add_zero]
  zero_mem' := by intro r; simp
  smul_mem' := by intro c p hp r; rw [smul_eq_mul, ← mul_assoc]; exact hp _
noncomputable abbrev π : Pol →+* Pol ⧸ I := Ideal.Quotient.mk I

lemma E_congr {p q : Pol} (h : π p = π q) : E p = E q := by
  have h1 : p - q ∈ I := Ideal.Quotient.eq.1 h
  have := h1 1; rw [one_mul, map_sub] at this; linarith
lemma π_iff {p q : Pol} : π p = π q ↔ ∀ r, E (r * p) = E (r * q) := by
  constructor
  · intro h r; exact E_congr (by rw [map_mul, map_mul, h])
  · intro h; exact Ideal.Quotient.eq.2 (fun r => by rw [mul_sub, map_sub, h, sub_self])
lemma π_sq (a b : W0) : π (x a b) * π (x a b) = 0 := by
  rw [← map_mul, ← map_zero π, π_iff]; intro r; rw [ev_sq]; simp
lemma π_slide (a b c : W0) : π (x a b) * π (x a c) = π (x a b) * π (x b c) := by
  rw [← map_mul, ← map_mul, π_iff]; intro r; exact ev_slide _ _ _ _ _ _ _

section elim
variable {y : W0} (h0 : ((Vx.x 0,0):W0) ≠ y) (h1 : ((Vx.x 15,0):W0) ≠ y) (h2 : ((Vx.x 15,1):W0) ≠ y)
include h0 h1 h2
lemma L1 {p : Pol} (hp : Free y p) {a : W0} (ha : a ≠ y) : E (p * x a y) = E p :=
  ev_leaf _ _ _ hp ha h0 h1 h2
lemma L2 {p : Pol} (hp : Free y p) {a b : W0} (ha : a ≠ y) (hb : b ≠ y) :
    E (p * (x a y * x b y)) = E (p * x a b) := by
  rw [← L1 h0 h1 h2 (hp.mul (Free.x ha.symm hb.symm)) ha]
  apply E_congr
  have := π_slide y a b
  rw [x_comm a y, x_comm b y]; simp only [map_mul]; linear_combination π p * this
lemma L3 {p : Pol} (hp : Free y p) {a b c : W0} (ha : a ≠ y) (hb : b ≠ y) (hc : c ≠ y) :
    E (p * (x a y * x b y * x c y)) = E (p * (x a b * x a c)) := by
  rw [← L1 h0 h1 h2 (hp.mul ((Free.x ha.symm hb.symm).mul (Free.x ha.symm hc.symm))) ha]
  apply E_congr
  have h := π_slide y a b
  have h' := π_slide y a c
  rw [x_comm a y, x_comm b y, x_comm c y]; simp only [map_mul]
  linear_combination π p * π (x y c) * h + π p * π (x a b) * h'
lemma star3 {p : Pol} (hp : Free y p) {a b c : W0} (ha : a ≠ y) (hb : b ≠ y) (hc : c ≠ y) (l : ℝ) :
    E (p * ((1 + C l * x a y) * (1 + C l * x b y) * (1 + C l * x c y))) =
    (1 + 3 * l) * E p + l^2 * (E (p * x a b) + E (p * x a c) + E (p * x b c))
      + l^3 * E (p * (x a b * x a c)) := by
  have : p * ((1 + C l * x a y) * (1 + C l * x b y) * (1 + C l * x c y)) =
    p + C l * (p * x a y) + C l * (p * x b y) + C l * (p * x c y)
     + C (l^2) * (p * (x a y * x b y)) + C (l^2) * (p * (x a y * x c y)) + C (l^2) * (p * (x b y * x c y))
     + C (l^3) * (p * (x a y * x b y * x c y)) := by
    simp only [C_pow]; ring
  rw [this]
  simp only [E_add, E_C, L1 h0 h1 h2 hp ha, L1 h0 h1 h2 hp hb, L1 h0 h1 h2 hp hc,
    L2 h0 h1 h2 hp ha hb, L2 h0 h1 h2 hp ha hc, L2 h0 h1 h2 hp hb hc, L3 h0 h1 h2 hp ha hb hc]
  ring
end elim

noncomputable def ee (h : ℕ) : Pol := x (c h,0) (c h,1)
noncomputable def Zz (l : ℝ) (h i : ℕ) : Pol :=
  (1 + C l * x (c h,0) (z h i,0)) * (1 + C l * x (c h,1) (z h i,1)) * (1 + C l * x (z h i,0) (z h i,1))
/-- letters of the path vertices -/
def lt (k : ℕ) : ℕ := [0,1,2,3,4,5,6,7,3,2,1,0,7,6,5,4].getD k 0
noncomputable def Q (k : ℕ) : Pol := x (Vx.x k,0) (Vx.x k,1)
noncomputable def U (k : ℕ) : Pol := x (Vx.x k,0) (c (lt k),0)
noncomputable def T (k : ℕ) : Pol := x (Vx.x k,1) (c (lt k),0)
noncomputable def Yy (l : ℝ) (k i : ℕ) : Pol :=
  (1 + C l * x (Vx.x k,0) (y k i,0)) * (1 + C l * x (c (lt k),0) (y k i,0)) *
  ((1 + C l * x (Vx.x k,1) (y k i,1)) * (1 + C l * x (c (lt k),1) (y k i,1)) * (1 + C l * x (y k i,0) (y k i,1)))

lemma stepZ (l : ℝ) (h i : ℕ) {p : Pol} (hp0 : Free (z h i,0) p) (hp1 : Free (z h i,1) p) :
    E (p * Zz l h i) = E (p * (C (1+3*l+3*l^2) + C (l^3) * ee h)) := by
  have e1 : p * Zz l h i = (p * (1 + C l * x (c h,0) (z h i,0))) +
      C l * ((p * (1 + C l * x (c h,0) (z h i,0))) * x (c h,1) (z h i,1)) +
      C l * ((p * (1 + C l * x (c h,0) (z h i,0))) * x (z h i,0) (z h i,1)) +
      C (l^2) * ((p * (1 + C l * x (c h,0) (z h i,0))) * (x (c h,1) (z h i,1) * x (z h i,0) (z h i,1))) := by
    unfold Zz; simp only [C_pow]; ring
  have hf : Free (z h i,1) (p * (1 + C l * x (c h,0) (z h i,0))) :=
    hp1.mul (Free.one.add ((Free.C _).mul (Free.x (by simp) (by simp))))
  have e4 : p * (C (1+3*l+3*l^2) + C (l^3) * ee h) = C (1+3*l+3*l^2) * p + C (l^3) * (p * x (c h,0) (c h,1)) := by
    unfold ee; ring
  rw [e1, e4]
  simp only [E_add, E_C]
  rw [L1 (by simp) (by simp) (by simp) hf (by simp), L1 (by simp) (by simp) (by simp) hf (by simp),
    L2 (by simp) (by simp) (by simp) hf (by simp) (by simp)]
  have e2 : p * (1 + C l * x (c h,0) (z h i,0)) = p + C l * (p * x (c h,0) (z h i,0)) := by ring
  have e3 : (p + C l * (p * x (c h,0) (z h i,0))) * x (c h,1) (z h i,0) =
    p * x (c h,1) (z h i,0) + C l * (p * (x (c h,0) (z h i,0) * x (c h,1) (z h i,0))) := by ring
  rw [e2, e3]
  simp only [E_add, E_C]
  rw [L1 (by simp) (by simp) (by simp) hp0 (by simp), L1 (by simp) (by simp) (by simp) hp0 (by simp),
    L2 (by simp) (by simp) (by simp) hp0 (by simp) (by simp)]
  ring

set_option maxHeartbeats 2000000 in
lemma stepY (l : ℝ) (k i : ℕ) {p : Pol} (hp0 : Free (y k i,0) p) (hp1 : Free (y k i,1) p) :
    E ((p * ee (lt k)) * Yy l k i) =
    E ((p * ee (lt k)) * (C ((1+3*l)*(1+2*l)+2*l^2) + C (l^2+4*l^3) * (U k + T k) +
      Q k * (C (l^3) + C (3*l^4) * U k))) := by
  set P := p * ee (lt k) with hP
  have f0 : Free (y k i,0) P := hp0.mul (Free.x (by simp) (by simp))
  have f1 : Free (y k i,1) P := hp1.mul (Free.x (by simp) (by simp))
  have hf : Free (y k i,1) (P * ((1 + C l * x (Vx.x k,0) (y k i,0)) * (1 + C l * x (c (lt k),0) (y k i,0)))) :=
    f1.mul ((Free.one.add ((Free.C _).mul (Free.x (by simp) (by simp)))).mul
      (Free.one.add ((Free.C _).mul (Free.x (by simp) (by simp)))))
  unfold Yy
  rw [← mul_assoc, star3 (by simp) (by simp) (by simp) hf (by simp) (by simp) (by simp)]
  -- names
  have gl1 : π P * π (x (Vx.x k,1) (c (lt k),1)) = π P * π (T k) := by
    have := π_slide (c (lt k),1) (c (lt k),0) (Vx.x k,1)
    rw [hP, map_mul]; unfold ee T
    rw [x_comm (c (lt k),0) (c (lt k),1), x_comm (Vx.x k,1) (c (lt k),1), x_comm (Vx.x k,1) (c (lt k),0)]
    linear_combination π p * this
  have gl2 : π P * π (x (c (lt k),1) (y k i,0)) = π P * π (x (c (lt k),0) (y k i,0)) := by
    have := π_slide (c (lt k),1) (c (lt k),0) (y k i,0)
    rw [hP, map_mul]; unfold ee
    rw [x_comm (c (lt k),0) (c (lt k),1)]
    linear_combination π p * this
  have a0 : ((Vx.x k,0):W0) ≠ (y k i,0) := by simp
  have a1 : ((Vx.x k,1):W0) ≠ (y k i,0) := by simp
  have ac : ((c (lt k),0):W0) ≠ (y k i,0) := by simp
  have fT : Free (y k i,0) (P * T k) := f0.mul (Free.x (by simp) (by simp))
  have b0 : ((Vx.x 0,0):W0) ≠ (y k i,0) := by simp
  have b1 : ((Vx.x 15,0):W0) ≠ (y k i,0) := by simp
  have b2 : ((Vx.x 15,1):W0) ≠ (y k i,0) := by simp
  set A : Pol := x (Vx.x k,0) (y k i,0) with hA
  set B : Pol := x (c (lt k),0) (y k i,0) with hB
  set A1 : Pol := x (Vx.x k,1) (y k i,0) with hA1
  have hBB : π B * π B = 0 := π_sq _ _
  -- values
  have vA : E (P * A) = E P := L1 b0 b1 b2 f0 a0
  have vB : E (P * B) = E P := L1 b0 b1 b2 f0 ac
  have vA1 : E (P * A1) = E P := L1 b0 b1 b2 f0 a1
  have vAB : E (P * (A * B)) = E (P * U k) := L2 b0 b1 b2 f0 a0 ac
  have vAA1 : E (P * (A * A1)) = E (P * Q k) := L2 b0 b1 b2 f0 a0 a1
  have vA1B : E (P * (A1 * B)) = E (P * T k) := L2 b0 b1 b2 f0 a1 ac
  have vABA1 : E (P * (A * B * A1)) = E (P * (Q k * U k)) := by
    have := L3 b0 b1 b2 f0 a0 ac a1
    rw [this]; congr 1; unfold Q U; ring
  have wA : E (P * T k * A) = E (P * T k) := L1 b0 b1 b2 fT a0
  have wB : E (P * T k * B) = E (P * T k) := L1 b0 b1 b2 fT ac
  have wA1 : E (P * T k * A1) = E (P * T k) := L1 b0 b1 b2 fT a1
  have hTT : π (T k) * π (T k) = 0 := π_sq _ _
  have hUU : π (U k) * π (U k) = 0 := π_sq _ _
  have hUT : π (T k) * π (U k) = π (Q k) * π (U k) := by
    have := π_slide (c (lt k),0) (Vx.x k,0) (Vx.x k,1)
    unfold T U Q
    rw [x_comm (Vx.x k,0) (c (lt k),0), x_comm (Vx.x k,1) (c (lt k),0)]
    linear_combination this
  have hTQ : π (T k) * π (Q k) = π (Q k) * π (U k) := by
    rw [← hUT]
    have := π_slide (Vx.x k,1) (c (lt k),0) (Vx.x k,0)
    unfold T U Q
    rw [x_comm (Vx.x k,0) (Vx.x k,1), x_comm (Vx.x k,0) (c (lt k),0)]
    linear_combination this
  have wAB : E (P * T k * (A * B)) = E (P * (Q k * U k)) := by
    rw [L2 b0 b1 b2 fT a0 ac]; apply E_congr; simp only [map_mul]
    show _ * π (U k) = _
    linear_combination π P * hUT
  have wAA1 : E (P * T k * (A * A1)) = E (P * (Q k * U k)) := by
    rw [L2 b0 b1 b2 fT a0 a1]; apply E_congr; simp only [map_mul]
    show _ * π (Q k) = _
    linear_combination π P * hTQ
  have wA1B : E (P * T k * (A1 * B)) = 0 := by
    rw [L2 b0 b1 b2 fT a1 ac, ← map_zero E]; apply E_congr; simp only [map_mul, map_zero]
    show _ * π (T k) = _
    linear_combination π P * hTT
  have wABA1 : E (P * T k * (A * B * A1)) = 0 := by
    rw [L3 b0 b1 b2 fT a0 ac a1, ← map_zero E]; apply E_congr; simp only [map_mul, map_zero]
    show _ * (π (U k) * π (Q k)) = _
    linear_combination π P * π (U k) * hTQ + π P * π (Q k) * hUU
  -- the five terms
  have t1 : E (P * ((1 + C l * A) * (1 + C l * B))) = (1+2*l) * E P + l^2 * E (P * U k) := by
    have : P * ((1 + C l * A) * (1 + C l * B)) = P + C l * (P * A) + C l * (P * B) + C (l^2) * (P * (A * B)) := by
      simp only [C_pow]; ring
    rw [this]; simp only [E_add, E_C, vA, vB, vAB]; ring
  have t2 : E (P * ((1 + C l * A) * (1 + C l * B)) * x (Vx.x k,1) (c (lt k),1)) =
      (1+2*l) * E (P * T k) + l^2 * E (P * (Q k * U k)) := by
    have : E (P * ((1 + C l * A) * (1 + C l * B)) * x (Vx.x k,1) (c (lt k),1)) =
      E (P * T k + C l * (P * T k * A) + C l * (P * T k * B) + C (l^2) * (P * T k * (A * B))) := by
      apply E_congr; simp only [map_mul, map_add, map_one, C_pow, map_pow]
      linear_combination ((1 + π (C l) * π A) * (1 + π (C l) * π B)) * gl1
    rw [this]; simp only [E_add, E_C, wA, wB, wAB]; ring
  have t3 : E (P * ((1 + C l * A) * (1 + C l * B)) * A1) =
      E P + l * E (P * Q k) + l * E (P * T k) + l^2 * E (P * (Q k * U k)) := by
    have : P * ((1 + C l * A) * (1 + C l * B)) * A1 = P * A1 + C l * (P * (A * A1)) + C l * (P * (A1 * B))
        + C (l^2) * (P * (A * B * A1)) := by
      simp only [C_pow]; ring
    rw [this]; simp only [E_add, E_C, vA1, vAA1, vA1B, vABA1]
  have t4 : E (P * ((1 + C l * A) * (1 + C l * B)) * x (c (lt k),1) (y k i,0)) =
      E P + l * E (P * U k) := by
    have : E (P * ((1 + C l * A) * (1 + C l * B)) * x (c (lt k),1) (y k i,0)) =
      E (P * B + C l * (P * (A * B))) := by
      apply E_congr; simp only [map_mul, map_add, map_one]
      linear_combination ((1 + π (C l) * π A) * (1 + π (C l) * π B)) * gl2
        + π P * (1 + π (C l) * π A) * π (C l) * hBB
    rw [this]; simp only [E_add, E_C, vB, vAB]
  have t5 : E (P * ((1 + C l * A) * (1 + C l * B)) * (x (Vx.x k,1) (c (lt k),1) * A1)) =
      E (P * T k) + l * E (P * (Q k * U k)) := by
    have : E (P * ((1 + C l * A) * (1 + C l * B)) * (x (Vx.x k,1) (c (lt k),1) * A1)) =
      E (P * T k * A1 + C l * (P * T k * (A * A1)) + C l * (P * T k * (A1 * B)) + C (l^2) * (P * T k * (A * B * A1))) := by
      apply E_congr; simp only [map_mul, map_add, map_one, C_pow, map_pow]
      linear_combination ((1 + π (C l) * π A) * (1 + π (C l) * π B)) * π A1 * gl1
    rw [this]; simp only [E_add, E_C, wA1, wAA1, wA1B, wABA1]; ring
  rw [t1, t2, t3, t4, t5]
  have r : P * (C ((1+3*l)*(1+2*l)+2*l^2) + C (l^2+4*l^3) * (U k + T k) + Q k * (C (l^3) + C (3*l^4) * U k)) =
    C ((1+3*l)*(1+2*l)+2*l^2) * P + C (l^2+4*l^3) * (P * U k) + C (l^2+4*l^3) * (P * T k)
     + C (l^3) * (P * Q k) + C (3*l^4) * (P * (Q k * U k)) := by ring
  rw [r]; simp only [E_add, E_C]; ring
end OMA.Aux_S_arxiv_2509_18788

namespace OMA.Aux_S_arxiv_2509_18788
open Classical MvPolynomial
open Vx Finset

noncomputable def Pt (l : ℝ) (j : ℕ) : Pol :=
  (1 + C l * x (Vx.x j,0) (Vx.x (j+1),0)) * (1 + C l * x (Vx.x j,1) (Vx.x (j+1),1))
noncomputable def S (k : ℕ) : Pol := U k + T k
noncomputable def Lk (l : ℝ) (k : ℕ) : Pol :=
  C ((1+3*l)*(1+2*l)+2*l^2) + C (l^2+4*l^3) * (U k + T k) + Q k * (C (l^3) + C (3*l^4) * U k)
noncomputable def G : Pol := ∏ h ∈ range 8, ee h

lemma Free.lin {y a b : W0} (l : ℝ) (ha : y ≠ a) (hb : y ≠ b) : Free y (1 + MvPolynomial.C l * OMA.Aux_S_arxiv_2509_18788.x a b) :=
  Free.one.add ((Free.C _).mul (Free.x ha hb))

lemma Zall (l : ℝ) (s : Finset (ℕ × ℕ)) : ∀ R : Pol, (∀ h i b, Free (z h i, b) R) →
    E (R * ∏ q ∈ s, Zz l q.1 q.2) = E (R * ∏ q ∈ s, (C (1+3*l+3*l^2) + C (l^3) * ee q.1)) := by
  induction s using Finset.induction_on with
  | empty => intro R _; simp
  | insert a s ha ih =>
    intro R hR
    rw [prod_insert ha, prod_insert ha]
    have hf : ∀ b, Free (z a.1 a.2, b) (R * ∏ q ∈ s, Zz l q.1 q.2) := by
      intro b
      refine (hR _ _ _).mul (Free.prod fun q hq => ?_)
      have hne : ¬ (a.1 = q.1 ∧ a.2 = q.2) := fun h => ha (by rwa [show a = q from Prod.ext h.1 h.2])
      unfold Zz
      refine ((Free.lin _ ?_ ?_).mul (Free.lin _ ?_ ?_)).mul (Free.lin _ ?_ ?_) <;>
        simp only [ne_eq, Prod.mk.injEq, Vx.z.injEq, reduceCtorEq, false_and, not_false_eq_true] <;> tauto
    rw [show R * (Zz l a.1 a.2 * ∏ q ∈ s, Zz l q.1 q.2) = (R * ∏ q ∈ s, Zz l q.1 q.2) * Zz l a.1 a.2 by ring,
      stepZ l a.1 a.2 (hf 0) (hf 1)]
    have := ih (R * (C (1+3*l+3*l^2) + C (l^3) * ee a.1)) (fun h i b => (hR _ _ _).mul
      ((Free.C _).add ((Free.C _).mul (Free.x (by simp) (by simp)))))
    rw [show R * (∏ q ∈ s, Zz l q.1 q.2) * (C (1+3*l+3*l^2) + C (l^3) * ee a.1) =
      R * (C (1+3*l+3*l^2) + C (l^3) * ee a.1) * (∏ q ∈ s, Zz l q.1 q.2) by ring, this, mul_assoc]

lemma lt_lt (k : ℕ) : lt k < 8 := by
  unfold lt
  by_cases h : k < 16
  · interval_cases k <;> simp
  · rw [List.getD_eq_default _ _ (by simp; omega)]; norm_num

set_option maxHeartbeats 1000000 in
lemma Yall (l : ℝ) (s : Finset (ℕ × ℕ)) : ∀ R : Pol, (∀ k i b, Free (y k i, b) R) →
    E (R * G * ∏ q ∈ s, Yy l q.1 q.2) = E (R * G * ∏ q ∈ s, Lk l q.1) := by
  induction s using Finset.induction_on with
  | empty => intro R _; simp
  | insert a s ha ih =>
    intro R hR
    rw [prod_insert ha, prod_insert ha]
    have hG : G = (∏ h ∈ (range 8).erase (lt a.1), ee h) * ee (lt a.1) := by
      unfold G; rw [prod_erase_mul _ _ (mem_range.2 (lt_lt _))]
    have hf : ∀ b, Free (y a.1 a.2, b) (R * (∏ h ∈ (range 8).erase (lt a.1), ee h) * ∏ q ∈ s, Yy l q.1 q.2) := by
      intro b
      refine ((hR _ _ _).mul (Free.prod fun h _ => Free.x (by simp) (by simp))).mul (Free.prod fun q hq => ?_)
      have hne : ¬ (a.1 = q.1 ∧ a.2 = q.2) := fun h => ha (by rwa [show a = q from Prod.ext h.1 h.2])
      unfold Yy
      refine ((Free.lin _ ?_ ?_).mul (Free.lin _ ?_ ?_)).mul (((Free.lin _ ?_ ?_).mul (Free.lin _ ?_ ?_)).mul (Free.lin _ ?_ ?_)) <;>
        simp only [ne_eq, Prod.mk.injEq, Vx.y.injEq, reduceCtorEq, false_and, not_false_eq_true] <;> tauto
    have h1 := stepY l a.1 a.2 (hf 0) (hf 1)
    have h2 := ih (R * Lk l a.1) (fun k i b => (hR _ _ _).mul (by
      unfold Lk Q U T
      exact ((Free.C _).add ((Free.C _).mul ((Free.x (by simp) (by simp)).add (Free.x (by simp) (by simp))))).add
        ((Free.x (by simp) (by simp)).mul ((Free.C _).add ((Free.C _).mul (Free.x (by simp) (by simp)))))))
    change E (_ * Yy l a.1 a.2) = E (_ * Lk l a.1) at h1
    rw [hG] at h2 ⊢
    generalize (∏ h ∈ (range 8).erase (lt a.1), ee h) = g at *
    generalize (∏ q ∈ s, Yy l q.1 q.2) = Y at *
    generalize (∏ q ∈ s, Lk l q.1) = L at *
    generalize Lk l a.1 = La at *
    generalize Yy l a.1 a.2 = Ya at *
    generalize ee (lt a.1) = ea at *
    rw [show R * (g * ea) * (Ya * Y) = R * g * Y * ea * Ya by ring, h1,
      show R * g * Y * ea * La = R * La * (g * ea) * Y by ring, h2]
    congr 1; ring

/-! symmetry -/
def sg (k : ℕ) : W0 → W0
  | (Vx.x j, i) => if k < j then (Vx.x j, i + 1) else (Vx.x j, i)
  | a => a
lemma sg_sg (k : ℕ) (a : W0) : sg k (sg k a) = a := by
  rcases a with ⟨_ | _ | _ | _, i⟩ <;> simp only [sg]
  split_ifs with h
  · simp only [sg, h, if_true]; congr 1; fin_cases i <;> rfl
  · simp only [sg, h, if_false]
noncomputable def Sg (k : ℕ) : Pol →ₐ[ℝ] Pol := rename (Sym2.map (sg k))
lemma Sg_x (k : ℕ) (a b : W0) : Sg k (x a b) = x (sg k a) (sg k b) := by
  unfold Sg x; rw [rename_X, Sym2.map_mk]
lemma E_Sg {k : ℕ} (hk : k < 15) (p : Pol) : E (Sg k p) = - E p := by
  have h := ev_map ((Vx.x 0,0):W0) (Vx.x 15,0) (Vx.x 15,1)
    (Function.LeftInverse.injective (sg_sg k)) p
  have h0 : sg k (Vx.x 0,0) = (Vx.x 0,0) := by simp [sg]
  have h1 : sg k (Vx.x 15,0) = (Vx.x 15,1) := by simp [sg, hk]
  have h2 : sg k (Vx.x 15,1) = (Vx.x 15,0) := by simp [sg, hk]
  rw [h0, h1, h2, ev_neg] at h
  show ev _ _ _ (rename _ p) = _
  linarith

def Inv (k : ℕ) (p : Pol) : Prop := π (Sg k p) = π p
lemma Inv.zero {k : ℕ} (hk : k < 15) {p : Pol} (h : Inv k p) : E p = 0 := by
  have := E_congr h; rw [E_Sg hk] at this; linarith
lemma Inv.mul {k} {p q : Pol} (h : Inv k p) (h' : Inv k q) : Inv k (p * q) := by
  unfold Inv at *; rw [map_mul, map_mul, map_mul, h, h']
lemma Inv.add {k} {p q : Pol} (h : Inv k p) (h' : Inv k q) : Inv k (p + q) := by
  unfold Inv at *; rw [map_add, map_add, map_add, h, h']
lemma Inv.C {k} (c : ℝ) : Inv k (C c) := by unfold Inv; rw [← algebraMap_eq, AlgHom.commutes]
lemma Inv.one {k} : Inv k 1 := by unfold Inv; rw [map_one]
lemma Inv.prod {k} {s : Finset ℕ} {f : ℕ → Pol} (h : ∀ i ∈ s, Inv k (f i)) : Inv k (∏ i ∈ s, f i) := by
  unfold Inv at *; rw [map_prod, map_prod, map_prod]; exact prod_congr rfl h
lemma Inv.pow {k} {p : Pol} (h : Inv k p) (n : ℕ) : Inv k (p ^ n) := by
  unfold Inv at *; rw [map_pow, map_pow, map_pow, h]
lemma Inv.of_eq {k} {p : Pol} (h : Sg k p = p) : Inv k p := by unfold Inv; rw [h]

lemma Inv_ee (k h : ℕ) : Inv k (ee h) := Inv.of_eq (by unfold ee; rw [Sg_x]; rfl)
lemma Inv_G (k : ℕ) : Inv k G := Inv.prod fun h _ => Inv_ee k h
lemma Inv_Q (k j : ℕ) : Inv k (Q j) := Inv.of_eq (by
  unfold Q; rw [Sg_x]; simp only [sg]; split_ifs
  · exact x_comm _ _
  · rfl)
lemma Sg_U {k j : ℕ} (h : ¬ k < j) : Sg k (U j) = U j := by unfold U; rw [Sg_x]; simp only [sg, h, if_false]
lemma Sg_T {k j : ℕ} (h : ¬ k < j) : Sg k (T j) = T j := by unfold T; rw [Sg_x]; simp only [sg, h, if_false]
lemma Sg_U' {k j : ℕ} (h : k < j) : Sg k (U j) = T j := by
  unfold U T; rw [Sg_x]; simp only [sg, h, if_true]; rfl
lemma Sg_T' {k j : ℕ} (h : k < j) : Sg k (T j) = U j := by
  unfold U T; rw [Sg_x]; simp only [sg, h, if_true]; rfl
lemma Inv_S (k j : ℕ) : Inv k (S j) := Inv.of_eq (by
  unfold S; rw [map_add]
  by_cases h : k < j
  · rw [Sg_U' h, Sg_T' h, add_comm]
  · rw [Sg_U h, Sg_T h])
lemma QT (j : ℕ) : π (Q j) * π (T j) = π (Q j) * π (U j) := by
  have := π_slide (Vx.x j,0) (Vx.x j,1) (c (lt j),0)
  exact this.symm
lemma Inv_QU (k j : ℕ) : Inv k (Q j * U j) := by
  unfold Inv
  rw [map_mul, map_mul, Inv_Q k j]
  by_cases h : k < j
  · rw [Sg_U' h, QT, map_mul]
  · rw [Sg_U h, map_mul]
lemma Inv_Pt (l : ℝ) {k j : ℕ} (h : j ≠ k) : Inv k (Pt l j) := Inv.of_eq (by
  unfold Pt
  simp only [map_mul, map_add, map_one, Sg_x]
  have hC : Sg k (C l) = C l := by rw [← algebraMap_eq, AlgHom.commutes]
  rw [hC]
  rcases lt_or_gt_of_ne h with h | h
  · have h1 : ¬ k < j := by omega
    have h2 : ¬ k < j + 1 := by omega
    simp only [sg, h1, h2, if_false]
  · have h2 : k < j + 1 := by omega
    simp only [sg, h, h2, if_true]
    rw [mul_comm]; rfl)
lemma Inv_QPt (l : ℝ) (k : ℕ) : Inv k (Q k * Pt l k) := by
  have h1 : ¬ k < k := lt_irrefl _
  have h2 : k < k + 1 := by omega
  have hC : Sg k (C l) = C l := by rw [← algebraMap_eq, AlgHom.commutes]
  have s1 := π_slide (Vx.x k,0) (Vx.x k,1) (Vx.x (k+1),0)
  have s2 := π_slide (Vx.x k,0) (Vx.x k,1) (Vx.x (k+1),1)
  have e : Sg k (Q k * Pt l k) = Q k * ((1 + C l * x (Vx.x k,0) (Vx.x (k+1),1)) * (1 + C l * x (Vx.x k,1) (Vx.x (k+1),0))) := by
    unfold Q Pt
    simp only [map_mul, map_add, map_one, Sg_x, hC]
    simp only [sg, h1, h2, if_true, if_false]; rfl
  unfold Inv; rw [e]
  unfold Pt Q
  simp only [map_mul, map_add, map_one]
  linear_combination (π (C l) + π (C l) * π (C l) * π (x (Vx.x k,1) (Vx.x (k+1),0))) * s2
    - (π (C l) + π (C l) * π (C l) * π (x (Vx.x k,1) (Vx.x (k+1),1))) * s1

noncomputable def Path (l : ℝ) : Pol := ∏ j ∈ range 15, Pt l j

lemma kill (l : ℝ) {k : ℕ} (hk : k < 16) {R : Pol} (hR : Inv k R) (β γ : ℝ) :
    E (Path l * R * (Q k * (C β + C γ * U k))) = 0 := by
  by_cases h : k < 15
  · have : Path l * R * (Q k * (C β + C γ * U k)) =
      (∏ j ∈ (range 15).erase k, Pt l j) * R * (Q k * Pt l k) * (C β + C γ * U k) := by
      unfold Path; rw [← prod_erase_mul _ _ (mem_range.2 h)]; ring
    rw [this]
    refine Inv.zero h ?_
    refine (((Inv.prod fun j hj => Inv_Pt l (mem_erase.1 hj).1).mul hR).mul (Inv_QPt l k)).mul ?_
    exact (Inv.C _).add ((Inv.C _).mul (Inv.of_eq (Sg_U (lt_irrefl _))))
  · obtain rfl : k = 15 := by omega
    rw [show Path l * R * (Q 15 * (C β + C γ * U 15)) = (Path l * R * (C β + C γ * U 15)) * Q 15 by ring]
    exact ev_end _ _ _ _

noncomputable def V (l : ℝ) (N k : ℕ) : Pol := (1 + C l * Q k) * (Lk l k)^N
noncomputable def c1 (l : ℝ) : ℝ := (1+3*l)*(1+2*l)+2*l^2
noncomputable def al (l : ℝ) : ℝ := (l^2+4*l^3) / c1 l
lemma c1_pos {l : ℝ} (hl : 0 < l) : 0 < c1 l := by unfold c1; positivity
noncomputable def A (l : ℝ) (N k : ℕ) : Pol := C ((c1 l)^N) * (1 + C (N * al l) * S k)

lemma alg {K : Type*} [CommRing K] {q u t cN c a n al b0 b1 be ga : K} (hq : q * q = 0) (hu : u * u = 0)
    (ht : t * t = 0) (h1 : q * t = q * u) (h2 : t * u = q * u) (ha : a = c * al) :
    (cN * (1 + n * al * (u + t)) + q * (be + ga * u)) * (c + a * (u + t) + q * (b0 + b1 * u)) =
    cN * c * (1 + (n + 1) * al * (u + t)) + q * ((be * c + cN * b0) +
      (cN * b1 + cN * (n * al) * a * 2 + cN * (n * al) * b0 * 2 + be * a * 2 + ga * c) * u) := by
  have h3 : q * u * t = 0 := by linear_combination u * h1 + q * hu
  subst ha
  linear_combination (cN * n * al * c * al) * (hu + ht + 2 * h2) + (cN * n * al * b0) * h1
    + (cN * n * al * b1 + be * 0 + ga * c * al) * (q * hu + h3) + be * c * al * h1
    + ((be + ga * u) * (b0 + b1 * u)) * hq

lemma V_eq {l : ℝ} (hl : 0 < l) (N k : ℕ) : ∃ β γ : ℝ,
    π (V l N k) = π (A l N k + Q k * (C β + C γ * U k)) := by
  have hQ : π (Q k) * π (Q k) = 0 := π_sq _ _
  have hU : π (U k) * π (U k) = 0 := π_sq _ _
  have hT : π (T k) * π (T k) = 0 := π_sq _ _
  have hQT := QT k
  have hUT : π (T k) * π (U k) = π (Q k) * π (U k) := by
    have := π_slide (c (lt k),0) (Vx.x k,0) (Vx.x k,1)
    unfold T U Q
    rw [x_comm (Vx.x k,0) (c (lt k),0), x_comm (Vx.x k,1) (c (lt k),0)]
    linear_combination this
  induction N with
  | zero =>
    refine ⟨l, 0, ?_⟩
    simp only [V, A, pow_zero, C_1, C_0, Nat.cast_zero, zero_mul, one_mul, mul_one, add_zero]
    rw [mul_comm (C l)]
  | succ N ih =>
    obtain ⟨β, γ, h⟩ := ih
    have h1 : V l (N+1) k = V l N k * Lk l k := by unfold V; rw [pow_succ, mul_assoc]
    have hc := (c1_pos hl).ne'
    refine ⟨β * c1 l + (c1 l)^N * l^3, (c1 l)^N * (3*l^4) + (c1 l)^N * (N * al l) * (l^2+4*l^3) * 2
      + (c1 l)^N * (N * al l) * l^3 * 2 + β * (l^2+4*l^3) * 2 + γ * c1 l, ?_⟩
    rw [h1, map_mul, h]
    have ha : l^2+4*l^3 = c1 l * al l := by unfold al; field_simp
    have key := alg (cN := π (C ((c1 l)^N))) (c := π (C (c1 l))) (a := π (C (l^2+4*l^3))) (n := π (C (N:ℝ)))
      (al := π (C (al l))) (b0 := π (C (l^3))) (b1 := π (C (3*l^4))) (be := π (C β)) (ga := π (C γ))
      hQ hU hT hQT hUT (by rw [ha, C_mul, map_mul])
    have e1 : π (A l N k + Q k * (C β + C γ * U k)) = π (C ((c1 l)^N)) * (1 + π (C (N:ℝ)) * π (C (al l)) * (π (U k) + π (T k)))
        + π (Q k) * (π (C β) + π (C γ) * π (U k)) := by
      unfold A S; simp only [map_mul, map_add, map_one]
    have e0 : ∀ a b c d : ℝ, π (C a + C b * (U k + T k) + Q k * (C c + C d * U k)) =
        π (C a) + π (C b) * (π (U k) + π (T k)) + π (Q k) * (π (C c) + π (C d) * π (U k)) := by
      intro a b c d; simp only [map_mul, map_add]
    have e2 : π (Lk l k) = π (C (c1 l)) + π (C (l^2+4*l^3)) * (π (U k) + π (T k)) + π (Q k) * (π (C (l^3)) + π (C (3*l^4)) * π (U k)) := by
      exact e0 _ _ _ _
    rw [e1, e2, key]
    unfold A S
    simp only [pow_succ (c1 l) N, Nat.cast_add, Nat.cast_one, map_mul, map_add, map_one, map_ofNat]
end OMA.Aux_S_arxiv_2509_18788

namespace OMA.Aux_S_arxiv_2509_18788
open Classical MvPolynomial
open Vx Finset Filter Topology

lemma cont (s : Finset ℕ) (g f : ℕ → Pol) : ∀ R : Pol,
    Continuous fun ε : ℝ => E (R * ∏ i ∈ s, (C ε * g i + f i)) := by
  induction s using Finset.induction_on with
  | empty => intro R; simp only [prod_empty]; exact continuous_const
  | insert a s ha ih =>
    intro R
    have : (fun ε : ℝ => E (R * ∏ i ∈ insert a s, (C ε * g i + f i))) =
        fun ε => ε * E (R * g a * ∏ i ∈ s, (C ε * g i + f i)) + E (R * f a * ∏ i ∈ s, (C ε * g i + f i)) := by
      funext ε
      rw [prod_insert ha, ← E_C, ← E_add]; congr 1; ring
    rw [this]
    exact (continuous_id.mul (ih _)).add (ih _)

lemma lim0 (s : Finset ℕ) (g f : ℕ → Pol) (R : Pol)
    (h : ∀ ε : ℝ, 0 < ε → 0 ≤ E (R * ∏ i ∈ s, (C ε * g i + f i))) : 0 ≤ E (R * ∏ i ∈ s, f i) := by
  have hc := (cont s g f R).tendsto 0
  simp only [C_0, zero_mul, zero_add] at hc
  have h2 := hc.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  exact ge_of_tendsto h2 (by filter_upwards [self_mem_nhdsWithin] with ε hε using h ε hε)

lemma limN (s : Finset ℕ) (f : ℕ → Pol) (R : Pol) (t : ℕ → ℝ) (ht : Tendsto t atTop atTop)
    (h : ∀ n, 0 ≤ E (R * ∏ i ∈ s, (1 + C (t n) * f i))) : 0 ≤ E (R * ∏ i ∈ s, f i) := by
  have hc := (cont s (fun _ => 1) f R).tendsto 0
  simp only [C_0, zero_mul, zero_add] at hc
  have h2 := hc.comp (tendsto_inv_atTop_zero.comp ht)
  refine ge_of_tendsto h2 ?_
  filter_upwards [ht.eventually_gt_atTop 0] with n hn
  simp only [Function.comp]
  have e : R * ∏ i ∈ s, (C (t n)⁻¹ * 1 + f i) = C ((t n)⁻¹ ^ s.card) * (R * ∏ i ∈ s, (1 + C (t n) * f i)) := by
    have : ∀ i ∈ s, (C (t n)⁻¹ * 1 + f i : Pol) = C (t n)⁻¹ * (1 + C (t n) * f i) := by
      intro i _
      rw [mul_add, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hn.ne', C_1, one_mul]
    rw [prod_congr rfl this, prod_mul_distrib, prod_const, C_pow]; ring
  rw [e, E_C]
  exact mul_nonneg (by positivity) (h n)

lemma sqpow {K : Type*} [CommRing K] {e : K} (he : e * e = 0) (a k : K) (M : ℕ) :
    (a * (1 + k * e)) ^ M = a ^ M * (1 + M * k * e) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [pow_succ, ih, pow_succ]; push_cast
    linear_combination (a^M * a * M * k * k) * he

noncomputable def cz (l : ℝ) : ℝ := 1+3*l+3*l^2
noncomputable def ta (l : ℝ) (M : ℕ) : ℝ := l + M * (l^3 / cz l)

noncomputable def Full (l : ℝ) (M N : ℕ) : Pol :=
  Path l * (∏ k ∈ range 16, (1 + C l * Q k)) * (∏ h ∈ range 8, (1 + C l * ee h)) *
    (∏ q ∈ range 8 ×ˢ range M, Zz l q.1 q.2) * ∏ q ∈ range 16 ×ˢ range N, Yy l q.1 q.2

lemma Free_Path (l : ℝ) {v : W0} (h : ∀ j i, v ≠ (Vx.x j, i)) : Free v (Path l) :=
  Free.prod fun j _ => (Free.lin _ (h _ _) (h _ _)).mul (Free.lin _ (h _ _) (h _ _))

lemma step1 {l : ℝ} (hl : 0 < l) (N : ℕ) (H : ∀ M, 0 ≤ E (Full l M N)) :
    0 ≤ E (Path l * (∏ k ∈ range 16, (1 + C l * Q k)) * G * ∏ q ∈ range 16 ×ˢ range N, Yy l q.1 q.2) := by
  have hz : 0 < cz l := by unfold cz; positivity
  set R := Path l * (∏ k ∈ range 16, (1 + C l * Q k)) * ∏ q ∈ range 16 ×ˢ range N, Yy l q.1 q.2 with hR
  have := limN (range 8) ee R (ta l) (by
    unfold ta
    exact tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))) (fun M => by
    have h1 := H M
    have hfree : ∀ h i b, Free (z h i, b) (R * ∏ h ∈ range 8, (1 + C l * ee h)) := by
      intro h i b
      refine (((Free_Path _ (by simp)).mul (Free.prod fun k _ => by unfold Q; exact Free.lin _ (by simp) (by simp))).mul
        (Free.prod fun q _ => ?_)).mul (Free.prod fun k _ => by unfold ee; exact Free.lin _ (by simp) (by simp))
      exact ((Free.lin _ (by simp) (by simp)).mul (Free.lin _ (by simp) (by simp))).mul
        (((Free.lin _ (by simp) (by simp)).mul (Free.lin _ (by simp) (by simp))).mul (Free.lin _ (by simp) (by simp)))
    have h2 := Zall l (range 8 ×ˢ range M) _ hfree
    have h3 : Full l M N = R * (∏ h ∈ range 8, (1 + C l * ee h)) * ∏ q ∈ range 8 ×ˢ range M, Zz l q.1 q.2 := by
      rw [hR]; unfold Full; ring
    rw [h3, h2, prod_product] at h1
    simp only [prod_const, card_range] at h1
    rw [mul_assoc, ← prod_mul_distrib] at h1
    have h4 : E (R * ∏ h ∈ range 8, ((1 + C l * ee h) * (C (1+3*l+3*l^2) + C (l^3) * ee h)^M)) =
        E (R * ∏ h ∈ range 8, (C (cz l ^ M) * (1 + C (ta l M) * ee h))) := by
      apply E_congr
      rw [map_mul π R, map_mul π R, map_prod, map_prod]
      refine congrArg (π R * ·) (Finset.prod_congr rfl fun h _ => ?_)
      have he : π (ee h) * π (ee h) = 0 := π_sq _ _
      have e1 : (C (1+3*l+3*l^2) + C (l^3) * ee h : Pol) = C (cz l) * (1 + C (l^3 / cz l) * ee h) := by
        rw [mul_add, ← mul_assoc, ← C_mul, mul_div_cancel₀ _ hz.ne', mul_one]; rfl
      have e2 := sqpow he (π (C (cz l))) (π (C (l^3 / cz l))) M
      rw [e1, map_mul, map_pow, map_mul, map_add, map_mul, map_add, map_mul, map_one, e2,
        map_mul, map_add, map_mul, map_one, C_pow, map_pow]
      unfold ta
      rw [map_add, C_mul, map_add, map_mul, show (C (M:ℝ) : Pol) = (M : Pol) from by simp, map_natCast]
      linear_combination (π (C (cz l)) ^ M * π (C l) * M * π (C (l^3 / cz l))) * he
    rw [h4, prod_mul_distrib, prod_const, card_range, ← C_pow, mul_left_comm, E_C] at h1
    exact nonneg_of_mul_nonneg_right h1 (by positivity))
  rw [show Path l * (∏ k ∈ range 16, (1 + C l * Q k)) * G * ∏ q ∈ range 16 ×ˢ range N, Yy l q.1 q.2 =
    R * ∏ i ∈ range 8, ee i by rw [hR]; unfold G; ring]
  exact this

lemma swapV {l : ℝ} (hl : 0 < l) (N : ℕ) (s : Finset ℕ) : s ⊆ range 16 → ∀ R : Pol, (∀ k, Inv k R) →
    E (Path l * R * ∏ k ∈ s, V l N k) = E (Path l * R * ∏ k ∈ s, A l N k) := by
  induction s using Finset.induction_on with
  | empty => intro _ R _; simp
  | insert a s ha ih =>
    intro hs R hR
    obtain ⟨β, γ, h⟩ := V_eq hl N a
    have hs' : s ⊆ range 16 := (subset_insert _ _).trans hs
    have iA : ∀ k j, Inv k (A l N j) := fun k j => (Inv.C _).mul (Inv.one.add ((Inv.C _).mul (Inv_S _ _)))
    have iV : ∀ k j, Inv k (V l N j) := by
      intro k j
      refine (Inv.one.add ((Inv.C _).mul (Inv_Q _ _))).mul (Inv.pow ?_ _)
      have : Lk l j = C ((1+3*l)*(1+2*l)+2*l^2) + C (l^2+4*l^3) * S j + (Q j * C (l^3) + C (3*l^4) * (Q j * U j)) := by
        unfold Lk S; ring
      rw [this]
      exact ((Inv.C _).add ((Inv.C _).mul (Inv_S _ _))).add (((Inv_Q _ _).mul (Inv.C _)).add ((Inv.C _).mul (Inv_QU _ _)))
    rw [prod_insert ha, prod_insert ha]
    have e1 : E (Path l * R * (V l N a * ∏ k ∈ s, V l N k)) =
        E (Path l * (R * A l N a) * ∏ k ∈ s, V l N k + Path l * (R * ∏ k ∈ s, V l N k) * (Q a * (C β + C γ * U a))) := by
      apply E_congr
      rw [map_mul, map_mul π (V l N a), h, ← map_mul, ← map_mul]; congr 1; ring
    rw [e1, E_add, kill l (mem_range.1 (hs (mem_insert_self _ _))) (hR a |>.mul (Inv.prod fun k _ => iV a k)), add_zero,
      ih hs' _ (fun k => (hR k).mul (iA k a))]
    congr 1; ring

lemma step2 {l : ℝ} (hl : 0 < l) (H : ∀ M N, 0 ≤ E (Full l M N)) :
    0 ≤ E (Path l * G * ∏ k ∈ range 16, S k) := by
  refine limN _ _ _ (fun N => N * al l) (tendsto_natCast_atTop_atTop.atTop_mul_const (by
    unfold al; have := c1_pos hl; positivity)) fun N => ?_
  have h1 := step1 hl N (fun M => H M N)
  have hfr : ∀ k i b, Free (y k i, b) (Path l * ∏ k ∈ range 16, (1 + C l * Q k)) := fun k i b =>
    (Free_Path _ (by simp)).mul (Free.prod fun k _ => by unfold Q; exact Free.lin _ (by simp) (by simp))
  rw [Yall l _ _ hfr] at h1
  rw [prod_product] at h1
  simp only [prod_const, card_range] at h1
  rw [show Path l * (∏ k ∈ range 16, (1 + C l * Q k)) * G * ∏ k ∈ range 16, Lk l k ^ N =
    Path l * G * ∏ k ∈ range 16, V l N k by unfold V; rw [prod_mul_distrib]; ring,
    swapV hl N _ subset_rfl _ (fun k => Inv_G k)] at h1
  unfold A at h1
  rw [prod_mul_distrib, prod_const, card_range, ← C_pow, mul_left_comm, E_C] at h1
  have := c1_pos hl
  exact nonneg_of_mul_nonneg_right h1 (by positivity)

noncomputable def D0 (j : ℕ) : Pol := x (Vx.x j,0) (Vx.x (j+1),0) + x (Vx.x j,1) (Vx.x (j+1),1)
noncomputable def D1 (j : ℕ) : Pol := x (Vx.x j,0) (Vx.x (j+1),0) * x (Vx.x j,1) (Vx.x (j+1),1)
lemma Pt_eq (l : ℝ) (j : ℕ) : Pt l j = 1 + C l * (C l * D1 j + D0 j) := by unfold Pt D0 D1; ring

lemma swapP (l : ℝ) (s : Finset ℕ) : s ⊆ range 15 → ∀ R : Pol, (∀ k ∈ s, Inv k R) →
    E (R * ∏ j ∈ s, Pt l j) = E (R * ∏ j ∈ s, (C l * (C l * D1 j + D0 j))) := by
  induction s using Finset.induction_on with
  | empty => intro _ R _; simp
  | insert a s ha ih =>
    intro hs R hR
    have hs' : s ⊆ range 15 := (subset_insert _ _).trans hs
    have hne : ∀ k ∈ s, k ≠ a := fun k hk h => ha (h ▸ hk)
    rw [prod_insert ha, prod_insert ha]
    have iD : ∀ k ∈ s, Inv k (C l * (C l * D1 a + D0 a)) := by
      intro k hk
      have h1 := Inv_Pt l (hne k hk).symm
      rw [Pt_eq] at h1
      have h2 := h1.add (Inv.C (k := k) (-1))
      convert h2 using 1
      rw [C_neg, C_1]; ring
    rw [show R * (Pt l a * ∏ j ∈ s, Pt l j) = R * ∏ j ∈ s, Pt l j +
      R * (C l * (C l * D1 a + D0 a)) * ∏ j ∈ s, Pt l j by rw [Pt_eq l a]; ring, E_add,
      Inv.zero (k := a) (mem_range.1 (hs (mem_insert_self _ _)))
        ((hR a (mem_insert_self _ _)).mul (Inv.prod fun j hj => Inv_Pt l (hne j hj))), zero_add,
      ih hs' _ (fun k hk => (hR k (mem_insert_of_mem hk)).mul (iD k hk))]
    congr 1; ring

theorem final_nonneg (H : ∀ l : ℝ, 0 < l → ∀ M N, 0 ≤ E (Full l M N)) :
    0 ≤ E (G * (∏ k ∈ range 16, S k) * ∏ j ∈ range 15, D0 j) := by
  refine lim0 _ D1 _ _ fun l hl => ?_
  have h1 := step2 hl (H l hl)
  rw [show Path l * G * ∏ k ∈ range 16, S k = G * (∏ k ∈ range 16, S k) * ∏ j ∈ range 15, Pt l j by unfold Path; ring,
    swapP l _ subset_rfl _ (fun k _ => (Inv_G k).mul (Inv.prod fun j _ => Inv_S k j)),
    prod_mul_distrib, prod_const, card_range, ← C_pow, mul_left_comm, E_C] at h1
  exact nonneg_of_mul_nonneg_right h1 (by positivity)
end OMA.Aux_S_arxiv_2509_18788

namespace OMA.Aux_S_arxiv_2509_18788
open Classical MvPolynomial
open Vx (c)
open Finset

/-! a small verified evaluator -/
/-- points: 2k+i for path vertex k, layer i;  32+2h+i for hub h -/
def pt (n : ℕ) : W0 := if n < 32 then (Vx.x (n/2), if n % 2 = 0 then 0 else 1) else (c ((n-32)/2), if n % 2 = 0 then 0 else 1)

lemma nbf {a b : ℕ} (h : ¬ a = b) : Nat.beq a b = false := by
  cases h' : Nat.beq a b with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true h') h
lemma nbt (a : ℕ) : Nat.beq a a = true := Nat.beq_refl a

lemma bad_add (n : Sym2 W0 →₀ ℕ) : ∀ m : Sym2 W0 →₀ ℕ, ¬ ok m → ¬ ok (m + n) := by
  induction n using edge_ind with
  | h0 => intro m' h; rwa [add_zero]
  | h1 n a b ihn => intro m' h; rw [← add_assoc, ok_add]; exact fun k => ihn m' h k.1
lemma bad_ev {m : Sym2 W0 →₀ ℕ} (h : ¬ ok m) (p : Pol) : E (monomial m 1 * p) = 0 := by
  have := lin_ext (f := E.comp (LinearMap.mulLeft ℝ (monomial m 1))) (g := 0) (fun m' c' => by
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.zero_apply]
    rw [monomial_mul, ev_mon, val, if_neg (bad_add _ _ h), mul_zero]) p
  exact this

abbrev Fac := List (ℕ × ℕ)
noncomputable def facP (f : Fac) : Pol := (f.map fun e => x (pt e.1) (pt e.2)).sum
noncomputable def facsP (fs : List Fac) : Pol := (fs.map facP).prod

def mrg (r : ℕ → ℕ) (a b : ℕ) : ℕ → ℕ := fun p => if r p = r b then r a else r p
def v2 (r : ℕ → ℕ) : List Fac → ℤ
  | [] => (if r 0 = r 30 then 1 else 0) - (if r 0 = r 31 then 1 else 0)
  | f :: fs => (f.map fun e => if r e.1 = r e.2 then 0 else v2 (mrg r e.1 e.2) fs).sum

lemma mrg_iff (r : ℕ → ℕ) (a b p q : ℕ) : mrg r a b p = mrg r a b q ↔
    r p = r q ∨ (r p = r a ∧ r b = r q) ∨ (r p = r b ∧ r a = r q) := by
  unfold mrg; split_ifs <;> constructor <;> intro h <;> omega

lemma v2_sound (fs : List Fac) : ∀ (r : ℕ → ℕ) (m : Sym2 W0 →₀ ℕ), ok m →
    (∀ p q, r p = r q ↔ cn m (pt p) (pt q)) → E (monomial m 1 * facsP fs) = v2 r fs := by
  induction fs with
  | nil =>
    intro r m hm hr
    simp only [facsP, List.map_nil, List.prod_nil, mul_one, v2]
    rw [ev_mon, val, if_pos hm]
    have h0 : pt 0 = (Vx.x 0,0) := rfl
    have h1 : pt 30 = (Vx.x 15,0) := rfl
    have h2 : pt 31 = (Vx.x 15,1) := rfl
    simp only [hr, h0, h1, h2]; push_cast; rw [one_mul]
  | cons f fs ih =>
    intro r m hm hr
    have key : ∀ g : Fac, E (monomial m 1 * (facP g * facsP fs)) =
        ((g.map fun e => if r e.1 = r e.2 then 0 else v2 (mrg r e.1 e.2) fs).sum : ℤ) := by
      intro g
      induction g with
      | nil => simp [facP]
      | cons e g ihg =>
        have : monomial m 1 * (facP (e :: g) * facsP fs) =
          monomial (m + Finsupp.single s(pt e.1, pt e.2) 1) 1 * facsP fs + monomial m 1 * (facP g * facsP fs) := by
          rw [← mon_x]; simp only [facP, List.map_cons, List.sum_cons]; ring
        rw [this, E_add, ihg, List.map_cons, List.sum_cons]; push_cast; congr 1
        split_ifs with h
        · have hno : ¬ ok (m + Finsupp.single s(pt e.1, pt e.2) 1) := by
            rw [ok_add]; exact fun k => k.2 ((hr _ _).1 h)
          rw [bad_ev hno]
        · refine ih _ _ ((ok_add _ _ _).2 ⟨hm, fun k => h ((hr _ _).2 k)⟩) fun p q => ?_
          rw [mrg_iff, cn_add, hr, hr, hr, hr, hr]
    have := key f
    simp only [v2]
    rw [← this]; simp only [facsP, List.map_cons, List.prod_cons]

def liveB (p : ℕ) (fs : List Fac) : Prop := p = 0 ∨ p = 30 ∨ p = 31 ∨ ∃ f ∈ fs, ∃ e ∈ f, p = e.1 ∨ p = e.2

lemma v2_congr (fs : List Fac) : ∀ r r' : ℕ → ℕ, (∀ p q, liveB p fs → liveB q fs → (r p = r q ↔ r' p = r' q)) →
    v2 r fs = v2 r' fs := by
  induction fs with
  | nil =>
    intro r r' h
    simp only [v2]
    rw [if_congr (h 0 30 (by simp [liveB]) (by simp [liveB])) rfl rfl, if_congr (h 0 31 (by simp [liveB]) (by simp [liveB])) rfl rfl]
  | cons f fs ih =>
    intro r r' h
    simp only [v2]
    congr 1
    refine List.map_congr_left fun e he => ?_
    have l1 : liveB e.1 (f :: fs) := Or.inr (Or.inr (Or.inr ⟨f, by simp, e, he, Or.inl rfl⟩))
    have l2 : liveB e.2 (f :: fs) := Or.inr (Or.inr (Or.inr ⟨f, by simp, e, he, Or.inr rfl⟩))
    have up : ∀ p, liveB p fs → liveB p (f :: fs) := by
      rintro p (h | h | h | ⟨g, hg, hh⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr ⟨g, List.mem_cons_of_mem _ hg, hh⟩))
    rw [if_congr (h _ _ l1 l2) rfl (ih _ (mrg r' e.1 e.2) fun p q hp hq => ?_)]
    rw [mrg_iff, mrg_iff, h _ _ (up p hp) (up q hq), h _ _ (up p hp) l1, h _ _ l2 (up q hq),
      h _ _ (up p hp) l2, h _ _ l1 (up q hq)]

/-- position lookup -/
def look : List ℕ → List ℕ → ℕ → ℕ
  | a :: L, s :: S, p => bif Nat.beq a p then 2 * s else look L S p
  | _, _, p => 2 * p + 1
/-- canonical relabelling: index of first occurrence -/
def fidx : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: l, v => bif Nat.beq a v then 0 else fidx l v + 1

lemma fidx_inj (l : List ℕ) : ∀ v w, v ∈ l → (fidx l v = fidx l w ↔ v = w) := by
  induction l with
  | nil => intro v w h; simp at h
  | cons a l ih =>
    intro v w h
    simp only [fidx]
    by_cases h1 : a = v
    · subst h1
      by_cases h2 : a = w
      · subst h2; simp
      · have : Nat.beq a w = false := nbf h2
        rw [this]; simp [h2]
    · have e1 : Nat.beq a v = false := nbf h1
      have hv : v ∈ l := by rcases List.mem_cons.1 h with h | h; exact absurd h.symm h1; exact h
      by_cases h2 : a = w
      · subst h2; rw [e1]; simp; exact fun h => h1 h.symm
      · have e2 : Nat.beq a w = false := nbf h2
        rw [e1, e2]; simp only [cond_false, Nat.add_right_cancel_iff]; exact ih v w hv

lemma look_map (L : List ℕ) (g : ℕ → ℕ) (p : ℕ) :
    look L (L.map g) p = if p ∈ L then 2 * g p else 2 * p + 1 := by
  induction L with
  | nil => simp [look]
  | cons a L ih =>
    simp only [List.map_cons, look]
    by_cases h : a = p
    · subst h; simp
    · have : Nat.beq a p = false := nbf h
      rw [this, cond_false, ih]
      have h' : ¬ p = a := fun k => h k.symm
      simp [h']

/-- new state after merging a,b and restricting to live list L' -/
def nst (L S L' : List ℕ) (a b : ℕ) : List ℕ :=
  let ra := look L S a
  let rb := look L S b
  let vs := L'.map fun p => let rp := look L S p; bif Nat.beq rp rb then ra else rp
  vs.map (fidx vs)

lemma nst_sound (L S L' : List ℕ) (a b : ℕ) (fs : List Fac)
    (hodd : ∀ p, p ∉ L → look L S p = 2 * p + 1) (heven : ∀ p, p ∈ L → look L S p % 2 = 0)
    (hlive : ∀ p, liveB p fs → p ∈ L' ∨ (p ∉ L ∧ p ≠ a ∧ p ≠ b)) :
    v2 (mrg (look L S) a b) fs = v2 (look L' (nst L S L' a b)) fs := by
  set r := look L S with hr
  have hmr : ∀ p, (bif Nat.beq (r p) (r b) then r a else r p) = mrg r a b p := by
    intro p; unfold mrg
    by_cases h : r p = r b
    · simp [h]
    · have : Nat.beq (r p) (r b) = false := nbf h
      rw [this, if_neg h, cond_false]
  have hn : nst L S L' a b = L'.map fun p => fidx (L'.map (mrg r a b)) (mrg r a b p) := by
    unfold nst; simp only [← hr, hmr, List.map_map]; rfl
  have hinj : ∀ p q, p ∉ L → r q = r p → q = p := by
    intro p q hp h
    rw [hodd p hp] at h
    by_cases hq : q ∈ L
    · have := heven q hq; omega
    · rw [hodd q hq] at h; omega
  -- an untouched fresh point is alone
  have hal : ∀ p q, p ∉ L → p ≠ a → p ≠ b → (mrg r a b p = mrg r a b q ↔ p = q) := by
    intro p q hp ha hb
    rw [mrg_iff]
    constructor
    · rintro (h | ⟨h, _⟩ | ⟨h, _⟩)
      · exact (hinj p q hp h.symm).symm
      · exact absurd (hinj p a hp h.symm).symm ha
      · exact absurd (hinj p b hp h.symm).symm hb
    · rintro rfl; exact Or.inl rfl
  refine v2_congr _ _ _ fun p q hp hq => ?_
  rw [hn, look_map, look_map]
  by_cases h1 : p ∈ L' <;> by_cases h2 : q ∈ L'
  · rw [if_pos h1, if_pos h2]
    have := fidx_inj (L'.map (mrg r a b)) (mrg r a b p) (mrg r a b q) (List.mem_map_of_mem h1)
    rw [← this]; omega
  · rw [if_pos h1, if_neg h2]
    obtain ⟨k1, k2, k3⟩ := (hlive q hq).resolve_left h2
    rw [eq_comm, hal q p k1 k2 k3]
    constructor
    · rintro rfl; exact absurd h1 h2
    · intro h; omega
  · rw [if_neg h1, if_pos h2]
    obtain ⟨k1, k2, k3⟩ := (hlive p hp).resolve_left h1
    rw [hal p q k1 k2 k3]
    constructor
    · rintro rfl; exact absurd h2 h1
    · intro h; omega
  · rw [if_neg h1, if_neg h2]
    obtain ⟨k1, k2, k3⟩ := (hlive p hp).resolve_left h1
    rw [hal p q k1 k2 k3]; omega

/-- search tree of states with multiplicities -/
inductive Tr | lf | nd (k : ℕ) (s : List ℕ) (z : ℤ) (l r : Tr)
def leq : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: s, b :: t => bif Nat.beq a b then leq s t else false
  | _, _ => false
lemma leq_eq : ∀ s t, leq s t = true → s = t
  | [], [], _ => rfl
  | a :: s, b :: t, h => by
    simp only [leq] at h
    cases hb : Nat.beq a b with
    | false => rw [hb] at h; simp at h
    | true => rw [hb] at h; rw [Nat.eq_of_beq_eq_true hb, leq_eq s t h]
  | [], _ :: _, h => by simp [leq] at h
  | _ :: _, [], h => by simp [leq] at h
def hsh : List ℕ → ℕ → ℕ
  | [], a => (a * 40503 + 12345) % 1000003
  | b :: s, a => hsh s (a * 32 + b)
def ins (k : ℕ) (s : List ℕ) (z : ℤ) : Tr → Tr
  | .lf => .nd k s z .lf .lf
  | .nd k' s' z' l r => bif leq s s' then .nd k' s' (z + z') l r else
      bif Nat.blt k k' then .nd k' s' z' (ins k s z l) r else .nd k' s' z' l (ins k s z r)
def tsum (g : List ℕ → ℤ) : Tr → ℤ
  | .lf => 0
  | .nd _ s z l r => z * g s + tsum g l + tsum g r
lemma tsum_ins (g : List ℕ → ℤ) (k s z) : ∀ t, tsum g (ins k s z t) = z * g s + tsum g t
  | .lf => by simp [ins, tsum]
  | .nd k' s' z' l r => by
    simp only [ins]
    cases h : leq s s' with
    | true => rw [leq_eq _ _ h]; simp only [cond_true, tsum]; ring
    | false =>
      cases Nat.blt k k' <;> simp only [cond_true, cond_false, tsum, tsum_ins g k s z l, tsum_ins g k s z r] <;> ring

/-- process one state -/
def proc (L S L' : List ℕ) (z : ℤ) : Fac → Tr → Tr
  | [], t => t
  | e :: f, t => bif Nat.beq (look L S e.1) (look L S e.2) then proc L S L' z f t else
      let n := nst L S L' e.1 e.2
      proc L S L' z f (ins (hsh n 0) n z t)
def step (L L' : List ℕ) (f : Fac) : Tr → Tr → Tr
  | .lf, t => t
  | .nd _ s z l r, t => step L L' f r (step L L' f l (proc L s L' z f t))

/-- well-formed states -/
def wf (L : List ℕ) (S : List ℕ) : Prop := ∃ g : ℕ → ℕ, S = L.map g
def twf (L : List ℕ) : Tr → Prop
  | .lf => True
  | .nd _ s _ l r => wf L s ∧ twf L l ∧ twf L r
lemma twf_ins (L k s z) (hs : wf L s) : ∀ t, twf L t → twf L (ins k s z t)
  | .lf, _ => ⟨hs, trivial, trivial⟩
  | .nd k' s' z' l r, h => by
    simp only [ins]
    cases leq s s' with
    | true => exact h
    | false => cases Nat.blt k k' with
      | true => exact ⟨h.1, twf_ins L k s z hs l h.2.1, h.2.2⟩
      | false => exact ⟨h.1, h.2.1, twf_ins L k s z hs r h.2.2⟩
lemma wf_nst (L S L' a b) : wf L' (nst L S L' a b) := by
  unfold nst; simp only [List.map_map]; exact ⟨_, rfl⟩

def Good (L L' : List ℕ) (f : Fac) (fs : List Fac) : Prop :=
  ∀ e ∈ f, ∀ p, liveB p fs → p ∈ L' ∨ (p ∉ L ∧ p ≠ e.1 ∧ p ≠ e.2)

lemma proc_sound (L S L' : List ℕ) (z : ℤ) (fs : List Fac) (hS : wf L S) : ∀ (f : Fac) (t : Tr),
    Good L L' f fs → twf L' t →
    twf L' (proc L S L' z f t) ∧ tsum (fun s => v2 (look L' s) fs) (proc L S L' z f t) =
      z * (f.map fun e => if look L S e.1 = look L S e.2 then 0 else v2 (mrg (look L S) e.1 e.2) fs).sum
        + tsum (fun s => v2 (look L' s) fs) t
  | [], t, _, h => ⟨h, by simp [proc]⟩
  | e :: f, t, hg, h => by
    have hg' : Good L L' f fs := fun e' he' => hg e' (List.mem_cons_of_mem _ he')
    simp only [proc, List.map_cons, List.sum_cons]
    by_cases hh : look L S e.1 = look L S e.2
    · have : Nat.beq (look L S e.1) (look L S e.2) = true := by rw [hh]; exact nbt _
      rw [this, if_pos hh, cond_true, zero_add]
      exact proc_sound L S L' z fs hS f t hg' h
    · have : Nat.beq (look L S e.1) (look L S e.2) = false := nbf hh
      rw [this, if_neg hh, cond_false]
      obtain ⟨h1, h2⟩ := proc_sound L S L' z fs hS f _ hg' (twf_ins L' (hsh (nst L S L' e.1 e.2) 0) _ z (wf_nst L S L' e.1 e.2) t h)
      refine ⟨h1, ?_⟩
      rw [h2, tsum_ins, nst_sound L S L' e.1 e.2 fs ?_ ?_ (hg e (by simp))]
      · ring
      · obtain ⟨g, rfl⟩ := hS
        intro p hp; rw [look_map, if_neg hp]
      · obtain ⟨g, rfl⟩ := hS
        intro p hp; rw [look_map, if_pos hp]; omega

lemma step_sound (L L' : List ℕ) (f : Fac) (fs : List Fac) (hg : Good L L' f fs) : ∀ (T t : Tr), twf L T → twf L' t →
    twf L' (step L L' f T t) ∧ tsum (fun s => v2 (look L' s) fs) (step L L' f T t) =
      tsum (fun s => v2 (look L s) (f :: fs)) T + tsum (fun s => v2 (look L' s) fs) t
  | .lf, t, _, h => ⟨h, by simp [step, tsum]⟩
  | .nd k s z l r, t, hT, h => by
    simp only [step]
    obtain ⟨a1, a2⟩ := proc_sound L s L' z fs hT.1 f t hg h
    obtain ⟨b1, b2⟩ := step_sound L L' f fs hg l _ hT.2.1 a1
    obtain ⟨c1, c2⟩ := step_sound L L' f fs hg r _ hT.2.2 b1
    refine ⟨c1, ?_⟩
    rw [c2, b2, a2]; simp only [tsum, v2]; ring

/-- run with a schedule of live lists -/
def runT : List ℕ → List (Fac × List ℕ) → Tr → Tr
  | _, [], t => t
  | L, (f, L') :: q, t => runT L' q (step L L' f t .lf)
def lastL : List ℕ → List (Fac × List ℕ) → List ℕ
  | L, [] => L
  | _, (_, L') :: q => lastL L' q
def pts (fs : List Fac) : List ℕ := 0 :: 30 :: 31 :: fs.flatMap fun f => f.flatMap fun e => [e.1, e.2]
def chk : List ℕ → List (Fac × List ℕ) → Bool
  | _, [] => true
  | L, (f, L') :: q => (f.all fun e => (pts (q.map Prod.fst)).all fun p =>
      L'.elem p || (!(L.elem p) && !(Nat.beq p e.1) && !(Nat.beq p e.2))) && chk L' q
lemma live_pts {p fs} (h : liveB p fs) : p ∈ pts fs := by
  unfold pts
  rcases h with h | h | h | ⟨f, hf, e, he, h⟩
  · simp [h]
  · simp [h]
  · simp [h]
  · refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_))
    refine List.mem_flatMap.2 ⟨f, hf, List.mem_flatMap.2 ⟨e, he, ?_⟩⟩
    rcases h with h | h <;> simp [h]

lemma run_sound : ∀ (q : List (Fac × List ℕ)) (L : List ℕ) (t : Tr), chk L q = true → twf L t →
    tsum (fun s => v2 (look (lastL L q) s) []) (runT L q t) = tsum (fun s => v2 (look L s) (q.map Prod.fst)) t
  | [], L, t, _, _ => rfl
  | (f, L') :: q, L, t, hc, ht => by
    simp only [chk, Bool.and_eq_true] at hc
    have hg : Good L L' f (q.map Prod.fst) := by
      intro e he p hp
      have := List.all_eq_true.1 (List.all_eq_true.1 hc.1 e he) p (live_pts hp)
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.elem_eq_mem, decide_eq_true_eq,
        decide_eq_false_iff_not, and_assoc] at this
      rcases this with h | ⟨h1, h2, h3⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1, fun k => by rw [k, nbt] at h2; exact absurd h2 (by simp), fun k => by rw [k, nbt] at h3; exact absurd h3 (by simp)⟩
    obtain ⟨h1, h2⟩ := step_sound L L' f (q.map Prod.fst) hg t .lf ht trivial
    simp only [runT, lastL, List.map_cons]
    rw [run_sound q L' _ hc.2 h1, h2]; simp [tsum]

lemma pt_inj (p q : ℕ) : 2 * p + 1 = 2 * q + 1 ↔ p = q := by omega
end OMA.Aux_S_arxiv_2509_18788

namespace OMA.Aux_S_arxiv_2509_18788
open Classical MvPolynomial
open Vx (c)
open Finset
def sched : List (Fac × List ℕ) := [
  ([(42,43)], [42]),
  ([(20,34),(21,34)], [20,21,34,42]),
  ([(40,41)], [20,21,34,40,42]),
  ([(32,33)], [20,21,32,34,40,42]),
  ([(38,39)], [20,21,32,34,38,40,42]),
  ([(16,18),(17,19)], [16,17,18,19,20,21,32,34,38,40,42]),
  ([(46,47)], [16,17,18,19,20,21,32,34,38,40,42,46]),
  ([(44,45)], [16,17,18,19,20,21,32,34,38,40,42,44,46]),
  ([(2,34),(3,34)], [2,3,16,17,18,19,20,21,32,34,38,40,42,44,46]),
  ([(36,37)], [2,3,16,17,18,19,20,21,32,34,36,38,40,42,44,46]),
  ([(34,35)], [2,3,16,17,18,19,20,21,32,36,38,40,42,44,46]),
  ([(18,20),(19,21)], [2,3,16,17,18,19,20,21,32,36,38,40,42,44,46]),
  ([(0,2),(1,3)], [0,1,2,3,16,17,18,19,20,21,32,36,38,40,42,44,46]),
  ([(2,4),(3,5)], [0,1,4,5,16,17,18,19,20,21,32,36,38,40,42,44,46]),
  ([(20,22),(21,23)], [0,1,4,5,16,17,18,19,22,23,32,36,38,40,42,44,46]),
  ([(18,36),(19,36)], [0,1,4,5,16,17,22,23,32,36,38,40,42,44,46]),
  ([(4,36),(5,36)], [0,1,4,5,16,17,22,23,32,38,40,42,44,46]),
  ([(4,6),(5,7)], [0,1,6,7,16,17,22,23,32,38,40,42,44,46]),
  ([(0,32),(1,32)], [0,6,7,16,17,22,23,32,38,40,42,44,46]),
  ([(22,32),(23,32)], [0,6,7,16,17,22,23,38,40,42,44,46]),
  ([(22,24),(23,25)], [0,6,7,16,17,24,25,38,40,42,44,46]),
  ([(14,16),(15,17)], [0,6,7,14,15,16,17,24,25,38,40,42,44,46]),
  ([(16,38),(17,38)], [0,6,7,14,15,24,25,38,40,42,44,46]),
  ([(6,38),(7,38)], [0,6,7,14,15,24,25,40,42,44,46]),
  ([(6,8),(7,9)], [0,8,9,14,15,24,25,40,42,44,46]),
  ([(24,46),(25,46)], [0,8,9,14,15,24,25,40,42,44,46]),
  ([(24,26),(25,27)], [0,8,9,14,15,26,27,40,42,44,46]),
  ([(14,46),(15,46)], [0,8,9,14,15,26,27,40,42,44]),
  ([(12,14),(13,15)], [0,8,9,12,13,26,27,40,42,44]),
  ([(12,44),(13,44)], [0,8,9,12,13,26,27,40,42,44]),
  ([(10,12),(11,13)], [0,8,9,10,11,26,27,40,42,44]),
  ([(26,44),(27,44)], [0,8,9,10,11,26,27,40,42]),
  ([(26,28),(27,29)], [0,8,9,10,11,28,29,40,42]),
  ([(8,10),(9,11)], [0,8,9,10,11,28,29,40,42]),
  ([(8,40),(9,40)], [0,10,11,28,29,40,42]),
  ([(10,42),(11,42)], [0,28,29,40,42]),
  ([(28,42),(29,42)], [0,28,29,40]),
  ([(28,30),(29,31)], [0,30,31,40]),
  ([(30,40),(31,40)], [0,30,31])]

lemma pt_injective {p q : ℕ} (h : pt p = pt q) : p = q := by
  unfold pt at h
  split_ifs at h with h1 h2 h3 h4 h5 h6 h7 h8 h9 <;> simp at h <;> omega

lemma chk_sched : chk [] sched = true := by decide +kernel
def finval : Tr → ℤ := fun t => tsum (fun s => v2 (look (lastL [] sched) s) []) t
lemma run_sched : finval (runT [] sched (.nd 0 [] 1 .lf .lf)) = -544 := by decide +kernel

lemma facs_eq : facsP (sched.map Prod.fst) = G * (∏ k ∈ range 16, S k) * ∏ j ∈ range 15, D0 j := by
  have hS : ∀ k, k < 16 → facP [(2*k, 32+2*lt k), (2*k+1, 32+2*lt k)] = S k := by
    intro k hk
    have e1 : pt (2*k) = (Vx.x k, 0) := by unfold pt; rw [if_pos (by omega), if_pos (by omega)]; congr 2; omega
    have e2 : pt (2*k+1) = (Vx.x k, 1) := by unfold pt; rw [if_pos (by omega), if_neg (by omega)]; congr 2; omega
    have e3 : pt (32+2*lt k) = (c (lt k), 0) := by unfold pt; rw [if_neg (by omega), if_pos (by omega)]; congr 2; omega
    simp only [facP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, e1, e2, e3]; rfl
  have hD : ∀ k, k < 15 → facP [(2*k, 2*k+2), (2*k+1, 2*k+3)] = D0 k := by
    intro k hk
    have e1 : pt (2*k) = (Vx.x k, 0) := by unfold pt; rw [if_pos (by omega), if_pos (by omega)]; congr 2; omega
    have e2 : pt (2*k+1) = (Vx.x k, 1) := by unfold pt; rw [if_pos (by omega), if_neg (by omega)]; congr 2; omega
    have e3 : pt (2*k+2) = (Vx.x (k+1), 0) := by unfold pt; rw [if_pos (by omega), if_pos (by omega)]; congr 2; omega
    have e4 : pt (2*k+3) = (Vx.x (k+1), 1) := by unfold pt; rw [if_pos (by omega), if_neg (by omega)]; congr 2; omega
    simp only [facP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, e1, e2, e3, e4]; rfl
  have hG : ∀ h, facP [(32+2*h, 33+2*h)] = ee h := by
    intro h
    have e1 : pt (32+2*h) = (c h, 0) := by unfold pt; rw [if_neg (by omega), if_pos (by omega)]; congr 2; omega
    have e2 : pt (33+2*h) = (c h, 1) := by unfold pt; rw [if_neg (by omega), if_neg (by omega)]; congr 2; omega
    simp only [facP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, e1, e2]; rfl
  have hl : facsP (sched.map Prod.fst) = [ee 5, S 10, ee 4, ee 0, ee 3, D0 8, ee 7, ee 6, S 1, ee 2, ee 1, D0 9, D0 0, D0 1, D0 10, S 9, S 2, D0 2, S 0, S 11, D0 11, D0 7, S 8, S 3, D0 3, S 12, D0 12, S 7, D0 6, S 6, D0 5, S 13, D0 13, D0 4, S 4, S 5, S 14, D0 14, S 15].prod := by
    unfold facsP; congr 1
    simp only [sched, List.map_cons, List.map_nil]
    simp only [List.cons.injEq, and_true]
    refine ⟨hG 5, hS 10 (by norm_num), hG 4, hG 0, hG 3, hD 8 (by norm_num), hG 7, hG 6, hS 1 (by norm_num), hG 2, hG 1, hD 9 (by norm_num), hD 0 (by norm_num), hD 1 (by norm_num), hD 10 (by norm_num), hS 9 (by norm_num), hS 2 (by norm_num), hD 2 (by norm_num), hS 0 (by norm_num), hS 11 (by norm_num), hD 11 (by norm_num), hD 7 (by norm_num), hS 8 (by norm_num), hS 3 (by norm_num), hD 3 (by norm_num), hS 12 (by norm_num), hD 12 (by norm_num), hS 7 (by norm_num), hD 6 (by norm_num), hS 6 (by norm_num), hD 5 (by norm_num), hS 13 (by norm_num), hD 13 (by norm_num), hD 4 (by norm_num), hS 4 (by norm_num), hS 5 (by norm_num), hS 14 (by norm_num), hD 14 (by norm_num), hS 15 (by norm_num)⟩
  rw [hl]
  unfold G
  simp only [prod_range_succ, prod_range_zero, List.prod_cons, List.prod_nil]
  ring

theorem final_val : E (G * (∏ k ∈ range 16, S k) * ∏ j ∈ range 15, D0 j) = -544 := by
  rw [← facs_eq]
  have h1 := v2_sound (sched.map Prod.fst) (look [] []) 0 ok_zero (fun p q => by
    rw [cn_zero]
    show 2*p+1 = 2*q+1 ↔ _
    exact ⟨fun h => by rw [show p = q by omega], fun h => by rw [pt_injective h]⟩)
  rw [show (monomial (0 : Sym2 W0 →₀ ℕ) (1:ℝ)) = 1 from rfl, one_mul] at h1
  rw [h1]
  have h2 := run_sound sched [] (.nd 0 [] 1 .lf .lf) chk_sched ⟨⟨id, rfl⟩, trivial, trivial⟩
  have h3 := run_sched
  unfold finval at h3
  rw [h2] at h3
  simp only [tsum, one_mul, add_zero] at h3
  rw [h3]; norm_num

theorem contra (H : ∀ l : ℝ, 0 < l → ∀ M N, 0 ≤ E (Full l M N)) : False := by
  have := final_nonneg H
  rw [final_val] at this; norm_num at this
end OMA.Aux_S_arxiv_2509_18788

namespace OMA.Aux_S_arxiv_2509_18788
open Classical MvPolynomial
open Finset

section wt
variable {W : Type}
noncomputable def ind (F : Finset (Sym2 W)) : Sym2 W →₀ ℕ := ∑ e ∈ F, Finsupp.single e 1
lemma ind_apply (F : Finset (Sym2 W)) (e : Sym2 W) : ind F e = if e ∈ F then 1 else 0 := by
  unfold ind; rw [Finsupp.finset_sum_apply]; simp [Finsupp.single_apply]
lemma gr_ind (F : Finset (Sym2 W)) : gr (ind F) = SimpleGraph.fromEdgeSet (F : Set (Sym2 W)) := by
  unfold gr; congr 1; ext e; simp [ind_apply]
lemma ok_ind (F : Finset (Sym2 W)) (h : ∀ e ∈ F, ¬ e.IsDiag) :
    ok (ind F) ↔ (SimpleGraph.fromEdgeSet (F : Set (Sym2 W))).IsAcyclic := by
  unfold ok; rw [gr_ind]
  refine ⟨fun h => h.2.2, fun h' => ⟨fun e => by rw [ind_apply]; split_ifs <;> simp, fun e he => h e ?_, h'⟩⟩
  by_contra hh; exact he (by rw [ind_apply, if_neg hh])
lemma prod_ind (l : ℝ) (F : Finset (Sym2 W)) :
    (∏ e ∈ F, (C l * X e) : MvPolynomial (Sym2 W) ℝ) = monomial (ind F) (l ^ F.card) := by
  induction F using Finset.induction_on with
  | empty => simp [ind]
  | insert a s ha ih =>
    have hi : ind (insert a s) = Finsupp.single a 1 + ind s := by unfold ind; rw [sum_insert ha]
    rw [prod_insert ha, ih, card_insert_of_notMem ha, hi, X, C_mul_monomial, monomial_mul, mul_one, pow_succ, mul_comm l]
end wt

open OMA.S_arxiv_2509_18788 in
lemma weight_eq {V : Type} [Fintype V] [DecidableEq V] (Gr : SimpleGraph V) (l : ℝ) (u v : V)
    (T : Finset (Sym2 (V × Fin 2))) (hT : ∀ e, e ∈ T ↔ e ∈ (bunkbed Gr).edgeSet) :
    forestWeight Gr l (fun F => Conn F (u,0) (v,0)) - forestWeight Gr l (fun F => Conn F (u,0) (v,1)) =
      ev (u,0) (v,0) (v,1) (∏ e ∈ T, (1 + C l * X e)) := by
  unfold forestWeight
  have hT' : (bunkbed Gr).edgeFinset = T := by ext e; rw [SimpleGraph.mem_edgeFinset, hT]
  rw [hT', prod_one_add, map_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun F hF => ?_
  have hd : ∀ e ∈ F, ¬ e.IsDiag := fun e he =>
    SimpleGraph.not_isDiag_of_mem_edgeSet _ ((hT e).1 (mem_powerset.1 hF he))
  rw [prod_ind, ev_mon]
  unfold val cn
  rw [gr_ind]
  simp only [ok_ind F hd, Conn]
  by_cases h1 : (SimpleGraph.fromEdgeSet (F : Set (Sym2 (V × Fin 2)))).IsAcyclic <;>
  by_cases h2 : (SimpleGraph.fromEdgeSet (F : Set (Sym2 (V × Fin 2)))).Reachable (u,0) (v,0) <;>
  by_cases h3 : (SimpleGraph.fromEdgeSet (F : Set (Sym2 (V × Fin 2)))).Reachable (u,0) (v,1) <;>
  simp [h1, h2, h3]

section graph
variable (M N : ℕ)
abbrev Vt := Fin 16 ⊕ Fin 8 ⊕ (Fin 8 × Fin M) ⊕ (Fin 16 × Fin N)
def ph {M N : ℕ} : Vt M N → Vx
  | .inl k => .x k
  | .inr (.inl h) => .c h
  | .inr (.inr (.inl q)) => .z q.1 q.2
  | .inr (.inr (.inr q)) => .y q.1 q.2
lemma ph_inj : Function.Injective (ph (M := M) (N := N)) := by
  rintro (a | a | ⟨a, a'⟩ | ⟨a, a'⟩) (b | b | ⟨b, b'⟩ | ⟨b, b'⟩) h <;>
    simp only [ph, Vx.x.injEq, Vx.c.injEq, Vx.z.injEq, Vx.y.injEq, reduceCtorEq] at h
  · rw [Fin.ext h]
  · rw [Fin.ext h]
  · rw [Fin.ext h.1, Fin.ext h.2]
  · rw [Fin.ext h.1, Fin.ext h.2]
def rl : Vx → Vx → Prop
  | .x j, .x k => j + 1 = k
  | .x k, .y k' _ => k = k'
  | .c h, .y k _ => h = lt k
  | .c h, .z h' _ => h = h'
  | _, _ => False
def Gm : SimpleGraph (Vt M N) := SimpleGraph.fromRel fun a b => rl (ph a) (ph b)
def fW : Vt M N × Fin 2 → W0 := fun a => (ph a.1, a.2)
lemma fW_inj : Function.Injective (fW M N) := by
  rintro ⟨a, i⟩ ⟨b, j⟩ h
  simp only [fW, Prod.mk.injEq] at h
  rw [ph_inj M N h.1, h.2]

abbrev Ix := (Fin 15 × Fin 2) ⊕ Fin 16 ⊕ Fin 8 ⊕ ((Fin 8 × Fin M) × Fin 2) ⊕ (Fin 8 × Fin M) ⊕
  ((Fin 16 × Fin N) × Fin 2) ⊕ ((Fin 16 × Fin N) × Fin 2) ⊕ (Fin 16 × Fin N)
def ltF (k : Fin 16) : Fin 8 := ⟨lt k, lt_lt _⟩
/-- edges of the bunkbed graph -/
def ed' {M N : ℕ} : Ix M N → Sym2 (Vt M N × Fin 2)
  | .inl (j, i) => s((.inl j.castSucc, i), (.inl j.succ, i))
  | .inr (.inl k) => s((.inl k, 0), (.inl k, 1))
  | .inr (.inr (.inl h)) => s((.inr (.inl h), 0), (.inr (.inl h), 1))
  | .inr (.inr (.inr (.inl (q, i)))) => s((.inr (.inl q.1), i), (.inr (.inr (.inl q)), i))
  | .inr (.inr (.inr (.inr (.inl q)))) => s((.inr (.inr (.inl q)), 0), (.inr (.inr (.inl q)), 1))
  | .inr (.inr (.inr (.inr (.inr (.inl (q, i)))))) => s((.inl q.1, i), (.inr (.inr (.inr q)), i))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl (q, i))))))) => s((.inr (.inl (ltF q.1)), i), (.inr (.inr (.inr q)), i))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr q)))))) => s((.inr (.inr (.inr q)), 0), (.inr (.inr (.inr q)), 1))

lemma ed_inj : Function.Injective (ed' (M := M) (N := N)) := by
  rintro (⟨a, i⟩ | a | a | ⟨a, i⟩ | a | ⟨a, i⟩ | ⟨a, i⟩ | a) (⟨b, j⟩ | b | b | ⟨b, j⟩ | b | ⟨b, j⟩ | ⟨b, j⟩ | b) h <;>
    simp only [ed', Sym2.eq_iff, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and, and_false,
      or_false, false_or, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h ⊢
  · rcases h with h | h
    · exact ⟨h.1.1, h.1.2⟩
    · omega
  all_goals first
    | exact h.1.1
    | (rcases h with h | h <;> first | exact h.1.1 | exact absurd h.1.2 (by decide))
    | exact ⟨h.2.1, h.1.2⟩
    | skip
  · rcases h with h | h <;> omega
  · rcases h with h | h <;> omega

lemma prod2 {α : Type} [Fintype α] (f : α × Fin 2 → Pol) : ∏ q, f q = ∏ a, (f (a,0) * f (a,1)) := by
  rw [Fintype.prod_prod_type]; exact prod_congr rfl fun a _ => Fin.prod_univ_two _

lemma prodF (a b : ℕ) (f : ℕ × ℕ → Pol) :
    ∏ q ∈ range a ×ˢ range b, f q = ∏ q : Fin a × Fin b, f (q.1, q.2) := by
  rw [prod_product, Fintype.prod_prod_type, prod_range]
  exact prod_congr rfl fun i _ => by rw [prod_range]

lemma Full_eq (l : ℝ) : Full l M N = ∏ i : Ix M N, (1 + C l * X (Sym2.map (fW M N) (ed' i))) := by
  simp only [Fintype.prod_sum_type]
  have e1 : Path l = ∏ q : Fin 15 × Fin 2, (1 + C l * X (Sym2.map (fW M N) (ed' (.inl q)))) := by
    unfold Path; rw [prod_range, Fintype.prod_prod_type]
    refine prod_congr rfl fun j _ => ?_
    rw [Fin.prod_univ_two]; rfl
  have e2 : ∏ k ∈ range 16, (1 + C l * Q k) = ∏ k : Fin 16, (1 + C l * X (Sym2.map (fW M N) (ed' (.inr (.inl k))))) := by
    rw [prod_range]; rfl
  have e3 : ∏ k ∈ range 8, (1 + C l * ee k) = ∏ k : Fin 8, (1 + C l * X (Sym2.map (fW M N) (ed' (.inr (.inr (.inl k)))))) := by
    rw [prod_range]; rfl
  have e4 : ∏ q ∈ range 8 ×ˢ range M, Zz l q.1 q.2 =
      (∏ q : (Fin 8 × Fin M) × Fin 2, (1 + C l * X (Sym2.map (fW M N) (ed' (.inr (.inr (.inr (.inl q)))))))) *
      ∏ q : Fin 8 × Fin M, (1 + C l * X (Sym2.map (fW M N) (ed' (.inr (.inr (.inr (.inr (.inl q)))))))) := by
    rw [prodF, prod2, ← prod_mul_distrib]
    rfl
  have e5 : ∏ q ∈ range 16 ×ˢ range N, Yy l q.1 q.2 =
      (∏ q : (Fin 16 × Fin N) × Fin 2, (1 + C l * X (Sym2.map (fW M N) (ed' (.inr (.inr (.inr (.inr (.inr (.inl q)))))))))) *
      ((∏ q : (Fin 16 × Fin N) × Fin 2, (1 + C l * X (Sym2.map (fW M N) (ed' (.inr (.inr (.inr (.inr (.inr (.inr (.inl q))))))))))) *
      ∏ q : Fin 16 × Fin N, (1 + C l * X (Sym2.map (fW M N) (ed' (.inr (.inr (.inr (.inr (.inr (.inr (.inr q))))))))))) := by
    rw [prodF, prod2, prod2, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun q _ => ?_
    have : ∀ a b c d e : Pol, a * b * (c * d * e) = a * c * (b * d * e) := by intros; ring
    unfold Yy; rw [this]; rfl
  unfold Full
  rw [e1, e2, e3, e4, e5]
  simp only [mul_assoc]

lemma ed_dir (a b : Vt M N) (i j : Fin 2) (h : (a = b ∧ i ≠ j) ∨ (i = j ∧ rl (ph a) (ph b))) :
    ∃ t : Ix M N, ed' t = s((a, i), (b, j)) := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · have key : s((a, i), (a, j)) = s((a, (0 : Fin 2)), (a, (1 : Fin 2))) := by
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd rfl h | exact Sym2.eq_swap
    rw [key]
    rcases a with a | a | a | a
    · exact ⟨.inr (.inl a), rfl⟩
    · exact ⟨.inr (.inr (.inl a)), rfl⟩
    · exact ⟨.inr (.inr (.inr (.inr (.inl a)))), rfl⟩
    · exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr a)))))), rfl⟩
  · rcases a with a | a | a | a <;> rcases b with b | b | b | b <;> simp only [rl, ph] at h
    · refine ⟨.inl (⟨a, by omega⟩, i), ?_⟩
      have : (Fin.succ (⟨a, by omega⟩ : Fin 15)) = b := Fin.ext h
      simp only [ed', this]; rfl
    · refine ⟨.inr (.inr (.inr (.inr (.inr (.inl (b, i)))))), ?_⟩
      simp only [ed', Fin.ext h]
    · refine ⟨.inr (.inr (.inr (.inl (b, i)))), ?_⟩
      simp only [ed', Fin.ext h]
    · refine ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inl (b, i))))))), ?_⟩
      have : ltF b.1 = a := Fin.ext h.symm
      simp only [ed', this]

lemma ed_mem (e : Sym2 (Vt M N × Fin 2)) :
    e ∈ (OMA.S_arxiv_2509_18788.bunkbed (Gm M N)).edgeSet ↔ ∃ i : Ix M N, ed' i = e := by
  constructor
  · induction e using Sym2.ind with
    | _ p q =>
      obtain ⟨a, i⟩ := p; obtain ⟨b, j⟩ := q
      intro h
      rw [SimpleGraph.mem_edgeSet] at h
      simp only [OMA.S_arxiv_2509_18788.bunkbed, Gm, SimpleGraph.fromRel_adj] at h
      rcases h with ⟨_, (h | ⟨h, _, h' | h'⟩) | (h | ⟨h, _, h' | h'⟩)⟩
      · exact ed_dir M N a b i j (Or.inl h)
      · exact ed_dir M N a b i j (Or.inr ⟨h, h'⟩)
      · rw [Sym2.eq_swap]; exact ed_dir M N b a j i (Or.inr ⟨h.symm, h'⟩)
      · rw [Sym2.eq_swap]; exact ed_dir M N b a j i (Or.inl h)
      · rw [Sym2.eq_swap]; exact ed_dir M N b a j i (Or.inr ⟨h, h'⟩)
      · exact ed_dir M N a b i j (Or.inr ⟨h.symm, h'⟩)
  · rintro ⟨t, rfl⟩
    have post : ∀ a : Vt M N, s((a, (0 : Fin 2)), (a, (1 : Fin 2))) ∈ (OMA.S_arxiv_2509_18788.bunkbed (Gm M N)).edgeSet := by
      intro a
      rw [SimpleGraph.mem_edgeSet]
      simp only [OMA.S_arxiv_2509_18788.bunkbed, SimpleGraph.fromRel_adj]
      refine ⟨by simp, Or.inl ?_⟩; simp
    have hor : ∀ (a b : Vt M N) (i : Fin 2), a ≠ b → rl (ph a) (ph b) →
        s((a, i), (b, i)) ∈ (OMA.S_arxiv_2509_18788.bunkbed (Gm M N)).edgeSet := by
      intro a b i hab h
      rw [SimpleGraph.mem_edgeSet]
      simp only [OMA.S_arxiv_2509_18788.bunkbed, Gm, SimpleGraph.fromRel_adj]
      refine ⟨by simp [hab], Or.inl ?_⟩; simp [hab, h]
    rcases t with ⟨a, i⟩ | a | a | ⟨a, i⟩ | a | ⟨a, i⟩ | ⟨a, i⟩ | a
    · exact hor _ _ _ (by simp [Fin.ext_iff]) (by simp [rl, ph])
    · exact post _
    · exact post _
    · exact hor _ _ _ (by simp) (by simp [rl, ph])
    · exact post _
    · exact hor _ _ _ (by simp) (by simp [rl, ph])
    · exact hor _ _ _ (by simp) (by simp [rl, ph, ltF])
    · exact post _
end graph

theorem main_false (H : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (lam : ℝ), 0 < lam →
      ∀ u v : V,
        OMA.S_arxiv_2509_18788.forestWeight G lam (fun F => OMA.S_arxiv_2509_18788.Conn F (u, 0) (v, 1)) ≤
          OMA.S_arxiv_2509_18788.forestWeight G lam (fun F => OMA.S_arxiv_2509_18788.Conn F (u, 0) (v, 0))) : False := by
  refine contra fun l hl M N => ?_
  have h := H (Vt M N) (Gm M N) l hl (.inl 0) (.inl 15)
  set T : Finset (Sym2 (Vt M N × Fin 2)) := (OMA.S_arxiv_2509_18788.bunkbed (Gm M N)).edgeFinset with hT
  have h1 := weight_eq (Gm M N) l (.inl 0) (.inl 15) T (fun e => by rw [hT, SimpleGraph.mem_edgeFinset])
  have h2 : 0 ≤ ev ((.inl 0, 0) : Vt M N × Fin 2) (.inl 15, 0) (.inl 15, 1) (∏ e ∈ T, (1 + C l * X e)) := by
    rw [← h1]; linarith
  rw [← ev_map _ _ _ (fW_inj M N), map_prod] at h2
  have h3 : ∏ e ∈ T, (rename (Sym2.map (fW M N))) (1 + C l * X e : MvPolynomial _ ℝ) = Full l M N := by
    have hT2 : T = univ.image (ed' (M := M) (N := N)) := by
      ext e
      rw [hT, SimpleGraph.mem_edgeFinset, ed_mem]; simp
    rw [Full_eq, hT2, prod_image (fun a _ b _ hab => ed_inj M N hab)]
    refine prod_congr rfl fun e _ => ?_
    simp
  rw [h3] at h2
  exact h2
end OMA.Aux_S_arxiv_2509_18788

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2509_18788.main) := by
  intro H
  exact OMA.Aux_S_arxiv_2509_18788.main_false (fun V _ _ G lam h u v => H V G lam h u v)
