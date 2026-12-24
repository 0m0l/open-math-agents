import OMAStatements.S_mo_81327
import Mathlib

namespace OMA_H_O
open OMA.S_mo_81327 OMA.S_mo_81327.MO81

abbrev Pr : Type := {p : ℕ // p.Prime}
instance (p : Pr) : Fact (p:ℕ).Prime := ⟨p.2⟩

abbrev G : Type := (∀ p : Pr, ZMod p) × ℚ × ℚ

def K (M : ℕ) : AddSubgroup G where
  carrier := {y | ∀ p : Pr, (p:ℕ) ≤ M → y.1 p = 0}
  zero_mem' := by intro p _; rfl
  add_mem' := by
    intro a b ha hb p hp
    have h1 := ha p hp
    have h2 := hb p hp
    simp [h1, h2]
  neg_mem' := by
    intro a ha p hp
    have h1 := ha p hp
    simp [h1]

lemma K_mono {M M' : ℕ} (h : M ≤ M') {x : G} (hx : x ∈ K M') : x ∈ K M :=
  fun p hp => hx p (hp.trans h)

lemma cne {M : ℕ} {c : ℤ} (hc : c ≠ 0) (hM : |c| ≤ M) (p : Pr) (hp : ¬ (p:ℕ) ≤ M) :
    (c : ZMod p) ≠ 0 := by
  intro h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  have := Int.le_of_dvd (abs_pos.mpr hc) ((dvd_abs _ _).mpr h)
  omega

lemma canc {M : ℕ} {c : ℤ} (hc : c ≠ 0) (hM : |c| ≤ M) {y : G} (h : c • y = 0) (hy : y ∈ K M) :
    y = 0 := by
  have hq : (c:ℚ) ≠ 0 := by exact_mod_cast hc
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext p
    by_cases hp : (p:ℕ) ≤ M
    · exact hy p hp
    · have h1 : c • y.1 p = 0 := congrFun (congrArg Prod.fst h) p
      rw [zsmul_eq_mul] at h1
      exact (mul_eq_zero.mp h1).resolve_left (cne hc hM p hp)
  · have h1 : c • y.2.1 = 0 := congrArg (fun z : G => z.2.1) h
    rw [zsmul_eq_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left hq
  · have h1 : c • y.2.2 = 0 := congrArg (fun z : G => z.2.2) h
    rw [zsmul_eq_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left hq

lemma solve {M : ℕ} {c : ℤ} (hc : c ≠ 0) (hM : |c| ≤ M) {e : G} (he : e ∈ K M) :
    ∃ z ∈ K M, c • z = e := by
  have hq : (c:ℚ) ≠ 0 := by exact_mod_cast hc
  refine ⟨(fun p => (c : ZMod p)⁻¹ * e.1 p, (c:ℚ)⁻¹ * e.2.1, (c:ℚ)⁻¹ * e.2.2), ?_, ?_⟩
  · intro p hp
    have := he p hp
    simp [this]
  · refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext p
      show c • ((c : ZMod p)⁻¹ * e.1 p) = e.1 p
      by_cases hp : (p:ℕ) ≤ M
      · have := he p hp
        simp [this]
      · rw [zsmul_eq_mul, mul_inv_cancel_left₀ (cne hc hM p hp)]
    · show c • ((c:ℚ)⁻¹ * e.2.1) = e.2.1
      rw [zsmul_eq_mul, mul_inv_cancel_left₀ hq]
    · show c • ((c:ℚ)⁻¹ * e.2.2) = e.2.2
      rw [zsmul_eq_mul, mul_inv_cancel_left₀ hq]

lemma code (M : ℕ) : ∃ (T : Type) (_ : Finite T) (f : G → T), ∀ x y, f x = f y → x - y ∈ K M := by
  have h1 : Finite {p : Pr // (p:ℕ) ≤ M} :=
    Finite.of_injective (fun p => (⟨p.1.1, Nat.lt_succ_of_le p.2⟩ : Fin (M+1))) (by
      intro p q h
      have h' : p.1.1 = q.1.1 := congrArg Fin.val h
      exact Subtype.ext (Subtype.ext h'))
  have h2 : ∀ p : {p : Pr // (p:ℕ) ≤ M}, Finite (ZMod p.1) := by
    intro p
    haveI : NeZero (p.1:ℕ) := ⟨p.1.2.ne_zero⟩
    infer_instance
  refine ⟨∀ p : {p : Pr // (p:ℕ) ≤ M}, ZMod p.1, inferInstance, fun x p => x.1 p.1, ?_⟩
  intro x y h p hp
  have := congrFun h ⟨p, hp⟩
  exact sub_eq_zero.mpr this

def L {n : ℕ} (c : Fin n → ℤ) (a : Fin n → G) : G := ∑ i, c i • a i

def Alg {n : ℕ} (M : ℕ) (x : G) (y : Fin n → G) : Prop :=
  ∃ (c0 : ℤ) (c : Fin n → ℤ), c0 ≠ 0 ∧ |c0| ≤ M ∧ (∀ i, |c i| ≤ M) ∧ c0 • x + L c y = 0

lemma finC (n M : ℕ) : {c : Fin n → ℤ | ∀ i, |c i| ≤ M}.Finite := by
  have := Set.Finite.pi' (fun _ : Fin n => Set.finite_Icc (-(M:ℤ)) M)
  refine this.subset ?_
  intro c hc i
  exact abs_le.mp (hc i)

lemma avoid {n : ℕ} (M : ℕ) {J : Type} [Finite J] (y : J → Fin n → G) (x : G) :
    ∃ x', x' - x ∈ K M ∧ ∀ j, ¬ Alg M x' (y j) := by
  have hf : ((fun t : J × ℤ × (Fin n → ℤ) => -(L t.2.2 (y t.1)).2.1 / (t.2.1:ℚ)) ''
      (Set.univ ×ˢ (Set.Icc (-(M:ℤ)) M ×ˢ {c : Fin n → ℤ | ∀ i, |c i| ≤ M}))).Finite :=
    (Set.finite_univ.prod ((Set.finite_Icc _ _).prod (finC n M))).image _
  obtain ⟨r, hr⟩ := hf.exists_notMem
  refine ⟨(x.1, r, 0), ?_, ?_⟩
  · intro p _
    simp
  · rintro j ⟨c0, c, h0, h1, h2, h3⟩
    apply hr
    refine ⟨(j, c0, c), ⟨trivial, abs_le.mp h1, h2⟩, ?_⟩
    have h4 : c0 • r + (L c (y j)).2.1 = 0 := congrArg (fun z : G => z.2.1) h3
    have hq : (c0:ℚ) ≠ 0 := by exact_mod_cast h0
    rw [zsmul_eq_mul] at h4
    show -(L c (y j)).2.1 / (c0:ℚ) = r
    rw [div_eq_iff hq]
    linarith

def Eqv {n : ℕ} (M : ℕ) (a a' : Fin n → G) : Prop :=
  (∀ i, a i - a' i ∈ K M) ∧ ∀ c : Fin n → ℤ, (∀ i, |c i| ≤ M) → (L c a = 0 ↔ L c a' = 0)

lemma Eqv.symm {n M : ℕ} {a a' : Fin n → G} (h : Eqv M a a') : Eqv M a' a :=
  ⟨fun i => by rw [← neg_sub]; exact neg_mem (h.1 i), fun c hc => (h.2 c hc).symm⟩

lemma Eqv.rfl' {n M : ℕ} (a : Fin n → G) : Eqv M a a :=
  ⟨fun i => by rw [sub_self]; exact zero_mem _, fun c hc => Iff.rfl⟩

lemma Eqv.mono {n M M' : ℕ} (hM : M ≤ M') {a a' : Fin n → G} (h : Eqv M' a a') : Eqv M a a' :=
  ⟨fun i => K_mono hM (h.1 i), fun c hc => h.2 c (fun i => (hc i).trans (by exact_mod_cast hM))⟩

lemma L_cons {n : ℕ} (c : Fin (n+1) → ℤ) (x : G) (a : Fin n → G) :
    L c (Fin.cons x a : Fin (n+1) → G) = c 0 • x + L (fun i => c i.succ) a := by
  simp only [L, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

lemma L_sub {n M : ℕ} (c : Fin n → ℤ) {a a' : Fin n → G} (h : ∀ i, a i - a' i ∈ K M) :
    L c a - L c a' ∈ K M := by
  unfold L
  rw [← Finset.sum_sub_distrib]
  refine sum_mem fun i _ => ?_
  rw [← zsmul_sub]
  exact zsmul_mem (h i) _

lemma L_comb {n : ℕ} (u v : ℤ) (c d : Fin n → ℤ) (a : Fin n → G) :
    L (fun i => u * d i - v * c i) a = u • L d a - v • L c a := by
  unfold L
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sub_smul, mul_smul, mul_smul]

lemma gen {n M : ℕ} {a a' : Fin n → G} {x x' : G} (h : Eqv M a a') (hx : x - x' ∈ K M)
    (h1 : ¬ Alg M x a) (h2 : ¬ Alg M x' a') :
    Eqv M (Fin.cons x a : Fin (n+1) → G) (Fin.cons x' a') := by
  refine ⟨fun i => ?_, fun c hc => ?_⟩
  · refine Fin.cases ?_ (fun j => ?_) i
    · exact hx
    · exact h.1 j
  · rw [L_cons, L_cons]
    by_cases h0 : c 0 = 0
    · rw [h0, zero_smul, zero_smul, zero_add, zero_add]
      exact h.2 _ (fun i => hc _)
    · exact ⟨fun h3 => (h1 ⟨_, _, h0, hc 0, fun i => hc _, h3⟩).elim,
        fun h3 => (h2 ⟨_, _, h0, hc 0, fun i => hc _, h3⟩).elim⟩

lemma ext1 {n M : ℕ} {a a' : Fin n → G} (h : Eqv (2*M*M+M) a a') (x : G) :
    ∃ x', Eqv M (Fin.cons x a : Fin (n+1) → G) (Fin.cons x' a') := by
  have hm : Eqv M a a' := h.mono (Nat.le_add_left _ _)
  by_cases hA : Alg M x a
  · obtain ⟨c0, c, h0, hb0, hb, hr⟩ := hA
    obtain ⟨z, hz, hz2⟩ := solve h0 hb0 (L_sub c hm.1)
    have hr' : c0 • (x + z) + L c a' = 0 := by
      rw [smul_add, hz2, ← hr]; abel
    refine ⟨x + z, fun i => ?_, fun d hd => ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) i
      · show x - (x + z) ∈ K M
        have : x - (x+z) = -z := by abel
        rw [this]; exact neg_mem hz
      · exact hm.1 j
    · rw [L_cons, L_cons]
      set d' : Fin n → ℤ := fun i => d i.succ with hd'
      have key : ∀ (w : G) (e : Fin n → G), c0 • w + L c e = 0 →
          c0 • (d 0 • w + L d' e) = L (fun i => c0 * d' i - d 0 * c i) e := by
        intro w e hw
        rw [L_comb, eq_neg_of_add_eq_zero_right hw, smul_add, smul_neg, smul_comm c0 (d 0) w]
        abel
      have hdiff : (d 0 • x + L d' a) - (d 0 • (x+z) + L d' a') ∈ K M := by
        have : (d 0 • x + L d' a) - (d 0 • (x+z) + L d' a')
            = (L d' a - L d' a') - d 0 • z := by rw [smul_add]; abel
        rw [this]
        exact sub_mem (L_sub d' hm.1) (zsmul_mem hz _)
      have hco := h.2 (fun i => c0 * d' i - d 0 * c i) (by
        intro i
        have e1 : |c0 * d' i| ≤ (M:ℤ) * M := by
          rw [abs_mul]; exact mul_le_mul hb0 (hd _) (abs_nonneg _) (by positivity)
        have e2 : |d 0 * c i| ≤ (M:ℤ) * M := by
          rw [abs_mul]; exact mul_le_mul (hd _) (hb _) (abs_nonneg _) (by positivity)
        have e3 := abs_sub (c0 * d' i) (d 0 * c i)
        push_cast
        have : (0:ℤ) ≤ M := by positivity
        have e4 := abs_le.mp e1
        have e5 := abs_le.mp e2
        exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩)
      rw [← key x a hr, ← key (x+z) a' hr'] at hco
      constructor
      · intro hy
        rw [hy, zero_sub] at hdiff
        exact canc h0 hb0 (hco.mp (by rw [hy, smul_zero])) (neg_mem_iff.mp hdiff)
      · intro hy
        rw [hy, sub_zero] at hdiff
        exact canc h0 hb0 (hco.mpr (by rw [hy, smul_zero])) hdiff
  · obtain ⟨x', h1, h2⟩ := avoid M (fun _ : Unit => a') x
    refine ⟨x', gen hm ?_ hA (h2 ())⟩
    rw [← neg_sub]; exact neg_mem h1

lemma word {B : Type} {V : Set (B → G)} {t} (h : Word V t) (n : ℕ) (v : Fin n → B → G)
    (hv : V ⊆ Set.range v) : ∃ c : Fin n → ℤ, ∀ a, t a = L c (fun i => v i a) := by
  classical
  induction h with
  | var hm =>
    obtain ⟨i, rfl⟩ := hv hm
    refine ⟨Pi.single i 1, fun a => ?_⟩
    unfold L
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; rw [Pi.single_eq_of_ne hj, zero_smul]
    · simp
  | zero => exact ⟨0, fun a => by simp [L]⟩
  | add _ _ h1 h2 =>
    obtain ⟨c, hc⟩ := h1
    obtain ⟨d, hd⟩ := h2
    refine ⟨c + d, fun a => ?_⟩
    beta_reduce
    rw [hc, hd]
    simp only [L, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  | neg _ h1 =>
    obtain ⟨c, hc⟩ := h1
    refine ⟨-c, fun a => ?_⟩
    beta_reduce
    rw [hc]
    simp only [L, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]

lemma cons_ap {B : Type} {n : ℕ} (v : Fin n → B → G) (z : G × B) :
    (fun i => (Fin.cons Prod.fst (fun i (z : G × B) => v i z.2) : Fin (n+1) → G × B → G) i z)
      = Fin.cons z.1 (fun i => v i z.2) := by
  funext i
  refine Fin.cases rfl (fun _ => rfl) i

lemma bind_sub {B : Type} {n : ℕ} {V : Set (B → G)} (v : Fin n → B → G) (hv : V ⊆ Set.range v) :
    Bind V ⊆ Set.range (Fin.cons Prod.fst (fun i (z : G × B) => v i z.2) : Fin (n+1) → G × B → G) := by
  rintro f (rfl | ⟨g, hg, rfl⟩)
  · exact ⟨0, rfl⟩
  · obtain ⟨i, rfl⟩ := hv hg
    exact ⟨i.succ, rfl⟩

lemma inv {B : Type} {V : Set (B → G)} {P : B → Prop} (h : Form V P) :
    ∀ (n : ℕ) (v : Fin n → B → G), V ⊆ Set.range v →
      ∃ M, ∀ a a', Eqv M (fun i => v i a) (fun i => v i a') → P a → P a' := by
  induction h with
  | atom hw =>
    intro n v hv
    obtain ⟨c, hc⟩ := word hw n v hv
    refine ⟨∑ i, (c i).natAbs, fun a a' he hp => ?_⟩
    simp only [hc] at hp ⊢
    refine (he.2 c fun i => ?_).mp hp
    rw [Int.abs_eq_natAbs]
    exact_mod_cast Finset.single_le_sum (f := fun i => (c i).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  | neg _ ih =>
    intro n v hv
    obtain ⟨M, hM⟩ := ih n v hv
    exact ⟨M, fun a a' he hp hq => hp (hM a' a he.symm hq)⟩
  | conj _ _ ih1 ih2 =>
    intro n v hv
    obtain ⟨M, hM⟩ := ih1 n v hv
    obtain ⟨M', hM'⟩ := ih2 n v hv
    exact ⟨max M M', fun a a' he hp => ⟨hM a a' (he.mono (le_max_left _ _)) hp.1,
      hM' a a' (he.mono (le_max_right _ _)) hp.2⟩⟩
  | ex _ ih =>
    intro n v hv
    obtain ⟨M, hM⟩ := ih (n+1) _ (bind_sub v hv)
    refine ⟨2*M*M+M, fun a a' he hp => ?_⟩
    obtain ⟨x, hx⟩ := hp
    obtain ⟨x', hx'⟩ := ext1 he x
    refine ⟨x', hM (x, a) (x', a') ?_ hx⟩
    rw [cons_ap, cons_ap]
    exact hx'

lemma pig (T : Type) [Finite T] (k : ℕ) : ∃ N, ∀ f : Fin N → T,
    ∃ t, ∃ s : Finset (Fin N), k < s.card ∧ ∀ i ∈ s, f i = t := by
  classical
  haveI := Fintype.ofFinite T
  refine ⟨Fintype.card T * k + 1, fun f => ?_⟩
  obtain ⟨t, ht⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (f := f) (n := k) (by simp)
  exact ⟨t, _, ht, fun i hi => (Finset.mem_filter.mp hi).2⟩

lemma lev (M n k : ℕ) : ∃ N, ∀ (Y : Type) (R : G → Y → Prop) (w : Y → Fin n → G),
    (∀ x y x', Eqv M (Fin.cons x (w y) : Fin (n+1) → G) (Fin.cons x' (w y)) → R x y → R x' y) →
    ∀ b : Fin N → Y, (∀ i, ∃ x, R x (b i) ∧ ¬ Alg M x (w (b i))) → ¬ Sparse R k b := by
  obtain ⟨T, _, f, hf⟩ := code M
  obtain ⟨N, hN⟩ := pig T k
  refine ⟨N, fun Y R w hR b hb hs => ?_⟩
  choose x hx hx' using hb
  obtain ⟨t, s, hk, ht⟩ := hN (fun i => f (x i))
  obtain ⟨i0, hi0⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hk)
  obtain ⟨u, hu, hu'⟩ := avoid M (fun i => w (b i)) (x i0)
  refine absurd (hs u s fun i hi => ?_) (not_le.mpr hk)
  refine hR (x i) (b i) u (gen (Eqv.rfl' _) ?_ (hx' i) (hu' i)) (hx i)
  have h1 := hf _ _ ((ht i hi).trans (ht i0 hi0).symm)
  have : x i - u = (x i - x i0) - (u - x i0) := by abel
  rw [this]; exact sub_mem h1 hu

lemma simpleG : SimpleTheory G := by
  intro d R hR k
  obtain ⟨M, hM⟩ := inv hR (d+1) _ (bind_sub (fun (i : Fin d) (y : Fin d → G) => y i) le_rfl)
  have hM' : ∀ x y x', Eqv M (Fin.cons x y : Fin (d+1) → G) (Fin.cons x' y) → R x y → R x' y := by
    intro x y x' he
    exact hM (x, y) (x', y) ((congrArg₂ (Eqv M) (cons_ap (fun (i : Fin d) (y : Fin d → G) => y i) (x, y))
      (cons_ap (fun (i : Fin d) (y : Fin d → G) => y i) (x', y))).mpr he)
  obtain ⟨N1, h1⟩ := lev M d k
  obtain ⟨T, _, f, hf⟩ := code M
  haveI := (finC (d+1) M).to_subtype
  obtain ⟨N2, h2⟩ := pig (T × {c : Fin (d+1) → ℤ | ∀ i, |c i| ≤ M}) k
  refine ⟨[N1, N2], ?_⟩
  rintro ⟨b, hs, ht⟩
  refine h1 _ R (fun y => y) hM' b (fun i => ?_) hs
  by_contra hcon
  push_neg at hcon
  obtain ⟨b2, hs2, ht2⟩ := ht i
  have ht3 : ∀ j, ∃ x, R x (b i) ∧ R x (b2 j) := by
    intro j
    obtain ⟨x, hx⟩ := ht2 j
    exact ⟨x, hx.1.2, hx.2⟩
  choose x hx hx2 using ht3
  have ha := fun j => hcon (x j) (hx j)
  choose c0 c e0 e1 e2 e3 using ha
  obtain ⟨t, s, hk, hst⟩ := h2 (fun j => (f (x j), ⟨Fin.cons (c0 j) (c j), fun i => by
    refine Fin.cases ?_ (fun l => ?_) i
    · exact e1 j
    · exact e2 j l⟩))
  obtain ⟨i0, hi0⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hk)
  refine absurd (hs2 (x i0) s fun j hj => ?_) (not_le.mpr hk)
  have hh := (hst j hj).trans (hst i0 hi0).symm
  have g1 := hf _ _ (congrArg Prod.fst hh)
  have g2 : (Fin.cons (c0 j) (c j) : Fin (d+1) → ℤ) = Fin.cons (c0 i0) (c i0) :=
    congrArg (fun z => z.2.1) hh
  obtain ⟨g3, g4⟩ := Fin.cons_injective2 g2
  have g5 : x j = x i0 := by
    refine sub_eq_zero.mp (canc (e0 j) (e1 j) ?_ g1)
    have q1 := e3 j
    have q2 := e3 i0
    rw [← g3, ← g4] at q2
    rw [smul_sub, sub_eq_zero]
    exact add_right_cancel (q1.trans q2.symm)
  rw [← g5]; exact hx2 j

lemma L1 (c : Fin 1 → ℤ) (y : Fin 1 → G) : L c y = c 0 • y 0 := by simp [L]

lemma idsub : ({id} : Set (G → G)) ⊆ Set.range (fun (_ : Fin 1) (y : G) => y) := by
  rintro _ rfl
  exact ⟨0, rfl⟩

lemma genG (a : G) (ha : ∀ m : ℤ, m ≠ 0 → m • a ≠ 0) : GenericElt a := by
  intro P hP hPa k
  obtain ⟨M, hM⟩ := inv hP 1 _ idsub
  obtain ⟨N, hN⟩ := lev M 1 k
  refine ⟨∅, by simp, N, fun c _ => ?_⟩
  refine hN G (fun x y => P (-y + x)) (fun y _ => y) ?_ c ?_
  · intro x y x' he
    refine hM _ _ ⟨fun i => ?_, fun d hd => ?_⟩
    · have h1 : x - x' ∈ K M := he.1 0
      have : (-y + x) - (-y + x') = x - x' := by abel
      show (-y + x) - (-y + x') ∈ K M
      rw [this]; exact h1
    · have h1 := he.2 (Fin.cons (d 0) (fun _ => -d 0)) (by
        intro i
        refine Fin.cases ?_ (fun l => ?_) i
        · exact hd 0
        · show |-d 0| ≤ _
          rw [abs_neg]; exact hd 0)
      rw [L_cons, L_cons, L1] at h1
      simp only [Fin.cons_zero, Fin.cons_succ] at h1
      rw [L1, L1]
      have e : ∀ w : G, d 0 • (-y + w) = d 0 • w + -d 0 • y := by
        intro w; rw [smul_add, smul_neg, neg_smul, add_comm]
      rw [e, e]; exact h1
  · intro i
    obtain ⟨x, h1, h2⟩ := avoid M (fun _ : Unit => (fun _ : Fin 1 => c i)) (c i + a)
    refine ⟨x, hM a _ ⟨fun _ => ?_, fun d hd => ?_⟩ hPa, h2 ()⟩
    · show a - (-(c i) + x) ∈ K M
      have : a - (-(c i) + x) = -(x - (c i + a)) := by abel
      rw [this]; exact neg_mem h1
    · rw [L1, L1]
      by_cases h0 : d 0 = 0
      · simp [h0]
      · refine ⟨fun h => (ha _ h0 h).elim, fun h => (h2 () ⟨d 0, fun _ => -d 0, h0, hd 0,
          fun _ => by rw [abs_neg]; exact hd 0, ?_⟩).elim⟩
        rw [L1, ← h]
        show d 0 • x + -d 0 • c i = d 0 • (-(c i) + x)
        rw [smul_add, smul_neg, neg_smul, add_comm]

lemma wsm {B : Type} {V : Set (B → G)} {t} (h : Word V t) (m : ℤ) : Word V (fun a => m • t a) := by
  have hn : ∀ n : ℕ, Word V (fun a => n • t a) := by
    intro n
    induction n with
    | zero => simpa using Word.zero (V := V)
    | succ n ih => simpa only [succ_nsmul] using ih.add h
  obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
  · simpa only [natCast_zsmul] using hn n
  · simpa only [neg_smul, natCast_zsmul] using (hn n).neg

lemma fconj {B I : Type} {V : Set (B → G)} (P : B → Prop) (hP : Form V P) (Q : I → B → Prop)
    (hQ : ∀ i, Form V (Q i)) (s : Finset I) : Form V (fun a => P a ∧ ∀ i ∈ s, Q i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hP
  | insert i s _ ih =>
    have := (hQ i).conj ih
    convert this using 2 with a
    simp only [Finset.forall_mem_insert]
    tauto

lemma indG (a b : G) (hab : ∀ m l : ℤ, m ≠ 0 → m • a + l • b ≠ 0) : Independent a b := by
  classical
  intro R hR hRab k
  obtain ⟨M, hM⟩ := inv hR 2 _ (bind_sub _ idsub)
  obtain ⟨N, hN⟩ := lev M 1 k
  let S : Finset (ℤ × ℤ) := (Finset.Icc (-(M:ℤ)) M ×ˢ Finset.Icc (-(M:ℤ)) M).filter (fun t => t.1 ≠ 0)
  have w1 : Word (MO81.Bind ({id} : Set (G → G))) (fun z => z.1) := Word.var (Set.mem_insert _ _)
  have w2 : Word (MO81.Bind ({id} : Set (G → G))) (fun z => z.2) :=
    Word.var (Set.mem_insert_of_mem _ ⟨id, rfl, rfl⟩)
  have hF := fconj _ hR (fun (t : ℤ × ℤ) (z : G × G) => ¬ (t.1 • z.1 + t.2 • z.2 = 0))
    (fun t => Form.neg (Form.atom (Word.add (wsm w1 t.1) (wsm w2 t.2)))) S
  refine ⟨_, Form.ex hF, ⟨a, hRab, fun t ht => hab _ _ (Finset.mem_filter.mp ht).2⟩, N, fun c hc => ?_⟩
  refine hN G R (fun y _ => y) ?_ c ?_
  · intro x y x' he
    exact hM (x, y) (x', y) ((congrArg₂ (Eqv M) (cons_ap (fun (_ : Fin 1) (y : G) => y) (x, y))
      (cons_ap (fun (_ : Fin 1) (y : G) => y) (x', y))).mpr he)
  · intro i
    obtain ⟨x, h1, h2⟩ := hc i
    refine ⟨x, h1, ?_⟩
    rintro ⟨c0, d, h3, h4, h5, h6⟩
    rw [L1] at h6
    exact h2 (c0, d 0) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr (abs_le.mp h4), Finset.mem_Icc.mpr (abs_le.mp (h5 0))⟩, h3⟩) h6

lemma aut (f g : G →+ G) (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x)
    {B : Type} {V : Set (B → G)} {P : B → Prop} (h : Form V P) :
    ∀ a a', (∀ v ∈ V, v a' = f (v a)) → (P a ↔ P a') := by
  induction h with
  | atom hw =>
    rename_i B0 V0 t0
    intro a a' hv
    have : ∀ {t}, Word V0 t → t a' = f (t a) := by
      intro t ht
      induction ht with
      | var hm => exact hv _ hm
      | zero => simp
      | add _ _ h1 h2 => beta_reduce; rw [h1, h2, map_add]
      | neg _ h1 => beta_reduce; rw [h1, map_neg]
    beta_reduce
    rw [this hw]
    refine ⟨fun h => by rw [h, map_zero], fun h => ?_⟩
    have := congrArg g h
    rwa [hgf, map_zero] at this
  | neg _ ih => intro a a' hv; exact not_congr (ih a a' hv)
  | conj _ _ h1 h2 => intro a a' hv; exact and_congr (h1 a a' hv) (h2 a a' hv)
  | ex _ ih =>
    intro a a' hv
    have key : ∀ x, _ := fun x => ih (x, a) (f x, a') (by
      rintro v (rfl | ⟨w, hw, rfl⟩)
      · rfl
      · exact hv w hw)
    constructor
    · rintro ⟨x, hx⟩; exact ⟨f x, (key x).mp hx⟩
    · rintro ⟨x, hx⟩
      refine ⟨g x, (key (g x)).mpr ?_⟩
      rw [hfg]; exact hx

def mu (U : ∀ p : Pr, ZMod p) : G →+ G where
  toFun x := (U * x.1, x.2)
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp [mul_add]

noncomputable def cc (q : Pr) (u : ZMod q) : G := by
  classical exact (Pi.single q u, 0, 0)

lemma notacl (q : Pr) (k : ℕ) (hq : k + 1 < q) : cc q 1 ∉ aclEmpty G k := by
  classical
  rintro ⟨P, hP, hc, hfin, hcard⟩
  have h1 : ∀ u : (ZMod q)ˣ, P (cc q u) := by
    intro u
    let U : (ZMod q) → ∀ p : Pr, ZMod p := fun u => Function.update 1 q u
    have hU : ∀ u v : ZMod q, u * v = 1 → ∀ x, mu (U u) (mu (U v) x) = x := by
      intro u v huv x
      refine Prod.ext ?_ rfl
      show U u * (U v * x.1) = x.1
      rw [← mul_assoc]
      have : U u * U v = 1 := by
        funext p
        by_cases hp : p = q
        · subst hp; simp [U, huv]
        · simp [U, hp]
      rw [this, one_mul]
    refine (aut (mu (U u)) (mu (U (u⁻¹ : (ZMod q)ˣ))) (hU _ _ u.mul_inv) (hU _ _ u.inv_mul) hP
      (cc q 1) (cc q u) ?_).mp hc
    rintro _ rfl
    refine Prod.ext ?_ rfl
    show (Pi.single q (u : ZMod q) : ∀ p : Pr, ZMod p) = U u * Pi.single q 1
    funext p
    by_cases hp : p = q
    · subst hp; simp [U]
    · simp [hp]
  have hinj : Function.Injective (fun u : (ZMod q)ˣ => cc q u) := by
    intro u v h
    have := congrFun (congrArg Prod.fst h) q
    simp only [cc, Pi.single_eq_same] at this
    exact Units.ext this
  have h2 : (Set.range (fun u : (ZMod q)ˣ => cc q u)).ncard ≤ k :=
    (Set.ncard_le_ncard (by rintro _ ⟨u, rfl⟩; exact h1 u) hfin).trans hcard
  rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ,
    Nat.card_eq_fintype_card, ZMod.card_units] at h2
  omega

lemma inacl (q : Pr) (a : G) (ha : a.1 = 1) : cc q 1 ∈ aclOne 1 a := by
  classical
  have hne : ∀ p : Pr, p ≠ q → ((q:ℕ) : ZMod p) ≠ 0 := by
    intro p hp h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact hp (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.2 q.2).mp h))
  have hq0 : ((q:ℕ):ℚ) ≠ 0 := by exact_mod_cast q.2.ne_zero
  let R : G → G → Prop := fun z y => ((q:ℕ):ℤ) • z = 0 ∧
    ∃ w : G, (((q:ℕ):ℤ) • w + z) + -y = 0
  have hu : ∀ z, R z a → z = cc q 1 := by
    rintro z ⟨h1, w, h2⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext p
      have h3 : ((q:ℕ):ℤ) • z.1 p = 0 := congrFun (congrArg Prod.fst h1) p
      have h4 : (((q:ℕ):ℤ) • w.1 p + z.1 p) + -(a.1 p) = 0 := congrFun (congrArg Prod.fst h2) p
      rw [zsmul_eq_mul, Int.cast_natCast] at h3 h4
      by_cases hp : p = q
      · subst hp
        rw [ha, ZMod.natCast_self, zero_mul, zero_add, Pi.one_apply] at h4
        simp only [cc, Pi.single_eq_same]
        exact add_neg_eq_zero.mp h4
      · simp only [cc, Pi.single_eq_of_ne hp]
        exact (mul_eq_zero.mp h3).resolve_left (hne p hp)
    · have h3 : ((q:ℕ):ℤ) • z.2.1 = 0 := congrArg (fun z : G => z.2.1) h1
      rw [zsmul_eq_mul, Int.cast_natCast] at h3
      exact (mul_eq_zero.mp h3).resolve_left hq0
    · have h3 : ((q:ℕ):ℤ) • z.2.2 = 0 := congrArg (fun z : G => z.2.2) h1
      rw [zsmul_eq_mul, Int.cast_natCast] at h3
      exact (mul_eq_zero.mp h3).resolve_left hq0
  have hs : {z | R z a} ⊆ {cc q 1} := fun z hz => hu z hz
  refine ⟨R, ?_, ⟨?_, ?_⟩, (Set.finite_singleton _).subset hs, ?_⟩
  · have w0 : Word (MO81.Bind ({id} : Set (G → G))) (fun z => z.1) := Word.var (Set.mem_insert _ _)
    have w1 : Word (MO81.Bind (MO81.Bind ({id} : Set (G → G)))) (fun z => z.1) :=
      Word.var (Set.mem_insert _ _)
    have w2 : Word (MO81.Bind (MO81.Bind ({id} : Set (G → G)))) (fun z => z.2.1) :=
      Word.var (Set.mem_insert_of_mem _ ⟨Prod.fst, Set.mem_insert _ _, rfl⟩)
    have w3 : Word (MO81.Bind (MO81.Bind ({id} : Set (G → G)))) (fun z => z.2.2) :=
      Word.var (Set.mem_insert_of_mem _ ⟨_, Set.mem_insert_of_mem _ ⟨id, rfl, rfl⟩, rfl⟩)
    exact Form.conj (Form.atom (wsm w0 ((q:ℕ):ℤ)))
      (Form.ex (P := fun t : G × (G × G) => (((q:ℕ):ℤ) • t.1 + t.2.1) + -t.2.2 = 0)
        (Form.atom (Word.add (Word.add (wsm w1 ((q:ℕ):ℤ)) w2) (Word.neg w3))))
  · refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext p
      show ((q:ℕ):ℤ) • (Pi.single q 1 : ∀ p : Pr, ZMod p) p = 0
      by_cases hp : p = q
      · subst hp; simp
      · simp [hp]
    · show ((q:ℕ):ℤ) • (0:ℚ) = 0
      simp
    · show ((q:ℕ):ℤ) • (0:ℚ) = 0
      simp
  · refine ⟨(fun p => ((q:ℕ) : ZMod p)⁻¹, ((q:ℕ):ℚ)⁻¹ * a.2.1, ((q:ℕ):ℚ)⁻¹ * a.2.2), ?_⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext p
      show ((q:ℕ):ℤ) • ((q:ℕ) : ZMod p)⁻¹ + (Pi.single q 1 : ∀ p : Pr, ZMod p) p
        + -(a.1 p) = 0
      rw [ha, zsmul_eq_mul, Int.cast_natCast, Pi.one_apply]
      by_cases hp : p = q
      · subst hp; simp
      · rw [mul_inv_cancel₀ (hne p hp), Pi.single_eq_of_ne hp]; simp
    · show ((q:ℕ):ℤ) • (((q:ℕ):ℚ)⁻¹ * a.2.1) + 0 + -a.2.1 = 0
      rw [zsmul_eq_mul, Int.cast_natCast, mul_inv_cancel_left₀ hq0]; simp
    · show ((q:ℕ):ℤ) • (((q:ℕ):ℚ)⁻¹ * a.2.2) + 0 + -a.2.2 = 0
      rw [zsmul_eq_mul, Int.cast_natCast, mul_inv_cancel_left₀ hq0]; simp
  · exact (Set.ncard_le_ncard hs (Set.finite_singleton _)).trans (by simp)

def ga : G := (1, 1, 0)
def gb : G := (1, 0, 1)

lemma pg : PairGen ga gb := by
  refine ⟨genG _ ?_, genG _ ?_, indG _ _ ?_⟩
  · intro m hm h
    have h1 : m • (1:ℚ) = 0 := congrArg (fun z : G => z.2.1) h
    simp at h1; exact hm h1
  · intro m hm h
    have h1 : m • (1:ℚ) = 0 := congrArg (fun z : G => z.2.2) h
    simp at h1; exact hm h1
  · intro m l hm h
    have h1 : m • (1:ℚ) + l • (0:ℚ) = 0 := congrArg (fun z : G => z.2.1) h
    simp at h1; exact hm h1

lemma ex (k : ℕ) : ∃ x : G, x ∈ aclOne 1 ga ∩ aclOne 1 gb ∧ x ∉ aclEmpty G k := by
  obtain ⟨q, h1, h2⟩ := Nat.exists_infinite_primes (k+2)
  exact ⟨cc ⟨q, h2⟩ 1, ⟨inacl _ _ rfl, inacl _ _ rfl⟩, notacl _ _ h1⟩

end OMA_H_O

theorem OMA.solution : type_of% @OMA.S_mo_81327.main := by
  constructor
  · intro h
    obtain ⟨x, h1, h2⟩ := OMA_H_O.ex 1
    rw [h OMA_H_O.G OMA_H_O.simpleG 1 _ _ OMA_H_O.pg] at h1
    exact h2 h1
  · intro h
    obtain ⟨k, hk⟩ := h (OMA.S_mo_81327.MO81.theoryOf OMA_H_O.G) 1
    obtain ⟨x, h1, h2⟩ := OMA_H_O.ex (k*1)
    exact h2 (hk OMA_H_O.G rfl OMA_H_O.simpleG _ _ OMA_H_O.pg h1)
