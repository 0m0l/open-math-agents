import OMAStatements.S_mo_466121
import Mathlib

open OMA.S_mo_466121 Filter Set
open scoped Topology

private lemma minrep {k : ℕ} {G : Type} [Group G] (s : Fin k → G)
    (hs : Function.Surjective (FreeGroup.lift s)) (g : G) :
    ∃ w, FreeGroup.lift s w = g ∧ w.norm = wordNorm s g := by
  obtain ⟨w, hw⟩ := hs g
  exact Nat.sInf_mem (s := {n | ∃ v : FreeGroup (Fin k), FreeGroup.lift s v = g ∧ v.norm = n}) ⟨_, w, hw, rfl⟩

private lemma normle {k : ℕ} {G : Type} [Group G] (s : Fin k → G) (w : FreeGroup (Fin k)) :
    wordNorm s (FreeGroup.lift s w) ≤ w.norm := Nat.sInf_le ⟨w,rfl,rfl⟩

private lemma onto {k : ℕ} {G : Type} [Group G] (s : Fin k → G)
    (hs : Subgroup.closure (range s) = ⊤) : Function.Surjective (FreeGroup.lift s) := by
  apply MonoidHom.range_eq_top.mp
  apply top_unique
  rw [← hs, Subgroup.closure_le]
  rintro _ ⟨a,rfl⟩
  exact ⟨FreeGroup.of a, by simp⟩

private lemma localmap {k : ℕ} {D G : Type} [Group D] [Group G] (t : Fin k → D) (s : Fin k → G)
    (ht : Function.Surjective (FreeGroup.lift t)) (hs : Function.Surjective (FreeGroup.lift s))
    (r : ℕ) (p : D → FreeGroup (Fin k)) (hp : ∀ x, FreeGroup.lift t (p x) = x ∧ (p x).norm = wordNorm t x)
    (H : ∀ w : FreeGroup (Fin k), w.norm ≤ r → FreeGroup.lift s (p (FreeGroup.lift t w)) = FreeGroup.lift s w)
    (I : ∀ u v : FreeGroup (Fin k), u.norm ≤ r → v.norm ≤ r → FreeGroup.lift s u = FreeGroup.lift s v → FreeGroup.lift t u = FreeGroup.lift t v)
    (M : ∀ u v : FreeGroup (Fin k), u.norm ≤ r → v.norm ≤ r → FreeGroup.lift s (p (FreeGroup.lift t (u*v⁻¹))) = FreeGroup.lift s (u*v⁻¹)) :
    ∃ f : D → G, BijOn f (ball t r) (ball s r) ∧ ∀ x y, wordNorm t x + wordNorm t y ≤ r → f (x*y⁻¹) = f x * (f y)⁻¹ := by
  refine ⟨fun x => FreeGroup.lift s (p x), ⟨?_,?_,?_⟩,?_⟩
  · intro x hx
    exact (normle s _).trans ((hp x).2 ▸ hx)
  · intro x hx y hy h
    simpa only [(hp x).1,(hp y).1] using I (p x) (p y) ((hp x).2 ▸ hx) ((hp y).2 ▸ hy) h
  · intro y hy
    obtain ⟨w,hw,hl⟩ := minrep s hs y

    have h' : w.norm ≤ r := hl ▸ hy
    exact ⟨_, (normle t w).trans h', (H w h').trans hw⟩
  · intro x y h
    have a := M (p x) (p y) (by rw [(hp x).2]; omega) (by rw [(hp y).2]; omega)
    simpa only [map_mul,map_inv,(hp x).1,(hp y).1] using a

private lemma shortFinite (k r : ℕ) : {w : FreeGroup (Fin k) | w.norm ≤ r}.Finite := by
  classical
  let W := Σ n : Fin (r+1), Fin n.val → Fin k × Bool
  let f (x : W) := FreeGroup.mk (List.ofFn x.2)
  apply (finite_range f).subset
  intro w hw
  have hl : w.toWord.length ≤ r := hw
  refine ⟨⟨⟨_,Nat.lt_succ_of_le hl⟩,w.toWord.get⟩,?_⟩
  simp [f]
  exact FreeGroup.mk_toWord

theorem OMA.solution : type_of% @OMA.S_mo_466121.main := by
  classical
  intro k G _ s hs
  let F := FreeGroup (Fin k)
  let b (i : ℕ) (w : F) : Bool := decide (FreeGroup.lift (s i) w = 1)
  obtain ⟨c, φ, hφ, hc⟩ := CompactSpace.tendsto_subseq b
  have ev (w : F) : ∀ᶠ i in atTop, b (φ i) w = c w := ((tendsto_pi_nhds.mp hc) w).eventually (show ∀ᶠ x in 𝓝 (c w), x = c w by simp [nhds_discrete])
  let N : Subgroup F := { carrier := {w | ∀ᶠ i in atTop, FreeGroup.lift (s (φ i)) w = 1}, one_mem' := by simp, mul_mem' := by intro a d ha hd; filter_upwards [ha,hd] with i hi hj; simp [hi,hj], inv_mem' := by intro a ha; filter_upwards [ha] with i hi; simp [hi] }
  haveI : N.Normal := ⟨by intro n hn g; filter_upwards [hn] with i hi; simp [hi]⟩
  let q := QuotientGroup.mk' N
  let t (a : Fin k) := q (FreeGroup.of a)
  have hq : FreeGroup.lift t = q := by ext; simp [t]
  have ht : Subgroup.closure (range t) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨w,rfl⟩ := QuotientGroup.mk'_surjective N x
    change q w ∈ Subgroup.closure (range t)
    induction w using FreeGroup.induction_on with
    | C1 => simp
    | of a => exact Subgroup.subset_closure ⟨a,rfl⟩
    | inv_of a ha => simpa using (Subgroup.closure (range t)).inv_mem (ha trivial)
    | mul a d ha hd => simpa using (Subgroup.closure (range t)).mul_mem (ha trivial) (hd trivial)
  have agree (w : F) : ∀ᶠ i in atTop, (q w = 1 ↔ FreeGroup.lift (s (φ i)) w = 1) := by
    change ∀ᶠ i in atTop, ((QuotientGroup.mk w : F ⧸ N) = 1 ↔ _)
    simp only [QuotientGroup.eq_one_iff]
    cases h : c w
    · filter_upwards [ev w] with i hi
      simp [b,h] at hi
      have e : ∀ᶠ j in atTop, FreeGroup.lift (s (φ j)) w ≠ 1 := (ev w).mono fun j hj => by simpa [b,h] using hj
      exact iff_of_false (fun hn => (e.and hn).exists.elim fun j hj => hj.1 hj.2) hi
    · filter_upwards [ev w] with i hi
      simp [b,h] at hi
      exact iff_of_true ((ev w).mono fun j hj => by simpa [b,h] using hj) hi
  have eqs (u v : F) : ∀ᶠ i in atTop, (FreeGroup.lift t u = FreeGroup.lift t v ↔ FreeGroup.lift (s (φ i)) u = FreeGroup.lift (s (φ i)) v) := by
    have a := agree (u*v⁻¹)
    rw [← hq] at a
    have hh : FreeGroup.lift t (u*v⁻¹) = FreeGroup.lift t u * (FreeGroup.lift t v)⁻¹ := (map_mul _ _ _).trans (congrArg (fun z => FreeGroup.lift t u * z) (map_inv (FreeGroup.lift t) v))
    simpa only [hh, map_mul, map_inv, mul_inv_eq_one] using a
  choose p hp using minrep t (onto t ht)
  have bound (r : ℕ) : ∀ᶠ i in atTop, ∃ f : (F ⧸ N) → G (φ i), BijOn f (ball t r) (ball (s (φ i)) r) ∧ ∀ x y, wordNorm t x + wordNorm t y ≤ r → f (x*y⁻¹) = f x * (f y)⁻¹ := by
    let S := {w : F | w.norm ≤ r}
    have hf : S.Finite := shortFinite k r
    have E (w : F) : ∀ᶠ i in atTop, FreeGroup.lift (s (φ i)) (p (FreeGroup.lift t w)) = FreeGroup.lift (s (φ i)) w := (eqs _ _).mono fun i hi => hi.mp (hp _).1
    have A := (Filter.eventually_all_finite hf).2 (fun w _ => E w)
    have B := (Filter.eventually_all_finite hf).2 (fun u _ => (Filter.eventually_all_finite hf).2 (fun v _ => eqs u v))
    have C := (Filter.eventually_all_finite hf).2 (fun u _ => (Filter.eventually_all_finite hf).2 (fun v _ => E (u*v⁻¹)))
    filter_upwards [A,B,C] with i a b' c'
    exact localmap t _ (onto t ht) (onto _ (hs _)) r p hp a (fun u v hu hv => (b' u hu v hv).mpr) (fun u v hu hv => c' u hu v hv)
  choose m hm using fun r => eventually_atTop.1 (bound r)
  let j : ℕ → ℕ := Nat.rec (m 0) (fun n z => max (z+1) (m (n+1)))
  have hj : StrictMono j := strictMono_nat_of_lt_succ fun n => lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hj' (n) : m n ≤ j n := by cases n with | zero => exact le_rfl | succ n => exact le_max_right _ _
  refine ⟨φ ∘ j, hφ.comp hj, F ⧸ N, inferInstance, t, ht, ?_⟩
  refine ⟨fun n => n, tendsto_id, ?_⟩
  intro n
  obtain ⟨f,hf⟩ := hm n (j n) (hj' n)
  exact ⟨f,hf⟩
