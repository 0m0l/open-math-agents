import OMAStatements.S_mo_206584
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Finsupp.Basic
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.Order.Zorn

namespace MO206584

open OMA.S_mo_206584

/-! ### Section 1: Basic CSA, Malnormality, Torsion-Free, and Free Abelian Groups -/

def Malnormal {G : Type} [Group G] (H : Subgroup G) : Prop :=
  ∀ g : G, g ∉ H → ∀ h ∈ H, g * h * g⁻¹ ∈ H → h = 1

def TorsionFree (G : Type) [Group G] : Prop :=
  ∀ g : G, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1

lemma malnormal_conj {G : Type} [Group G] {H : Subgroup G} (hM : Malnormal H) (k : G) :
    Malnormal (H.map (MulAut.conj k).toMonoidHom) := by
  intro g hg h hh hgh
  rcases hh with ⟨a, ha, rfl⟩
  rcases hgh with ⟨b, hb, hbeq⟩
  have hmem : (k⁻¹ * g * k) * a * (k⁻¹ * g * k)⁻¹ ∈ H := by
    have : (k⁻¹ * g * k) * a * (k⁻¹ * g * k)⁻¹ = b := by
      have h1 : g * (k * a * k⁻¹) * g⁻¹ = k * b * k⁻¹ := hbeq.symm
      calc
        (k⁻¹ * g * k) * a * (k⁻¹ * g * k)⁻¹ = k⁻¹ * (g * (k * a * k⁻¹) * g⁻¹) * k := by group
        _ = k⁻¹ * (k * b * k⁻¹) * k := by rw [h1]
        _ = b := by group
    rw [this]
    exact hb
  have hnot : k⁻¹ * g * k ∉ H := by
    intro hkgk
    apply hg
    refine ⟨k⁻¹ * g * k, hkgk, ?_⟩
    simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply]
    group
  have ha1 : a = 1 := hM (k⁻¹ * g * k) hnot a ha hmem
  simp [ha1]

lemma csa_of_family {G : Type} [Group G]
    (hfam : ∀ a : G, a ≠ 1 → ∃ M : Subgroup G, a ∈ M ∧ abelian M ∧ Malnormal M) :
    csa G := by
  intro A hA hmax g hg a ha hga
  by_contra ha1
  rcases hfam a ha1 with ⟨M, haM, hMab, hMmal⟩
  have hAM : A ≤ M := by
    intro b hb
    by_contra hbM
    have hcomm : b * a * b⁻¹ ∈ M := by
      have : b * a * b⁻¹ = a := by
        rw [hA b hb a ha]
        group
      rw [this]
      exact haM
    exact ha1 (hMmal b hbM a haM hcomm)
  have hMA : M ≤ A := hmax M hMab hAM
  have hEq : A = M := le_antisymm hAM hMA
  rw [hEq] at hg ha hga
  exact ha1 (hMmal g hg a ha hga)

lemma exists_malnormal_abelian_of_csa {G : Type} [Group G] (hG : csa G) {a : G} (ha : a ≠ 1) :
    ∃ M : Subgroup G, a ∈ M ∧ abelian M ∧ Malnormal M ∧
      (∀ x : G, x * a = a * x → x ∈ M) := by
  let S : Set (Subgroup G) := {B | abelian B ∧ a ∈ B}
  have hbase : Subgroup.zpowers a ∈ S := by
    refine ⟨?_, Subgroup.mem_zpowers a⟩
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    rw [← zpow_add, ← zpow_add, add_comm]
  have hchain : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ S, ∀ z ∈ c, z ≤ ub := by
    intro c hcS hch y hy
    refine ⟨sSup c, ?_, fun z hz => le_sSup hz⟩
    have hdir : DirectedOn (· ≤ ·) c := hch.directedOn
    have hne : c.Nonempty := ⟨y, hy⟩
    refine ⟨?_, ?_⟩
    · intro u hu v hv
      rw [Subgroup.mem_sSup_of_directedOn hne hdir] at hu hv
      rcases hu with ⟨B₁, hB₁c, huB₁⟩
      rcases hv with ⟨B₂, hB₂c, hvB₂⟩
      rcases hdir B₁ hB₁c B₂ hB₂c with ⟨B₃, hB₃c, h₁₃, h₂₃⟩
      exact (hcS hB₃c).1 u (h₁₃ huB₁) v (h₂₃ hvB₂)
    · rw [Subgroup.mem_sSup_of_directedOn hne hdir]
      exact ⟨y, hy, (hcS hy).2⟩
  rcases zorn_le_nonempty₀ S hchain (Subgroup.zpowers a) hbase with ⟨M, _, hMmax⟩
  have hMS : M ∈ S := hMmax.prop
  have hMaxAb : ∀ B : Subgroup G, abelian B → M ≤ B → B ≤ M := by
    intro B hBab hMB
    have hBS : B ∈ S := ⟨hBab, hMB hMS.2⟩
    exact hMmax.le_of_ge hBS hMB
  have hMmal : Malnormal M := hG M hMS.1 hMaxAb
  refine ⟨M, hMS.2, hMS.1, hMmal, ?_⟩
  intro x hx
  by_contra hxM
  have hconj : x * a * x⁻¹ ∈ M := by
    rw [hx, mul_inv_cancel_right]
    exact hMS.2
  exact ha (hMmal x hxM a hMS.2 hconj)

lemma csa_of_abelian {G : Type} [Group G] (hG : ∀ x y : G, x * y = y * x) : csa G := by
  intro A _ hmax g hg
  have htop : (⊤ : Subgroup G) ≤ A := hmax ⊤ (fun x _ y _ => hG x y) le_top
  exact absurd (htop trivial) hg

lemma torsionFree_zmul : TorsionFree (Multiplicative ℤ) := by
  intro g n hn hgn
  have h1 : (n : ℤ) * Multiplicative.toAdd g = 0 := by
    have := congrArg Multiplicative.toAdd hgn
    simpa [toAdd_pow, zsmul_eq_mul] using this
  have hn0 : (n : ℤ) ≠ 0 := by omega
  have hg0 : Multiplicative.toAdd g = 0 := (mul_eq_zero.mp h1).resolve_left hn0
  exact Multiplicative.toAdd.injective hg0

lemma csa_zmul : csa (Multiplicative ℤ) :=
  csa_of_abelian (fun x y => mul_comm x y)

abbrev FreeAb : Type := Multiplicative (ℕ →₀ ℤ)

lemma torsionFree_freeAb : TorsionFree FreeAb := by
  intro g n hn hgn
  apply Multiplicative.toAdd.injective
  ext k
  have h1 : (n : ℤ) * (Multiplicative.toAdd g) k = 0 := by
    have := congrArg (fun x => (Multiplicative.toAdd x) k) hgn
    simpa [toAdd_pow, nsmul_eq_mul] using this
  have hn0 : (n : ℤ) ≠ 0 := by omega
  exact (mul_eq_zero.mp h1).resolve_left hn0

lemma csa_freeAb : csa FreeAb :=
  csa_of_abelian (fun x y => mul_comm x y)

lemma not_fg_freeAb : ¬ fg (⊤ : Subgroup FreeAb) := by
  rintro ⟨S, hS⟩
  let supp : Finset ℕ := S.biUnion (fun s => (Multiplicative.toAdd s).support)
  let N : ℕ := supp.sup id + 1
  have hmem : ∀ x ∈ Subgroup.closure (S : Set FreeAb), (Multiplicative.toAdd x) N = 0 := by
    intro x hx
    refine Subgroup.closure_induction (p := fun y _ => (Multiplicative.toAdd y) N = 0)
      ?_ ?_ ?_ ?_ hx
    · intro s hs
      by_contra hne
      have hNsupp : N ∈ supp := by
        rw [Finset.mem_biUnion]
        exact ⟨s, hs, Finsupp.mem_support_iff.mpr hne⟩
      have hle : N ≤ supp.sup id := Finset.le_sup (f := id) hNsupp
      omega
    · simp
    · intro x y _ _ hx hy
      simp [hx, hy]
    · intro x _ hx
      simp [hx]
  let eN : FreeAb := Multiplicative.ofAdd (Finsupp.single N (1 : ℤ))
  have heN : eN ∈ Subgroup.closure (S : Set FreeAb) := by
    rw [hS]
    trivial
  have hzero := hmem eN heN
  simp [eN] at hzero

/-! ### Section 2: General Tree Geometry and 1-Acylindrical Tree Actions -/

section TreeGeometry

variable {V : Type} {T : SimpleGraph V}

def walkOfFn (T : SimpleGraph V) :
    ∀ (n : ℕ) (f : ℕ → V), (∀ i < n, T.Adj (f i) (f (i + 1))) → T.Walk (f 0) (f n)
  | 0, _, _ => SimpleGraph.Walk.nil
  | n + 1, f, h =>
      SimpleGraph.Walk.cons (h 0 (Nat.zero_lt_succ n))
        (walkOfFn T n (fun i => f (i + 1)) (fun i hi => h (i + 1) (Nat.succ_lt_succ hi)))

lemma walkOfFn_length (n : ℕ) (f : ℕ → V) (h : ∀ i < n, T.Adj (f i) (f (i + 1))) :
    (walkOfFn T n f h).length = n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
      simp [walkOfFn, ih]

lemma walkOfFn_getVert (n : ℕ) (f : ℕ → V) (h : ∀ i < n, T.Adj (f i) (f (i + 1)))
    {i : ℕ} (hi : i ≤ n) :
    (walkOfFn T n f h).getVert i = f i := by
  induction n generalizing f i with
  | zero =>
      have : i = 0 := Nat.eq_zero_of_le_zero hi
      subst this
      rfl
  | succ n ih =>
      cases i with
      | zero => rfl
      | succ i =>
          simp [walkOfFn, ih _ _ (Nat.le_of_succ_le_succ hi)]

lemma walk_getVert_takeUntil [DecidableEq V] {a b c : V} (w : T.Walk a b) (hc : c ∈ w.support)
    {i : ℕ} (hi : i ≤ (w.takeUntil c hc).length) :
    (w.takeUntil c hc).getVert i = w.getVert i := by
  induction w generalizing i with
  | nil =>
      rename_i u
      have hcu : c = u := by simpa using hc
      subst hcu
      have hi0 : i = 0 := by simpa using hi
      subst hi0
      simp
  | cons hadj w' ih =>
      rename_i u v w0
      by_cases huc : u = c
      · subst huc
        have hlen : (SimpleGraph.Walk.takeUntil (SimpleGraph.Walk.cons hadj w') u hc).length = 0 := by
          simp
        have hi0 : i = 0 := by omega
        subst hi0
        simp
      · have hc' : c ∈ w'.support := by
          rcases List.mem_cons.mp hc with rfl | hmem
          · exact absurd rfl huc
          · exact hmem
        have htake : (SimpleGraph.Walk.cons hadj w').takeUntil c hc =
            SimpleGraph.Walk.cons hadj (w'.takeUntil c hc') := by
          simp [SimpleGraph.Walk.takeUntil, huc]
        rw [htake] at hi ⊢
        cases i with
        | zero => rfl
        | succ i =>
            exact ih hc' (Nat.le_of_succ_le_succ hi)

lemma isPath_of_no_backtrack (hT : T.IsTree) {a b : V} (w : T.Walk a b)
    (hnb : ∀ i, i + 2 ≤ w.length → w.getVert i ≠ w.getVert (i + 2)) :
    w.IsPath := by
  classical
  induction w with
  | nil => exact SimpleGraph.Walk.IsPath.nil
  | cons hadj w' ih =>
      rename_i u v w0
      have hnb' : ∀ i, i + 2 ≤ w'.length → w'.getVert i ≠ w'.getVert (i + 2) := by
        intro i hi
        exact hnb (i + 1) (by simpa using Nat.succ_le_succ hi)
      have hw' : w'.IsPath := ih hnb'
      rw [SimpleGraph.Walk.cons_isPath_iff]
      refine ⟨hw', ?_⟩
      intro hu
      let p : T.Walk v u := w'.takeUntil u hu
      have hp : p.IsPath := hw'.takeUntil hu
      let q : T.Walk v u := SimpleGraph.Walk.cons hadj.symm SimpleGraph.Walk.nil
      have hq : q.IsPath := by
        rw [SimpleGraph.Walk.cons_isPath_iff]
        exact ⟨SimpleGraph.Walk.IsPath.nil, by simpa using hadj.ne.symm⟩
      have hpq : p = q := by
        have hsub := hT.isAcyclic.subsingleton_path v u
        exact congrArg Subtype.val (@Subsingleton.elim _ hsub ⟨p, hp⟩ ⟨q, hq⟩)
      have hlen1 : (w'.takeUntil u hu).length = 1 := by
        change p.length = 1
        rw [hpq]
        rfl
      have hlenw' : 1 ≤ w'.length := by
        have hle := SimpleGraph.Walk.length_takeUntil_le_length w' hu
        omega
      have hget1 : w'.getVert 1 = u := by
        have h1 : (w'.takeUntil u hu).getVert 1 = w'.getVert 1 :=
          walk_getVert_takeUntil w' hu (by omega)
        rw [← h1]
        change p.getVert 1 = u
        rw [hpq]
        rfl
      have h02 : (SimpleGraph.Walk.cons hadj w').getVert 0 =
          (SimpleGraph.Walk.cons hadj w').getVert 2 := by
        simpa using hget1.symm
      exact hnb 0 (by simpa using Nat.succ_le_succ hlenw') h02

lemma walkOfFn_dist (hT : T.IsTree) (n : ℕ) (f : ℕ → V)
    (hadj : ∀ i < n, T.Adj (f i) (f (i + 1)))
    (hnb : ∀ i, i + 2 ≤ n → f i ≠ f (i + 2)) :
    T.dist (f 0) (f n) = n := by
  let w := walkOfFn T n f hadj
  have hlen : w.length = n := walkOfFn_length n f hadj
  have hwpath : w.IsPath := by
    apply isPath_of_no_backtrack hT w
    intro i hi
    rw [hlen] at hi
    rw [walkOfFn_getVert n f hadj (by omega), walkOfFn_getVert n f hadj (by omega)]
    exact hnb i hi
  rcases hT.connected.exists_path_of_dist (f 0) (f n) with ⟨p, hppath, hplen⟩
  have hsub := hT.isAcyclic.subsingleton_path (f 0) (f n)
  have hpeq : w = p :=
    congrArg Subtype.val (@Subsingleton.elim _ hsub ⟨w, hwpath⟩ ⟨p, hppath⟩)
  have : w.length = p.length := congrArg SimpleGraph.Walk.length hpeq
  omega

lemma walk_getVert_mem_support {u v : V} (p : T.Walk u v) (i : ℕ) :
    p.getVert i ∈ p.support := by
  induction p generalizing i with
  | nil => simp
  | cons hadj p' ih =>
      cases i with
      | zero => simp
      | succ i =>
          exact List.mem_cons_of_mem _ (ih i)

lemma walk_getVert_inj_of_isPath {u v : V} {p : T.Walk u v} (hp : p.IsPath)
    {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length) (h : p.getVert i = p.getVert j) :
    i = j := by
  induction p generalizing i j with
  | nil =>
      have : i = 0 := Nat.eq_zero_of_le_zero hi
      have : j = 0 := Nat.eq_zero_of_le_zero hj
      omega
  | cons hadj p' ih =>
      rename_i u0 v0 w0
      rw [SimpleGraph.Walk.cons_isPath_iff] at hp
      cases i with
      | zero =>
          cases j with
          | zero => rfl
          | succ j =>
              exfalso
              apply hp.2
              have hj' : p'.getVert j = u0 := h.symm
              rw [← hj']
              exact walk_getVert_mem_support p' j
      | succ i =>
          cases j with
          | zero =>
              exfalso
              apply hp.2
              have hi' : p'.getVert i = u0 := h
              rw [← hi']
              exact walk_getVert_mem_support p' i
          | succ j =>
              congr 1
              exact ih hp.1 (Nat.le_of_succ_le_succ hi) (Nat.le_of_succ_le_succ hj) h

lemma even_dist_of_bipartite {col : V → Bool} (hcol : ∀ x y, T.Adj x y → col x ≠ col y)
    {x y : V} (hxy : col x = col y) (hconn : T.Connected) :
    Even (T.dist x y) := by
  rcases hconn.exists_path_of_dist x y with ⟨p, _, hplen⟩
  rw [← hplen]
  suffices ∀ {a b : V} (w : T.Walk a b), (col a = col b ↔ Even w.length) by
    exact (this p).mp hxy
  intro a b w
  induction w with
  | nil => simp
  | cons hadj w' ih =>
      rename_i u v w0
      have hne : col u ≠ col v := hcol u v hadj
      have hflip : col u = col w0 ↔ col v ≠ col w0 := by
        cases hu : col u <;> cases hv : col v <;> cases hw : col w0 <;> simp_all
      rw [hflip, SimpleGraph.Walk.length_cons, Nat.even_add_one]
      exact not_congr ih

structure GoodTreeAction {G : Type} [Group G] (V : Type) (T : SimpleGraph V)
    (ρ : G →* Equiv.Perm V) : Prop where
  isTree : T.IsTree
  adj_iff : ∀ g x y, T.Adj x y ↔ T.Adj (ρ g x) (ρ g y)
  bipartite : ∃ col : V → Bool, (∀ x y, T.Adj x y → col x ≠ col y) ∧ (∀ g x, col (ρ g x) = col x)
  acyl : ∀ g : G, ∀ x y₁ y₂ : V, T.Adj x y₁ → T.Adj x y₂ → y₁ ≠ y₂ →
    ρ g x = x → ρ g y₁ = y₁ → ρ g y₂ = y₂ → g = 1

namespace GoodTreeAction

variable {G : Type} [Group G] {V : Type} {T : SimpleGraph V} {ρ : G →* Equiv.Perm V}

def hom (hA : GoodTreeAction V T ρ) (g : G) : T →g T where
  toFun := ρ g
  map_rel' := fun h => (hA.adj_iff g _ _).mp h

lemma dist_map (hA : GoodTreeAction V T ρ) (g : G) (x y : V) :
    T.dist (ρ g x) (ρ g y) = T.dist x y := by
  apply le_antisymm
  · rcases hA.isTree.connected.exists_path_of_dist x y with ⟨p, _, hplen⟩
    have hle := T.dist_le (p.map (hA.hom g))
    simpa [hom, SimpleGraph.Walk.length_map, hplen] using hle
  · rcases hA.isTree.connected.exists_path_of_dist (ρ g x) (ρ g y) with ⟨p, _, hplen⟩
    have hle := T.dist_le (p.map (hA.hom g⁻¹))
    have hgx : ρ g⁻¹ (ρ g x) = x := by simp
    have hgy : ρ g⁻¹ (ρ g y) = y := by simp
    have hle' : T.dist x y ≤ (p.map (hA.hom g⁻¹)).length := by
      simpa [hom, hgx, hgy] using hle
    simpa [SimpleGraph.Walk.length_map, hplen] using hle'

lemma even_disp (hA : GoodTreeAction V T ρ) (g : G) (x : V) :
    Even (T.dist x (ρ g x)) := by
  rcases hA.bipartite with ⟨col, hcol, hpres⟩
  exact even_dist_of_bipartite hcol (hpres g x).symm hA.isTree.connected

lemma two_le_disp_of_ne (hA : GoodTreeAction V T ρ) {g : G} {x : V} (hne : ρ g x ≠ x) :
    2 ≤ T.dist x (ρ g x) := by
  have hpos : T.dist x (ρ g x) ≠ 0 := by
    rw [SimpleGraph.dist_ne_zero_iff_ne_and_reachable]
    exact ⟨hne.symm, hA.isTree.connected x (ρ g x)⟩
  rcases hA.even_disp g x with ⟨k, hk⟩
  omega

lemma fix_path_of_fix_endpoints (hA : GoodTreeAction V T ρ) {g : G} {u v : V}
    (hu : ρ g u = u) (hv : ρ g v = v) (p : T.Walk u v) (hp : p.IsPath) (i : ℕ) :
    ρ g (p.getVert i) = p.getVert i := by
  let q : T.Walk (ρ g u) (ρ g v) := p.map (hA.hom g)
  have hq : q.IsPath := hp.map (ρ g).injective
  let q' : T.Walk u v := q.copy hu hv
  have hq' : q'.IsPath := by simpa [q'] using hq
  have hsub := hA.isTree.isAcyclic.subsingleton_path u v
  have hpeq : q' = p := congrArg Subtype.val (@Subsingleton.elim _ hsub ⟨q', hq'⟩ ⟨p, hp⟩)
  have h1 : q'.getVert i = p.getVert i := congrArg (fun w : T.Walk u v => w.getVert i) hpeq
  have h2 : q'.getVert i = q.getVert i := by
    dsimp [q']
    exact SimpleGraph.Walk.getVert_copy q i hu hv
  have h3 : q.getVert i = ρ g (p.getVert i) := SimpleGraph.Walk.getVert_map (hA.hom g) p i
  rw [← h3, ← h2, h1]

lemma eq_one_of_fix_dist_ge_two (hA : GoodTreeAction V T ρ) {g : G} {u v : V}
    (hu : ρ g u = u) (hv : ρ g v = v) (hdist : 2 ≤ T.dist u v) : g = 1 := by
  rcases hA.isTree.connected.exists_path_of_dist u v with ⟨p, hp, hplen⟩
  have h2le : 2 ≤ p.length := by omega
  have h01 : T.Adj (p.getVert 0) (p.getVert 1) := p.adj_getVert_succ (by omega)
  have h12 : T.Adj (p.getVert 1) (p.getVert 2) := p.adj_getVert_succ (by omega)
  have hne : p.getVert 0 ≠ p.getVert 2 := by
    intro heq
    have := walk_getVert_inj_of_isPath hp (by omega) (by omega) heq
    omega
  exact hA.acyl g (p.getVert 1) (p.getVert 0) (p.getVert 2)
    h01.symm h12 hne
    (hA.fix_path_of_fix_endpoints hu hv p hp 1)
    (hA.fix_path_of_fix_endpoints hu hv p hp 0)
    (hA.fix_path_of_fix_endpoints hu hv p hp 2)

lemma dist_le_one_of_fix (hA : GoodTreeAction V T ρ) {g : G} (hg : g ≠ 1) {u v : V}
    (hu : ρ g u = u) (hv : ρ g v = v) : T.dist u v ≤ 1 := by
  by_contra h
  exact hg (hA.eq_one_of_fix_dist_ge_two hu hv (by omega))

lemma adj_or_eq_of_fix (hA : GoodTreeAction V T ρ) {g : G} (hg : g ≠ 1) {u v : V}
    (hu : ρ g u = u) (hv : ρ g v = v) : u = v ∨ T.Adj u v := by
  have hle := hA.dist_le_one_of_fix hg hu hv
  have h01 : T.dist u v = 0 ∨ T.dist u v = 1 := by omega
  rcases h01 with h0 | h1
  · left
    by_contra hne
    have : T.dist u v ≠ 0 := by
      rw [SimpleGraph.dist_ne_zero_iff_ne_and_reachable]
      exact ⟨hne, hA.isTree.connected u v⟩
    exact this h0
  · right
    exact SimpleGraph.dist_eq_one_iff_adj.mp h1

/-! #### Hyperbolic Axis Theory -/

def Axis (T : SimpleGraph V) (ρ : G →* Equiv.Perm V) (g : G) : Set V :=
  {x : V | ∀ y : V, T.dist x (ρ g x) ≤ T.dist y (ρ g y)}

lemma axis_conj (hA : GoodTreeAction V T ρ) (k g : G) :
    Axis T ρ (k * g * k⁻¹) = ρ k '' Axis T ρ g := by
  ext z
  constructor
  · intro hz
    refine ⟨ρ k⁻¹ z, ?_, ?_⟩
    · intro y
      have h1 := hz (ρ k y)
      have hL : T.dist (ρ k⁻¹ z) (ρ g (ρ k⁻¹ z)) = T.dist z (ρ (k * g * k⁻¹) z) := by
        rw [← hA.dist_map k]
        have hk : ρ k (ρ k⁻¹ z) = z := by
          simp
        have hkg : ρ k (ρ g (ρ k⁻¹ z)) = ρ (k * g * k⁻¹) z := by
          simp [map_mul]
        rw [hk, hkg]
      have hR : T.dist y (ρ g y) = T.dist (ρ k y) (ρ (k * g * k⁻¹) (ρ k y)) := by
        rw [← hA.dist_map k]
        have : ρ (k * g * k⁻¹) (ρ k y) = ρ k (ρ g y) := by
          simp [map_mul]
        rw [this]
      rw [hL, hR]
      exact h1
    · simp
  · rintro ⟨x, hx, rfl⟩ y
    have h1 := hx (ρ k⁻¹ y)
    have hL : T.dist (ρ k x) (ρ (k * g * k⁻¹) (ρ k x)) = T.dist x (ρ g x) := by
      have : ρ (k * g * k⁻¹) (ρ k x) = ρ k (ρ g x) := by simp [map_mul]
      rw [this, hA.dist_map]
    have hR : T.dist y (ρ (k * g * k⁻¹) y) = T.dist (ρ k⁻¹ y) (ρ g (ρ k⁻¹ y)) := by
      rw [← hA.dist_map k⁻¹]
      have : ρ k⁻¹ (ρ (k * g * k⁻¹) y) = ρ g (ρ k⁻¹ y) := by simp [map_mul]
      rw [this]
    rw [hL, hR]
    exact h1

lemma isGeoLine_dist (hA : GoodTreeAction V T ρ) (L : ℤ → V)
    (hadj : ∀ i : ℤ, T.Adj (L i) (L (i + 1)))
    (hnb : ∀ i : ℤ, L i ≠ L (i + 2)) (i j : ℤ) :
    T.dist (L i) (L j) = (i - j).natAbs := by
  suffices ∀ a b : ℤ, a ≤ b → T.dist (L a) (L b) = (b - a).toNat by
    rcases le_total i j with hij | hji
    · rw [this i j hij]
      omega
    · rw [SimpleGraph.dist_comm, this j i hji]
      omega
  intro a b hab
  let n : ℕ := (b - a).toNat
  have hbn : a + (n : ℤ) = b := by omega
  have h := walkOfFn_dist hA.isTree n (fun k => L (a + (k : ℤ)))
    (fun k _ => by
      have heq : a + ((k + 1 : ℕ) : ℤ) = a + (k : ℤ) + 1 := by omega
      rw [heq]
      exact hadj (a + (k : ℤ)))
    (fun k _ => by
      have heq : a + ((k + 2 : ℕ) : ℤ) = a + (k : ℤ) + 2 := by omega
      rw [heq]
      exact hnb (a + (k : ℤ)))
  simpa [hbn] using h

lemma geoLine_translation_dist (hA : GoodTreeAction V T ρ) (L : ℤ → V)
    (hadj : ∀ i : ℤ, T.Adj (L i) (L (i + 1)))
    (hnb : ∀ i : ℤ, L i ≠ L (i + 2))
    {h : G} {s : ℤ} (hs : s ≠ 0) (htrans : ∀ i : ℤ, ρ h (L i) = L (i + s)) (y : V) :
    ∃ d : ℕ, T.dist y (ρ h y) = 2 * d + s.natAbs ∧ (d = 0 ↔ y ∈ Set.range L) := by
  classical
  suffices hpos : ∀ (L' : ℤ → V),
      (∀ i : ℤ, T.Adj (L' i) (L' (i + 1))) →
      (∀ i : ℤ, L' i ≠ L' (i + 2)) →
      ∀ (m : ℕ), 0 < m → (∀ i : ℤ, ρ h (L' i) = L' (i + (m : ℤ))) →
      ∃ d : ℕ, T.dist y (ρ h y) = 2 * d + m ∧ (d = 0 ↔ y ∈ Set.range L') by
    by_cases hspos : 0 < s
    · rcases hpos L hadj hnb s.natAbs (by omega)
        (fun i => by
          have : (s.natAbs : ℤ) = s := by omega
          rw [this]
          exact htrans i) with ⟨d, hd, hiff⟩
      exact ⟨d, hd, hiff⟩
    · have hsneg : s < 0 := by omega
      let L' : ℤ → V := fun i => L (-i)
      have hadj' : ∀ i : ℤ, T.Adj (L' i) (L' (i + 1)) := by
        intro i
        have h1 : -(i + 1) + 1 = -i := by omega
        exact (h1 ▸ hadj (-(i + 1))).symm
      have hnb' : ∀ i : ℤ, L' i ≠ L' (i + 2) := by
        intro i heq
        have h1 : -(i + 2) + 2 = -i := by omega
        exact hnb (-(i + 2)) (by simpa [L', h1] using heq.symm)
      have htrans' : ∀ i : ℤ, ρ h (L' i) = L' (i + (s.natAbs : ℤ)) := by
        intro i
        have h1 : -(i + (s.natAbs : ℤ)) = -i + s := by omega
        simp only [L', h1]
        exact htrans (-i)
      rcases hpos L' hadj' hnb' s.natAbs (by omega) htrans' with ⟨d, hd, hiff⟩
      refine ⟨d, hd, hiff.trans ?_⟩
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨-i, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨-i, by simp [L']⟩
  intro L' hadj' hnb' m hm htrans'
  have hrange_bij : ∀ z : V, ρ h z ∈ Set.range L' ↔ z ∈ Set.range L' := by
    intro z
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨i - (m : ℤ), ?_⟩
      apply (ρ h).injective
      rw [htrans']
      have : i - (m : ℤ) + (m : ℤ) = i := by omega
      rw [this, hi]
    · rintro ⟨i, rfl⟩
      exact ⟨i + (m : ℤ), (htrans' i).symm⟩
  rcases hA.isTree.connected.exists_path_of_dist y (L' 0) with ⟨q, hqpath, _⟩
  have hex : ∃ r : ℕ, r ≤ q.length ∧ q.getVert r ∈ Set.range L' :=
    ⟨q.length, le_rfl, ⟨0, q.getVert_length.symm⟩⟩
  let d : ℕ := Nat.find hex
  have hd_spec : d ≤ q.length ∧ q.getVert d ∈ Set.range L' := Nat.find_spec hex
  have hd_min : ∀ r < d, q.getVert r ∉ Set.range L' := by
    intro r hr hmem
    exact Nat.find_min hex hr ⟨by omega, hmem⟩
  rcases hd_spec.2 with ⟨k, hk⟩
  let N : ℕ := d + m + d
  let f : ℕ → V := fun i =>
    if i ≤ d then q.getVert i
    else if i ≤ d + m then L' (k + ((i - d : ℕ) : ℤ))
    else ρ h (q.getVert (N - i))
  have hf_le_d : ∀ i ≤ d, f i = q.getVert i := fun i hi => by simp [f, hi]
  have hf_mid : ∀ i, d ≤ i → i ≤ d + m → f i = L' (k + ((i - d : ℕ) : ℤ)) := by
    intro i hdi hidm
    by_cases heq : i = d
    · subst heq
      simp [f, hk]
    · have hgt : ¬ i ≤ d := by omega
      simp [f, hgt, hidm]
  have hf_hi : ∀ i, d + m ≤ i → i ≤ N → f i = ρ h (q.getVert (N - i)) := by
    intro i hidm hiN
    by_cases heq : i = d + m
    · subst heq
      have hgt : ¬ d + m ≤ d := by omega
      have hsub : N - (d + m) = d := by omega
      simp only [f, hgt, le_refl, ↓reduceIte]
      rw [hsub, ← hk, htrans']
      congr 1
      omega
    · have h1 : ¬ i ≤ d := by omega
      have h2 : ¬ i ≤ d + m := by omega
      simp [f, h1, h2]
  have hf_adj : ∀ i < N, T.Adj (f i) (f (i + 1)) := by
    intro i hi
    by_cases h1 : i + 1 ≤ d
    · rw [hf_le_d i (by omega), hf_le_d (i + 1) h1]
      exact q.adj_getVert_succ (by omega)
    · by_cases h2 : i + 1 ≤ d + m
      · rw [hf_mid i (by omega) (by omega), hf_mid (i + 1) (by omega) h2]
        have heq : k + ((i + 1 - d : ℕ) : ℤ) = k + ((i - d : ℕ) : ℤ) + 1 := by omega
        rw [heq]
        exact hadj' _
      · rw [hf_hi i (by omega) (by omega), hf_hi (i + 1) (by omega) (by omega)]
        rw [← hA.adj_iff h]
        have hstep : N - i = (N - (i + 1)) + 1 := by omega
        rw [hstep]
        exact (q.adj_getVert_succ (by omega)).symm
  have hf_nb : ∀ i, i + 2 ≤ N → f i ≠ f (i + 2) := by
    intro i hi
    by_cases h1 : i + 2 ≤ d
    · rw [hf_le_d i (by omega), hf_le_d (i + 2) h1]
      intro heq
      have := walk_getVert_inj_of_isPath hqpath (by omega) (by omega) heq
      omega
    · by_cases h2 : i + 1 = d
      · rw [hf_le_d i (by omega), hf_mid (i + 2) (by omega) (by omega)]
        intro heq
        exact hd_min i (by omega) ⟨_, heq.symm⟩
      · by_cases h3 : i + 2 ≤ d + m
        · rw [hf_mid i (by omega) (by omega), hf_mid (i + 2) (by omega) h3]
          have heq : k + ((i + 2 - d : ℕ) : ℤ) = k + ((i - d : ℕ) : ℤ) + 2 := by omega
          rw [heq]
          exact hnb' _
        · by_cases h4 : i + 1 = d + m
          · rw [hf_mid i (by omega) (by omega), hf_hi (i + 2) (by omega) (by omega)]
            intro heq
            have hmem : ρ h (q.getVert (N - (i + 2))) ∈ Set.range L' := ⟨_, heq⟩
            rw [hrange_bij] at hmem
            exact hd_min (N - (i + 2)) (by omega) hmem
          · rw [hf_hi i (by omega) (by omega), hf_hi (i + 2) (by omega) (by omega)]
            intro heq
            have heq' := (ρ h).injective heq
            have := walk_getVert_inj_of_isPath hqpath (by omega) (by omega) heq'
            omega
  have hdist := walkOfFn_dist hA.isTree N f hf_adj hf_nb
  have hf0 : f 0 = y := by
    rw [hf_le_d 0 (Nat.zero_le d)]
    exact q.getVert_zero
  have hfN : f N = ρ h y := by
    rw [hf_hi N (by omega) le_rfl]
    simp [q.getVert_zero]
  rw [hf0, hfN] at hdist
  refine ⟨d, by omega, ?_⟩
  constructor
  · intro hd0
    have h0 : q.getVert 0 ∈ Set.range L' := by
      rw [← hd0]
      exact hd_spec.2
    simpa [q.getVert_zero] using h0
  · intro hy
    by_contra hd0
    exact hd_min 0 (by omega) (by simpa [q.getVert_zero] using hy)

lemma exists_axis_line (hA : GoodTreeAction V T ρ) {g : G} (hnofix : ∀ x : V, ρ g x ≠ x) :
    ∃ (L : ℤ → V) (m : ℕ), 2 ≤ m ∧
      (∀ i : ℤ, T.Adj (L i) (L (i + 1))) ∧
      (∀ i : ℤ, L i ≠ L (i + 2)) ∧
      (∀ i : ℤ, ρ g (L i) = L (i + (m : ℤ))) ∧
      Axis T ρ g = Set.range L := by
  classical
  have hneV : Nonempty V := hA.isTree.connected.nonempty
  obtain ⟨v₀⟩ := hneV
  have hex : ∃ d : ℕ, ∃ x : V, T.dist x (ρ g x) = d := ⟨T.dist v₀ (ρ g v₀), v₀, rfl⟩
  let m : ℕ := Nat.find hex
  obtain ⟨x₀, hx₀⟩ := Nat.find_spec hex
  have hm_min : ∀ y : V, m ≤ T.dist y (ρ g y) := by
    intro y
    exact Nat.find_min' hex ⟨y, rfl⟩
  have hm_ge2 : 2 ≤ m := by
    change 2 ≤ Nat.find hex
    rw [← hx₀]
    exact hA.two_le_disp_of_ne (hnofix x₀)
  rcases hA.isTree.connected.exists_path_of_dist x₀ (ρ g x₀) with ⟨p, hppath, hplen⟩
  have hplenm : p.length = m := by omega
  let L : ℤ → V := fun i => ρ (g ^ (i / (m : ℤ))) (p.getVert (i % (m : ℤ)).toNat)
  have hL_trans : ∀ i : ℤ, ρ g (L i) = L (i + (m : ℤ)) := by
    intro i
    have hdiv : (i + (m : ℤ)) / (m : ℤ) = i / (m : ℤ) + 1 := by
      rw [Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self (by omega)]
    have hmod : (i + (m : ℤ)) % (m : ℤ) = i % (m : ℤ) := Int.add_emod_right i (m : ℤ)
    simp only [L, hdiv, hmod]
    have hpow : g ^ (i / (m : ℤ) + 1) = g * g ^ (i / (m : ℤ)) := by
      rw [add_comm, zpow_one_add]
    rw [hpow, map_mul]
    rfl
  have hL_nat : ∀ r : ℕ, r ≤ m → L (r : ℤ) = p.getVert r := by
    intro r hr
    by_cases hlt : r < m
    · have hdiv : (r : ℤ) / (m : ℤ) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
      have hmod : (r : ℤ) % (m : ℤ) = (r : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
      simp [L, hdiv, hmod]
    · have hrm : r = m := by omega
      subst hrm
      have hdiv : (m : ℤ) / (m : ℤ) = 1 := Int.ediv_self (by omega)
      have hmod : (m : ℤ) % (m : ℤ) = 0 := Int.emod_self
      simp only [L, hdiv, hmod, Int.toNat_zero, zpow_one, p.getVert_zero]
      rw [← hplenm, p.getVert_length]
  have hL_shift : ∀ (q : ℤ) (i : ℤ), L (q * (m : ℤ) + i) = ρ (g ^ q) (L i) := by
    intro q i
    have hdiv : (q * (m : ℤ) + i) / (m : ℤ) = q + i / (m : ℤ) := by
      rw [add_comm, Int.add_mul_ediv_right _ _ (by omega), add_comm]
    have hmod : (q * (m : ℤ) + i) % (m : ℤ) = i % (m : ℤ) := by
      rw [add_comm, Int.add_mul_emod_self_right]
    simp only [L, hdiv, hmod, zpow_add, map_mul]
    rfl
  have hL_adj : ∀ i : ℤ, T.Adj (L i) (L (i + 1)) := by
    intro i
    let q : ℤ := i / (m : ℤ)
    let r : ℕ := (i % (m : ℤ)).toNat
    have hrlt : r < m := by
      have h1 := Int.emod_nonneg i (show (m : ℤ) ≠ 0 by omega)
      have h2 := Int.emod_lt_of_pos i (show (0 : ℤ) < (m : ℤ) by omega)
      omega
    have hi : i = q * (m : ℤ) + (r : ℤ) := by
      have h1 := Int.emod_nonneg i (show (m : ℤ) ≠ 0 by omega)
      have h2 := Int.emod_add_mul_ediv i (m : ℤ)
      have h3 : (r : ℤ) = i % (m : ℤ) := by omega
      rw [h3, add_comm, mul_comm]
      exact h2.symm
    have hi1 : i + 1 = q * (m : ℤ) + ((r + 1 : ℕ) : ℤ) := by omega
    rw [hi1]
    nth_rw 1 [hi]
    rw [hL_shift, hL_shift, ← hA.adj_iff]
    rw [hL_nat r (by omega), hL_nat (r + 1) (by omega)]
    exact p.adj_getVert_succ (by omega)
  have hL_nb : ∀ i : ℤ, L i ≠ L (i + 2) := by
    intro i
    let q : ℤ := i / (m : ℤ)
    let r : ℕ := (i % (m : ℤ)).toNat
    have hrlt : r < m := by
      have h1 := Int.emod_nonneg i (show (m : ℤ) ≠ 0 by omega)
      have h2 := Int.emod_lt_of_pos i (show (0 : ℤ) < (m : ℤ) by omega)
      omega
    have hi : i = q * (m : ℤ) + (r : ℤ) := by
      have h1 := Int.emod_nonneg i (show (m : ℤ) ≠ 0 by omega)
      have h2 := Int.emod_add_mul_ediv i (m : ℤ)
      have h3 : (r : ℤ) = i % (m : ℤ) := by omega
      rw [h3, add_comm, mul_comm]
      exact h2.symm
    have hi2 : i + 2 = q * (m : ℤ) + ((r + 2 : ℕ) : ℤ) := by omega
    rw [hi2]
    nth_rw 1 [hi]
    rw [hL_shift, hL_shift]
    intro heq
    have heq' := (ρ (g ^ q)).injective heq
    by_cases hr2 : r + 2 ≤ m
    · rw [hL_nat r (by omega), hL_nat (r + 2) hr2] at heq'
      have := walk_getVert_inj_of_isPath hppath (by omega) (by omega) heq'
      omega
    · have hrm1 : r = m - 1 := by omega
      rw [hrm1] at heq'
      have hL1 : L ((m - 1 : ℕ) : ℤ) = p.getVert (m - 1) := hL_nat (m - 1) (by omega)
      have hL2 : L (((m - 1) + 2 : ℕ) : ℤ) = ρ g (p.getVert 1) := by
        have hstep : (((m - 1) + 2 : ℕ) : ℤ) = (1 : ℤ) + (m : ℤ) := by omega
        rw [hstep, ← hL_trans, show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, hL_nat 1 (by omega)]
      rw [hL1, hL2] at heq'
      have hdist_le : T.dist (p.getVert 1) (p.getVert (m - 1)) ≤ m - 2 := by
        have hdrop := walkOfFn_dist hA.isTree (m - 2) (fun j => p.getVert (j + 1))
          (fun j hj => by
            have := p.adj_getVert_succ (i := j + 1) (by omega)
            simpa [Nat.add_assoc] using this)
          (fun j hj heqj => by
            have := walk_getVert_inj_of_isPath hppath (i := j + 1) (j := j + 2 + 1)
              (by omega) (by omega) heqj
            omega)
        have hlast : m - 2 + 1 = m - 1 := by omega
        simp only [Nat.zero_add, hlast] at hdrop
        exact le_of_eq hdrop
      have hmin1 := hm_min (p.getVert 1)
      rw [← heq'] at hmin1
      omega
  have hAxis : Axis T ρ g = Set.range L := by
    ext y
    rcases hA.geoLine_translation_dist L hL_adj hL_nb (show (m : ℤ) ≠ 0 by omega) hL_trans y with
      ⟨d, hd, hiff⟩
    change (∀ z : V, T.dist y (ρ g y) ≤ T.dist z (ρ g z)) ↔ y ∈ Set.range L
    constructor
    · intro hy
      have hle : T.dist y (ρ g y) ≤ T.dist x₀ (ρ g x₀) := hy x₀
      have : d = 0 := by omega
      exact hiff.mp this
    · intro hy z
      have hd0 : d = 0 := hiff.mpr hy
      have hmz := hm_min z
      omega
  exact ⟨L, m, hm_ge2, hL_adj, hL_nb, hL_trans, hAxis⟩

lemma pow_ne_one_of_nofix (hA : GoodTreeAction V T ρ) {g : G} (hnofix : ∀ x : V, ρ g x ≠ x)
    {n : ℕ} (hn : 0 < n) : g ^ n ≠ 1 := by
  rcases hA.exists_axis_line hnofix with ⟨L, m, hm, hadj, hnb, htrans, _⟩
  have htrans_n : ∀ i : ℤ, ρ (g ^ n) (L i) = L (i + ((n * m : ℕ) : ℤ)) := by
    induction n with
    | zero => omega
    | succ k ih =>
        intro i
        cases k with
        | zero =>
            simpa using htrans i
        | succ k =>
            rw [pow_succ', map_mul]
            change ρ g (ρ (g ^ (k + 1)) (L i)) = _
            rw [ih (Nat.succ_pos _) i, htrans]
            congr 1
            push_cast
            ring
  have hnm : 0 < n * m := Nat.mul_pos hn (by omega)
  rcases hA.geoLine_translation_dist L hadj hnb
      (show ((n * m : ℕ) : ℤ) ≠ 0 by omega) htrans_n (L 0) with ⟨d, hd, _⟩
  intro hgn
  rw [hgn, map_one] at hd
  simp only [Equiv.Perm.coe_one, id_eq, SimpleGraph.dist_self] at hd
  omega

lemma int_isometry_cases (f : ℤ → ℤ)
    (hiso : ∀ i j : ℤ, (f i - f j).natAbs = (i - j).natAbs) :
    (∀ i : ℤ, f i = f 0 + i) ∨ (∀ i : ℤ, f i = f 0 - i) := by
  have h01 : (f 1 - f 0).natAbs = 1 := by simpa using hiso 1 0
  have hcases : f 1 = f 0 + 1 ∨ f 1 = f 0 - 1 := by omega
  rcases hcases with hplus | hminus
  · left
    intro i
    have h0i := hiso i 0
    have h1i := hiso i 1
    omega
  · right
    intro i
    have h0i := hiso i 0
    have h1i := hiso i 1
    omega

lemma hyperbolic_stab_abelian_malnormal (hA : GoodTreeAction V T ρ) (hTF : TorsionFree G)
    {g : G} (hnofix : ∀ x : V, ρ g x ≠ x) :
    ∃ M : Subgroup G, g ∈ M ∧ abelian M ∧ Malnormal M := by
  classical
  rcases hA.exists_axis_line hnofix with ⟨L, m, hm, hadj, hnb, htrans, hAxis⟩
  have hL_dist : ∀ i j : ℤ, T.dist (L i) (L j) = (i - j).natAbs :=
    hA.isGeoLine_dist L hadj hnb
  have hL_inj : Function.Injective L := by
    intro i j hij
    have h0 : T.dist (L i) (L j) = 0 := by rw [hij, SimpleGraph.dist_self]
    rw [hL_dist] at h0
    omega
  let M : Subgroup G :=
    { carrier := {h : G | ∀ x : V, x ∈ Set.range L ↔ ρ h x ∈ Set.range L}
      one_mem' := fun x => by simp
      mul_mem' := fun {a b} ha hb x => by
        simp only [map_mul, Equiv.Perm.coe_mul, Function.comp_apply]
        exact (hb x).trans (ha (ρ b x))
      inv_mem' := fun {a} ha x => by
        have h := ha (ρ a⁻¹ x)
        have hinv : ρ a (ρ a⁻¹ x) = x := by simp
        rw [hinv] at h
        exact h.symm }
  have hgM : g ∈ M := by
    intro x
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨i + (m : ℤ), (htrans i).symm⟩
    · rintro ⟨i, hi⟩
      refine ⟨i - (m : ℤ), ?_⟩
      apply (ρ g).injective
      rw [htrans]
      have : i - (m : ℤ) + (m : ℤ) = i := by omega
      rw [this, hi]
  have hM_trans : ∀ h ∈ M, ∃ t : ℤ, ∀ i : ℤ, ρ h (L i) = L (i + t) := by
    intro h hh
    have hmem : ∀ i : ℤ, ∃ j : ℤ, L j = ρ h (L i) := fun i => (hh (L i)).mp ⟨i, rfl⟩
    let f : ℤ → ℤ := fun i => Classical.choose (hmem i)
    have hf : ∀ i : ℤ, L (f i) = ρ h (L i) := fun i => Classical.choose_spec (hmem i)
    have hiso : ∀ i j : ℤ, (f i - f j).natAbs = (i - j).natAbs := by
      intro i j
      rw [← hL_dist, ← hL_dist, hf i, hf j, hA.dist_map]
    rcases int_isometry_cases f hiso with hplus | hminus
    · refine ⟨f 0, fun i => ?_⟩
      rw [← hf i, hplus i, add_comm]
    · have hh2_fix : ∀ i : ℤ, ρ (h ^ 2) (L i) = L i := by
        intro i
        rw [sq, map_mul]
        change ρ h (ρ h (L i)) = L i
        rw [← hf i, ← hf (f i), hminus (f i), hminus i]
        congr 1
        omega
      have hh2_one : h ^ 2 = 1 :=
        hA.eq_one_of_fix_dist_ge_two (hh2_fix 0) (hh2_fix 2) (by rw [hL_dist]; omega)
      have hh_one : h = 1 := hTF h 2 (by omega) hh2_one
      have h0 : L (f 0) = L 0 := by rw [hf 0, hh_one, map_one]; rfl
      have h1 : L (f 1) = L 1 := by rw [hf 1, hh_one, map_one]; rfl
      have hf0 : f 0 = 0 := hL_inj h0
      have hf1 : f 1 = 1 := hL_inj h1
      have hcon := hminus 1
      omega
  have hM_ab : abelian M := by
    intro a ha b hb
    rcases hM_trans a ha with ⟨ta, hta⟩
    rcases hM_trans b hb with ⟨tb, htb⟩
    have hfix : ∀ i : ℤ, ρ (a * b * a⁻¹ * b⁻¹) (L i) = L i := by
      intro i
      have hta_inv : ∀ j : ℤ, ρ a⁻¹ (L j) = L (j - ta) := by
        intro j
        apply (ρ a).injective
        rw [hta]
        have h1 : ρ a (ρ a⁻¹ (L j)) = L j := by simp
        rw [h1]
        congr 1; omega
      have htb_inv : ∀ j : ℤ, ρ b⁻¹ (L j) = L (j - tb) := by
        intro j
        apply (ρ b).injective
        rw [htb]
        have h1 : ρ b (ρ b⁻¹ (L j)) = L j := by simp
        rw [h1]
        congr 1; omega
      simp only [map_mul, Equiv.Perm.coe_mul, Function.comp_apply, htb_inv, hta_inv, htb, hta]
      congr 1
      omega
    have hcomm1 : a * b * a⁻¹ * b⁻¹ = 1 :=
      hA.eq_one_of_fix_dist_ge_two (hfix 0) (hfix 2) (by rw [hL_dist]; omega)
    calc
      a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
      _ = b * a := by rw [hcomm1, one_mul]
  have hM_axis : ∀ h ∈ M, h ≠ 1 → Axis T ρ h = Set.range L := by
    intro h hh hhne
    rcases hM_trans h hh with ⟨t, ht⟩
    have ht0 : t ≠ 0 := by
      intro ht0
      subst ht0
      have hfix0 : ρ h (L 0) = L 0 := by simpa using ht 0
      have hfix2 : ρ h (L 2) = L 2 := by simpa using ht 2
      exact hhne (hA.eq_one_of_fix_dist_ge_two hfix0 hfix2 (by rw [hL_dist]; omega))
    ext y
    rcases hA.geoLine_translation_dist L hadj hnb ht0 ht y with ⟨dy, hdy, hiffy⟩
    change (∀ z : V, T.dist y (ρ h y) ≤ T.dist z (ρ h z)) ↔ y ∈ Set.range L
    constructor
    · intro hy
      rcases hA.geoLine_translation_dist L hadj hnb ht0 ht (L 0) with ⟨d0, hd0, hiff0⟩
      have hd0z : d0 = 0 := hiff0.mpr ⟨0, rfl⟩
      have hle := hy (L 0)
      have hdyz : dy = 0 := by omega
      exact hiffy.mp hdyz
    · intro hy z
      have hdyz : dy = 0 := hiffy.mpr hy
      rcases hA.geoLine_translation_dist L hadj hnb ht0 ht z with ⟨dz, hdz, _⟩
      omega
  have hM_mal : Malnormal M := by
    intro k hk h hh hkh
    by_contra hhne
    have hkhne : k * h * k⁻¹ ≠ 1 := by
      intro h1
      apply hhne
      calc
        h = k⁻¹ * (k * h * k⁻¹) * k := by group
        _ = 1 := by rw [h1]; group
    have h1 : Axis T ρ (k * h * k⁻¹) = Set.range L := hM_axis _ hkh hkhne
    have h2 : Axis T ρ (k * h * k⁻¹) = ρ k '' Set.range L := by
      rw [hA.axis_conj, hM_axis h hh hhne]
    have hEq : ρ k '' Set.range L = Set.range L := h2.symm.trans h1
    apply hk
    intro x
    constructor
    · intro hx
      rw [← hEq]
      exact ⟨x, hx, rfl⟩
    · intro hkx
      rw [← hEq] at hkx
      rcases hkx with ⟨y, hy, hky⟩
      rw [← (ρ k).injective hky]
      exact hy
  exact ⟨M, hgM, hM_ab, hM_mal⟩

end GoodTreeAction

end TreeGeometry

/-! ### Section 3: Amalgamated Free Products, Bass-Serre Trees, and CSA Preservation -/

section RootedTree

lemma isTree_of_parent {W : Type} (r : W) (parent : W → W) (size : W → ℕ)
    (hdec : ∀ x : W, x ≠ r → size (parent x) < size x) :
    let G : SimpleGraph W :=
      { Adj := fun x y => (x ≠ r ∧ parent x = y) ∨ (y ≠ r ∧ parent y = x)
        symm := ⟨fun _ _ h => h.symm⟩
        loopless := ⟨fun x h => by
          rcases h with ⟨hxr, hp⟩ | ⟨hxr, hp⟩ <;>
          · have := hdec x hxr
            rw [hp] at this
            omega⟩ }
    G.IsTree := by
  intro G
  have : Nonempty W := ⟨r⟩
  have hreach : ∀ n : ℕ, ∀ x : W, size x ≤ n → G.Reachable x r := by
    intro n
    induction n with
    | zero =>
        intro x hx
        by_cases hxr : x = r
        · rw [hxr]
        · have := hdec x hxr
          omega
    | succ n ih =>
        intro x hx
        by_cases hxr : x = r
        · rw [hxr]
        · have hlt := hdec x hxr
          have hadj : G.Adj x (parent x) := Or.inl ⟨hxr, rfl⟩
          exact (SimpleGraph.Adj.reachable hadj).trans (ih (parent x) (by omega))
  have hconn : G.Connected :=
    ⟨fun x y => (hreach (size x) x le_rfl).trans (hreach (size y) y le_rfl).symm⟩
  have hacyc : G.IsAcyclic := by
    intro v c hc
    have hlen3 : 3 ≤ c.length := hc.three_le_length
    have hv0 : c.getVert c.length = c.getVert 0 := c.getVert_length.trans c.getVert_zero.symm
    have hne : (Finset.range c.length).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
    rcases Finset.exists_max_image (Finset.range c.length) (fun i => size (c.getVert i)) hne with
      ⟨i, hi, hmax⟩
    rw [Finset.mem_range] at hi
    let x : W := c.getVert i
    let prevIdx : ℕ := if i = 0 then c.length - 1 else i - 1
    let nextIdx : ℕ := i + 1
    have hprev_lt : prevIdx < c.length := by dsimp [prevIdx]; split_ifs <;> omega
    have hnext_le : nextIdx ≤ c.length := by dsimp [nextIdx]; omega
    let y₁ : W := c.getVert prevIdx
    let y₂ : W := c.getVert nextIdx
    have hadj₁ : G.Adj x y₁ := by
      by_cases hi0 : i = 0
      · subst hi0
        have hstep := c.adj_getVert_succ (i := c.length - 1) (by omega)
        have hlast : c.length - 1 + 1 = c.length := by omega
        rw [hlast, hv0] at hstep
        simpa [x, y₁, prevIdx] using hstep.symm
      · have hstep := c.adj_getVert_succ (i := i - 1) (by omega)
        have hsucc : i - 1 + 1 = i := by omega
        rw [hsucc] at hstep
        simpa [x, y₁, prevIdx, hi0] using hstep.symm
    have hadj₂ : G.Adj x y₂ := c.adj_getVert_succ hi
    have hsize₁ : size y₁ ≤ size x := hmax prevIdx (Finset.mem_range.mpr hprev_lt)
    have hsize₂ : size y₂ ≤ size x := by
      by_cases hil : i + 1 = c.length
      · have hy₂ : y₂ = c.getVert 0 := by
          dsimp [y₂, nextIdx]
          rw [hil, hv0]
        rw [hy₂]
        exact hmax 0 (Finset.mem_range.mpr (by omega))
      · exact hmax (i + 1) (Finset.mem_range.mpr (by omega))
    have hp₁ : x ≠ r ∧ parent x = y₁ := by
      rcases hadj₁ with h | ⟨hyr, hpy⟩
      · exact h
      · have := hdec y₁ hyr
        rw [hpy] at this
        omega
    have hp₂ : x ≠ r ∧ parent x = y₂ := by
      rcases hadj₂ with h | ⟨hyr, hpy⟩
      · exact h
      · have := hdec y₂ hyr
        rw [hpy] at this
        omega
    have hy_eq : y₁ = y₂ := hp₁.2.symm.trans hp₂.2
    have hnodup : c.support.tail.Nodup := hc.support_nodup
    have hlen_supp : c.support.tail.length = c.length := by
      have := c.length_support
      simp [List.length_tail, this]
    have hget_tail : ∀ k : ℕ, (hk : k < c.length) →
        c.support.tail[k]'(by omega) = c.getVert (k + 1) := by
      intro k hk
      have h1 : c.support.tail[k]'(by omega) = c.support[k + 1]'(by rw [c.length_support]; omega) := by
        simp [List.getElem_tail]
      rw [h1, ← SimpleGraph.Walk.getVert_eq_support_getElem c (by omega)]
    by_cases hi0 : i = 0
    · subst hi0
      have h1 : c.getVert (c.length - 1) = c.getVert 1 := by simpa [y₁, y₂, prevIdx, nextIdx] using hy_eq
      have hidx1 : c.length - 2 < c.length := by omega
      have hidx2 : 0 < c.length := by omega
      have heq_t : c.support.tail[c.length - 2]'(by omega) = c.support.tail[0]'(by omega) := by
        rw [hget_tail (c.length - 2) hidx1, hget_tail 0 hidx2]
        have : c.length - 2 + 1 = c.length - 1 := by omega
        rw [this]
        exact h1
      have := (List.Nodup.getElem_inj_iff hnodup).mp heq_t
      omega
    · by_cases hi1 : i = 1
      · subst hi1
        have h1 : c.getVert 0 = c.getVert 2 := by simpa [y₁, y₂, prevIdx, nextIdx] using hy_eq
        have h2 : c.getVert c.length = c.getVert 2 := hv0.trans h1
        have heq_t : c.support.tail[c.length - 1]'(by omega) = c.support.tail[1]'(by omega) := by
          rw [hget_tail (c.length - 1) (by omega), hget_tail 1 (by omega)]
          have : c.length - 1 + 1 = c.length := by omega
          rw [this]
          exact h2
        have := (List.Nodup.getElem_inj_iff hnodup).mp heq_t
        omega
      · have h1 : c.getVert (i - 1) = c.getVert (i + 1) := by
          simpa [y₁, y₂, prevIdx, nextIdx, hi0] using hy_eq
        have heq_t : c.support.tail[i - 2]'(by omega) = c.support.tail[i]'(by omega) := by
          rw [hget_tail (i - 2) (by omega), hget_tail i hi]
          have : i - 2 + 1 = i - 1 := by omega
          rw [this]
          exact h1
        have := (List.Nodup.getElem_inj_iff hnodup).mp heq_t
        omega
  exact ⟨hconn, hacyc⟩

end RootedTree

structure AmalgData where
  P : Type
  Q : Type
  C : Type
  instP : Group P
  instQ : Group Q
  instC : Group C
  i₁ : C →* P
  i₂ : C →* Q
  hi₁ : Function.Injective i₁
  hi₂ : Function.Injective i₂

instance (D : AmalgData) : Group D.P := D.instP
instance (D : AmalgData) : Group D.Q := D.instQ
instance (D : AmalgData) : Group D.C := D.instC

namespace AmalgData

variable (D : AmalgData)

/-! #### Right-Coset Transversals -/

def cosetSetoidP : Setoid D.P where
  r x y := ∃ c : D.C, D.i₁ c * x = y
  iseqv :=
    ⟨fun x => ⟨1, by simp⟩,
     fun ⟨c, hc⟩ => ⟨c⁻¹, by rw [← hc, map_inv]; group⟩,
     fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ => ⟨c₂ * c₁, by rw [← h₂, ← h₁, map_mul, mul_assoc]⟩⟩

noncomputable def repP (p : D.P) : D.P := by
  classical
  letI := D.cosetSetoidP
  exact if p ∈ Set.range D.i₁ then 1 else Quotient.out (Quotient.mk' p)

lemma repP_mul_i₁ (c : D.C) (p : D.P) : D.repP (D.i₁ c * p) = D.repP p := by
  classical
  let _ := D.cosetSetoidP
  have hmem : D.i₁ c * p ∈ Set.range D.i₁ ↔ p ∈ Set.range D.i₁ := by
    constructor
    · rintro ⟨d, hd⟩
      refine ⟨c⁻¹ * d, ?_⟩
      rw [map_mul, map_inv, hd]
      group
    · rintro ⟨d, rfl⟩
      exact ⟨c * d, map_mul D.i₁ c d⟩
  have hq : @Quotient.mk' D.P D.cosetSetoidP (D.i₁ c * p) = @Quotient.mk' D.P D.cosetSetoidP p :=
    Quotient.sound ⟨c⁻¹, by rw [map_inv]; group⟩
  simp only [repP, hmem, hq]

lemma repP_one : D.repP 1 = 1 := by
  classical
  have h1 : (1 : D.P) ∈ Set.range D.i₁ := ⟨1, map_one D.i₁⟩
  simp [repP, h1]

lemma repP_eq_one_iff (p : D.P) : D.repP p = 1 ↔ p ∈ Set.range D.i₁ := by
  classical
  let _ := D.cosetSetoidP
  constructor
  · intro hp
    by_contra hnot
    simp only [repP, hnot, ↓reduceIte] at hp
    have hrel : D.cosetSetoidP.r (@Quotient.out D.P D.cosetSetoidP (@Quotient.mk' D.P D.cosetSetoidP p)) p :=
      Quotient.exact (@Quotient.out_eq D.P D.cosetSetoidP (@Quotient.mk' D.P D.cosetSetoidP p))
    rw [hp] at hrel
    rcases hrel with ⟨c, hc⟩
    exact hnot ⟨c, by simpa using hc⟩
  · intro hmem
    simp [repP, hmem]

lemma exists_cP (p : D.P) : ∃ c : D.C, D.i₁ c * D.repP p = p := by
  classical
  by_cases hmem : p ∈ Set.range D.i₁
  · rcases hmem with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have hrep : D.repP p = 1 := (D.repP_eq_one_iff p).mpr ⟨c, hc⟩
    rw [hrep, mul_one, hc]
  · simp only [repP, hmem, ↓reduceIte]
    exact Quotient.exact (@Quotient.out_eq D.P D.cosetSetoidP (@Quotient.mk' D.P D.cosetSetoidP p))

noncomputable def cP (p : D.P) : D.C := Classical.choose (D.exists_cP p)

lemma i₁_cP_mul_repP (p : D.P) : D.i₁ (D.cP p) * D.repP p = p :=
  Classical.choose_spec (D.exists_cP p)

lemma repP_idem (p : D.P) : D.repP (D.repP p) = D.repP p := by
  have h := D.repP_mul_i₁ (D.cP p) (D.repP p)
  rw [D.i₁_cP_mul_repP p] at h
  exact h.symm

lemma cP_mul_i₁ (c : D.C) (p : D.P) : D.cP (D.i₁ c * p) = c * D.cP p := by
  apply D.hi₁
  have h1 := D.i₁_cP_mul_repP (D.i₁ c * p)
  rw [D.repP_mul_i₁] at h1
  have h2 : D.i₁ (c * D.cP p) * D.repP p = D.i₁ c * p := by
    rw [map_mul, mul_assoc, D.i₁_cP_mul_repP]
  exact mul_right_cancel (h1.trans h2.symm)

lemma cP_i₁ (c : D.C) : D.cP (D.i₁ c) = c := by
  apply D.hi₁
  have h1 := D.i₁_cP_mul_repP (D.i₁ c)
  have h2 : D.repP (D.i₁ c) = 1 := (D.repP_eq_one_iff _).mpr ⟨c, rfl⟩
  simpa [h2] using h1

lemma cP_one : D.cP 1 = 1 := by
  simpa [map_one] using D.cP_i₁ 1

lemma cP_repP (p : D.P) : D.cP (D.repP p) = 1 := by
  apply D.hi₁
  have h1 := D.i₁_cP_mul_repP (D.repP p)
  rw [D.repP_idem] at h1
  have h2 : D.i₁ 1 * D.repP p = D.repP p := by simp
  exact mul_right_cancel (h1.trans h2.symm)

def cosetSetoidQ : Setoid D.Q where
  r x y := ∃ c : D.C, D.i₂ c * x = y
  iseqv :=
    ⟨fun x => ⟨1, by simp⟩,
     fun ⟨c, hc⟩ => ⟨c⁻¹, by rw [← hc, map_inv]; group⟩,
     fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ => ⟨c₂ * c₁, by rw [← h₂, ← h₁, map_mul, mul_assoc]⟩⟩

noncomputable def repQ (q : D.Q) : D.Q := by
  classical
  letI := D.cosetSetoidQ
  exact if q ∈ Set.range D.i₂ then 1 else Quotient.out (Quotient.mk' q)

lemma repQ_mul_i₂ (c : D.C) (q : D.Q) : D.repQ (D.i₂ c * q) = D.repQ q := by
  classical
  let _ := D.cosetSetoidQ
  have hmem : D.i₂ c * q ∈ Set.range D.i₂ ↔ q ∈ Set.range D.i₂ := by
    constructor
    · rintro ⟨d, hd⟩
      refine ⟨c⁻¹ * d, ?_⟩
      rw [map_mul, map_inv, hd]
      group
    · rintro ⟨d, rfl⟩
      exact ⟨c * d, map_mul D.i₂ c d⟩
  have hq : @Quotient.mk' D.Q D.cosetSetoidQ (D.i₂ c * q) = @Quotient.mk' D.Q D.cosetSetoidQ q :=
    Quotient.sound ⟨c⁻¹, by rw [map_inv]; group⟩
  simp only [repQ, hmem, hq]

lemma repQ_one : D.repQ 1 = 1 := by
  classical
  have h1 : (1 : D.Q) ∈ Set.range D.i₂ := ⟨1, map_one D.i₂⟩
  simp [repQ, h1]

lemma repQ_eq_one_iff (q : D.Q) : D.repQ q = 1 ↔ q ∈ Set.range D.i₂ := by
  classical
  let _ := D.cosetSetoidQ
  constructor
  · intro hq
    by_contra hnot
    simp only [repQ, hnot, ↓reduceIte] at hq
    have hrel : D.cosetSetoidQ.r (@Quotient.out D.Q D.cosetSetoidQ (@Quotient.mk' D.Q D.cosetSetoidQ q)) q :=
      Quotient.exact (@Quotient.out_eq D.Q D.cosetSetoidQ (@Quotient.mk' D.Q D.cosetSetoidQ q))
    rw [hq] at hrel
    rcases hrel with ⟨c, hc⟩
    exact hnot ⟨c, by simpa using hc⟩
  · intro hmem
    simp [repQ, hmem]

lemma exists_cQ (q : D.Q) : ∃ c : D.C, D.i₂ c * D.repQ q = q := by
  classical
  by_cases hmem : q ∈ Set.range D.i₂
  · rcases hmem with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have hrep : D.repQ q = 1 := (D.repQ_eq_one_iff q).mpr ⟨c, hc⟩
    rw [hrep, mul_one, hc]
  · simp only [repQ, hmem, ↓reduceIte]
    exact Quotient.exact (@Quotient.out_eq D.Q D.cosetSetoidQ (@Quotient.mk' D.Q D.cosetSetoidQ q))

noncomputable def cQ (q : D.Q) : D.C := Classical.choose (D.exists_cQ q)

lemma i₂_cQ_mul_repQ (q : D.Q) : D.i₂ (D.cQ q) * D.repQ q = q :=
  Classical.choose_spec (D.exists_cQ q)

lemma repQ_idem (q : D.Q) : D.repQ (D.repQ q) = D.repQ q := by
  have h := D.repQ_mul_i₂ (D.cQ q) (D.repQ q)
  rw [D.i₂_cQ_mul_repQ q] at h
  exact h.symm

lemma cQ_mul_i₂ (c : D.C) (q : D.Q) : D.cQ (D.i₂ c * q) = c * D.cQ q := by
  apply D.hi₂
  have h1 := D.i₂_cQ_mul_repQ (D.i₂ c * q)
  rw [D.repQ_mul_i₂] at h1
  have h2 : D.i₂ (c * D.cQ q) * D.repQ q = D.i₂ c * q := by
    rw [map_mul, mul_assoc, D.i₂_cQ_mul_repQ]
  exact mul_right_cancel (h1.trans h2.symm)

lemma cQ_i₂ (c : D.C) : D.cQ (D.i₂ c) = c := by
  apply D.hi₂
  have h1 := D.i₂_cQ_mul_repQ (D.i₂ c)
  have h2 : D.repQ (D.i₂ c) = 1 := (D.repQ_eq_one_iff _).mpr ⟨c, rfl⟩
  simpa [h2] using h1

lemma cQ_one : D.cQ 1 = 1 := by
  simpa [map_one] using D.cQ_i₂ 1

lemma cQ_repQ (q : D.Q) : D.cQ (D.repQ q) = 1 := by
  apply D.hi₂
  have h1 := D.i₂_cQ_mul_repQ (D.repQ q)
  rw [D.repQ_idem] at h1
  have h2 : D.i₂ 1 * D.repQ q = D.repQ q := by simp
  exact mul_right_cancel (h1.trans h2.symm)

/-! #### Van der Waerden Normal Forms and Permutations -/

def noHeadInl : List (Sum D.P D.Q) → Prop
  | Sum.inl _ :: _ => False
  | _ => True

def noHeadInr : List (Sum D.P D.Q) → Prop
  | Sum.inr _ :: _ => False
  | _ => True

def validTail : List (Sum D.P D.Q) → Prop
  | [] => True
  | Sum.inl p :: rest => D.repP p = p ∧ p ≠ 1 ∧ D.noHeadInl rest ∧ validTail rest
  | Sum.inr q :: rest => D.repQ q = q ∧ q ≠ 1 ∧ D.noHeadInr rest ∧ validTail rest

structure NF where
  c : D.C
  tail : List (Sum D.P D.Q)
  hvalid : D.validTail tail

lemma NF.ext {w₁ w₂ : D.NF} (hc : w₁.c = w₂.c) (ht : w₁.tail = w₂.tail) : w₁ = w₂ := by
  cases w₁; cases w₂; simp_all

def oneNF : D.NF := ⟨1, [], trivial⟩

noncomputable def mkPHead (x : D.P) (rest : List (Sum D.P D.Q))
    (hno : D.noHeadInl rest) (hval : D.validTail rest) : D.NF := by
  classical
  exact if h1 : D.repP x = 1 then
    ⟨D.cP x, rest, hval⟩
  else
    ⟨D.cP x, Sum.inl (D.repP x) :: rest, ⟨D.repP_idem x, h1, hno, hval⟩⟩

noncomputable def mkQHead (x : D.Q) (rest : List (Sum D.P D.Q))
    (hno : D.noHeadInr rest) (hval : D.validTail rest) : D.NF := by
  classical
  exact if h1 : D.repQ x = 1 then
    ⟨D.cQ x, rest, hval⟩
  else
    ⟨D.cQ x, Sum.inr (D.repQ x) :: rest, ⟨D.repQ_idem x, h1, hno, hval⟩⟩

noncomputable def actPFun (p : D.P) (w : D.NF) : D.NF :=
  match ht : w.tail with
  | Sum.inl p₁ :: rest =>
      let hv : D.validTail (Sum.inl p₁ :: rest) := ht ▸ w.hvalid
      D.mkPHead (p * D.i₁ w.c * p₁) rest hv.2.2.1 hv.2.2.2
  | [] =>
      D.mkPHead (p * D.i₁ w.c) [] trivial trivial
  | Sum.inr q₁ :: rest =>
      let hv : D.validTail (Sum.inr q₁ :: rest) := ht ▸ w.hvalid
      D.mkPHead (p * D.i₁ w.c) (Sum.inr q₁ :: rest) trivial hv

noncomputable def actQFun (q : D.Q) (w : D.NF) : D.NF :=
  match ht : w.tail with
  | Sum.inr q₁ :: rest =>
      let hv : D.validTail (Sum.inr q₁ :: rest) := ht ▸ w.hvalid
      D.mkQHead (q * D.i₂ w.c * q₁) rest hv.2.2.1 hv.2.2.2
  | [] =>
      D.mkQHead (q * D.i₂ w.c) [] trivial trivial
  | Sum.inl p₁ :: rest =>
      let hv : D.validTail (Sum.inl p₁ :: rest) := ht ▸ w.hvalid
      D.mkQHead (q * D.i₂ w.c) (Sum.inl p₁ :: rest) trivial hv

lemma actPFun_mkPHead (p x : D.P) (rest : List (Sum D.P D.Q))
    (hno : D.noHeadInl rest) (hval : D.validTail rest) :
    D.actPFun p (D.mkPHead x rest hno hval) = D.mkPHead (p * x) rest hno hval := by
  classical
  by_cases h1 : D.repP x = 1
  · have hmk : D.mkPHead x rest hno hval = ⟨D.cP x, rest, hval⟩ := by simp [mkPHead, h1]
    rw [hmk]
    have hx : D.i₁ (D.cP x) = x := by
      have := D.i₁_cP_mul_repP x
      simpa [h1] using this
    cases rest with
    | nil =>
        simp [actPFun, hx]
    | cons hd tl =>
        cases hd with
        | inl _ => exact False.elim hno
        | inr q₁ =>
            simp [actPFun, hx]
  · have hmk : D.mkPHead x rest hno hval =
        ⟨D.cP x, Sum.inl (D.repP x) :: rest, ⟨D.repP_idem x, h1, hno, hval⟩⟩ := by
      simp [mkPHead, h1]
    rw [hmk]
    simp only [actPFun, mul_assoc, D.i₁_cP_mul_repP]

lemma actPFun_one (w : D.NF) : D.actPFun 1 w = w := by
  classical
  rcases w with ⟨c, tail, hval⟩
  cases tail with
  | nil =>
      have hr : D.repP (D.i₁ c) = 1 := (D.repP_eq_one_iff _).mpr ⟨c, rfl⟩
      have hc : D.cP (D.i₁ c) = c := D.cP_i₁ c
      apply NF.ext <;> simp [actPFun, mkPHead, hr, hc]
  | cons hd rest =>
      cases hd with
      | inl p₁ =>
          have hrep : D.repP (D.i₁ c * p₁) = p₁ := by rw [D.repP_mul_i₁, hval.1]
          have hc : D.cP (D.i₁ c * p₁) = c := by rw [D.cP_mul_i₁, ← hval.1, D.cP_repP, mul_one]
          apply NF.ext <;> simp [actPFun, mkPHead, hrep, hval.2.1, hc]
      | inr q₁ =>
          have hr : D.repP (D.i₁ c) = 1 := (D.repP_eq_one_iff _).mpr ⟨c, rfl⟩
          have hc : D.cP (D.i₁ c) = c := D.cP_i₁ c
          apply NF.ext <;> simp [actPFun, mkPHead, hr, hc]

lemma actPFun_mul (p₁ p₂ : D.P) (w : D.NF) :
    D.actPFun (p₁ * p₂) w = D.actPFun p₁ (D.actPFun p₂ w) := by
  rcases w with ⟨c, tail, hval⟩
  cases tail with
  | nil =>
      change D.mkPHead (p₁ * p₂ * D.i₁ c) [] trivial trivial =
        D.actPFun p₁ (D.mkPHead (p₂ * D.i₁ c) [] trivial trivial)
      rw [D.actPFun_mkPHead p₁ (p₂ * D.i₁ c) [] trivial trivial, mul_assoc]
  | cons hd rest =>
      cases hd with
      | inl p₀ =>
          change D.mkPHead (p₁ * p₂ * D.i₁ c * p₀) rest hval.2.2.1 hval.2.2.2 =
            D.actPFun p₁ (D.mkPHead (p₂ * D.i₁ c * p₀) rest hval.2.2.1 hval.2.2.2)
          rw [D.actPFun_mkPHead p₁ (p₂ * D.i₁ c * p₀) rest hval.2.2.1 hval.2.2.2]
          have : p₁ * p₂ * D.i₁ c * p₀ = p₁ * (p₂ * D.i₁ c * p₀) := by group
          rw [this]
      | inr q₀ =>
          change D.mkPHead (p₁ * p₂ * D.i₁ c) (Sum.inr q₀ :: rest) trivial hval =
            D.actPFun p₁ (D.mkPHead (p₂ * D.i₁ c) (Sum.inr q₀ :: rest) trivial hval)
          rw [D.actPFun_mkPHead p₁ (p₂ * D.i₁ c) (Sum.inr q₀ :: rest) trivial hval, mul_assoc]

lemma actQFun_mkQHead (q x : D.Q) (rest : List (Sum D.P D.Q))
    (hno : D.noHeadInr rest) (hval : D.validTail rest) :
    D.actQFun q (D.mkQHead x rest hno hval) = D.mkQHead (q * x) rest hno hval := by
  classical
  by_cases h1 : D.repQ x = 1
  · have hmk : D.mkQHead x rest hno hval = ⟨D.cQ x, rest, hval⟩ := by simp [mkQHead, h1]
    rw [hmk]
    have hx : D.i₂ (D.cQ x) = x := by
      have := D.i₂_cQ_mul_repQ x
      simpa [h1] using this
    cases rest with
    | nil =>
        simp [actQFun, hx]
    | cons hd tl =>
        cases hd with
        | inr _ => exact False.elim hno
        | inl p₁ =>
            simp [actQFun, hx]
  · have hmk : D.mkQHead x rest hno hval =
        ⟨D.cQ x, Sum.inr (D.repQ x) :: rest, ⟨D.repQ_idem x, h1, hno, hval⟩⟩ := by
      simp [mkQHead, h1]
    rw [hmk]
    simp only [actQFun, mul_assoc, D.i₂_cQ_mul_repQ]

lemma actQFun_one (w : D.NF) : D.actQFun 1 w = w := by
  classical
  rcases w with ⟨c, tail, hval⟩
  cases tail with
  | nil =>
      have hr : D.repQ (D.i₂ c) = 1 := (D.repQ_eq_one_iff _).mpr ⟨c, rfl⟩
      have hc : D.cQ (D.i₂ c) = c := D.cQ_i₂ c
      apply NF.ext <;> simp [actQFun, mkQHead, hr, hc]
  | cons hd rest =>
      cases hd with
      | inr q₁ =>
          have hrep : D.repQ (D.i₂ c * q₁) = q₁ := by rw [D.repQ_mul_i₂, hval.1]
          have hc : D.cQ (D.i₂ c * q₁) = c := by rw [D.cQ_mul_i₂, ← hval.1, D.cQ_repQ, mul_one]
          apply NF.ext <;> simp [actQFun, mkQHead, hrep, hval.2.1, hc]
      | inl p₁ =>
          have hr : D.repQ (D.i₂ c) = 1 := (D.repQ_eq_one_iff _).mpr ⟨c, rfl⟩
          have hc : D.cQ (D.i₂ c) = c := D.cQ_i₂ c
          apply NF.ext <;> simp [actQFun, mkQHead, hr, hc]

lemma actQFun_mul (q₁ q₂ : D.Q) (w : D.NF) :
    D.actQFun (q₁ * q₂) w = D.actQFun q₁ (D.actQFun q₂ w) := by
  rcases w with ⟨c, tail, hval⟩
  cases tail with
  | nil =>
      change D.mkQHead (q₁ * q₂ * D.i₂ c) [] trivial trivial =
        D.actQFun q₁ (D.mkQHead (q₂ * D.i₂ c) [] trivial trivial)
      rw [D.actQFun_mkQHead q₁ (q₂ * D.i₂ c) [] trivial trivial, mul_assoc]
  | cons hd rest =>
      cases hd with
      | inr q₀ =>
          change D.mkQHead (q₁ * q₂ * D.i₂ c * q₀) rest hval.2.2.1 hval.2.2.2 =
            D.actQFun q₁ (D.mkQHead (q₂ * D.i₂ c * q₀) rest hval.2.2.1 hval.2.2.2)
          rw [D.actQFun_mkQHead q₁ (q₂ * D.i₂ c * q₀) rest hval.2.2.1 hval.2.2.2]
          have : q₁ * q₂ * D.i₂ c * q₀ = q₁ * (q₂ * D.i₂ c * q₀) := by group
          rw [this]
      | inl p₀ =>
          change D.mkQHead (q₁ * q₂ * D.i₂ c) (Sum.inl p₀ :: rest) trivial hval =
            D.actQFun q₁ (D.mkQHead (q₂ * D.i₂ c) (Sum.inl p₀ :: rest) trivial hval)
          rw [D.actQFun_mkQHead q₁ (q₂ * D.i₂ c) (Sum.inl p₀ :: rest) trivial hval, mul_assoc]

lemma actPFun_i₁ (c₀ : D.C) (w : D.NF) :
    D.actPFun (D.i₁ c₀) w = ⟨c₀ * w.c, w.tail, w.hvalid⟩ := by
  classical
  rcases w with ⟨c, tail, hval⟩
  cases tail with
  | nil =>
      have hr : D.repP (D.i₁ c₀ * D.i₁ c) = 1 := by
        rw [← map_mul]; exact (D.repP_eq_one_iff _).mpr ⟨c₀ * c, rfl⟩
      have hc : D.cP (D.i₁ c₀ * D.i₁ c) = c₀ * c := by rw [← map_mul, D.cP_i₁]
      apply NF.ext <;> simp [actPFun, mkPHead, hr, hc]
  | cons hd rest =>
      cases hd with
      | inl p₁ =>
          have hrep : D.repP (D.i₁ c₀ * D.i₁ c * p₁) = p₁ := by
            rw [← map_mul, D.repP_mul_i₁, hval.1]
          have hc : D.cP (D.i₁ c₀ * D.i₁ c * p₁) = c₀ * c := by
            rw [← map_mul, D.cP_mul_i₁, ← hval.1, D.cP_repP, mul_one]
          apply NF.ext <;> simp [actPFun, mkPHead, hrep, hval.2.1, hc]
      | inr q₁ =>
          have hr : D.repP (D.i₁ c₀ * D.i₁ c) = 1 := by
            rw [← map_mul]; exact (D.repP_eq_one_iff _).mpr ⟨c₀ * c, rfl⟩
          have hc : D.cP (D.i₁ c₀ * D.i₁ c) = c₀ * c := by rw [← map_mul, D.cP_i₁]
          apply NF.ext <;> simp [actPFun, mkPHead, hr, hc]

lemma actQFun_i₂ (c₀ : D.C) (w : D.NF) :
    D.actQFun (D.i₂ c₀) w = ⟨c₀ * w.c, w.tail, w.hvalid⟩ := by
  classical
  rcases w with ⟨c, tail, hval⟩
  cases tail with
  | nil =>
      have hr : D.repQ (D.i₂ c₀ * D.i₂ c) = 1 := by
        rw [← map_mul]; exact (D.repQ_eq_one_iff _).mpr ⟨c₀ * c, rfl⟩
      have hc : D.cQ (D.i₂ c₀ * D.i₂ c) = c₀ * c := by rw [← map_mul, D.cQ_i₂]
      apply NF.ext <;> simp [actQFun, mkQHead, hr, hc]
  | cons hd rest =>
      cases hd with
      | inr q₁ =>
          have hrep : D.repQ (D.i₂ c₀ * D.i₂ c * q₁) = q₁ := by
            rw [← map_mul, D.repQ_mul_i₂, hval.1]
          have hc : D.cQ (D.i₂ c₀ * D.i₂ c * q₁) = c₀ * c := by
            rw [← map_mul, D.cQ_mul_i₂, ← hval.1, D.cQ_repQ, mul_one]
          apply NF.ext <;> simp [actQFun, mkQHead, hrep, hval.2.1, hc]
      | inl p₁ =>
          have hr : D.repQ (D.i₂ c₀ * D.i₂ c) = 1 := by
            rw [← map_mul]; exact (D.repQ_eq_one_iff _).mpr ⟨c₀ * c, rfl⟩
          have hc : D.cQ (D.i₂ c₀ * D.i₂ c) = c₀ * c := by rw [← map_mul, D.cQ_i₂]
          apply NF.ext <;> simp [actQFun, mkQHead, hr, hc]

noncomputable def actP : D.P →* Equiv.Perm D.NF where
  toFun p :=
    { toFun := D.actPFun p
      invFun := D.actPFun p⁻¹
      left_inv := fun w => by rw [← D.actPFun_mul, inv_mul_cancel, D.actPFun_one]
      right_inv := fun w => by rw [← D.actPFun_mul, mul_inv_cancel, D.actPFun_one] }
  map_one' := by ext w; exact D.actPFun_one w
  map_mul' p₁ p₂ := by ext w; exact D.actPFun_mul p₁ p₂ w

noncomputable def actQ : D.Q →* Equiv.Perm D.NF where
  toFun q :=
    { toFun := D.actQFun q
      invFun := D.actQFun q⁻¹
      left_inv := fun w => by rw [← D.actQFun_mul, inv_mul_cancel, D.actQFun_one]
      right_inv := fun w => by rw [← D.actQFun_mul, mul_inv_cancel, D.actQFun_one] }
  map_one' := by ext w; exact D.actQFun_one w
  map_mul' q₁ q₂ := by ext w; exact D.actQFun_mul q₁ q₂ w

lemma actP_i₁_eq_actQ_i₂ (c : D.C) : D.actP (D.i₁ c) = D.actQ (D.i₂ c) := by
  ext w
  change D.actPFun (D.i₁ c) w = D.actQFun (D.i₂ c) w
  rw [D.actPFun_i₁, D.actQFun_i₂]

/-! #### The Amalgamated Group `D.Grp` and Normal-Form Equivalence -/

def GrpSub : Subgroup (Equiv.Perm D.NF) :=
  Subgroup.closure (Set.range D.actP ∪ Set.range D.actQ)

abbrev Grp : Type := D.GrpSub

noncomputable def inP : D.P →* D.Grp where
  toFun p := ⟨D.actP p, Subgroup.subset_closure (Or.inl ⟨p, rfl⟩)⟩
  map_one' := by apply Subtype.ext; exact map_one D.actP
  map_mul' p₁ p₂ := by apply Subtype.ext; exact map_mul D.actP p₁ p₂

noncomputable def inQ : D.Q →* D.Grp where
  toFun q := ⟨D.actQ q, Subgroup.subset_closure (Or.inr ⟨q, rfl⟩)⟩
  map_one' := by apply Subtype.ext; exact map_one D.actQ
  map_mul' q₁ q₂ := by apply Subtype.ext; exact map_mul D.actQ q₁ q₂

noncomputable def inC : D.C →* D.Grp := D.inP.comp D.i₁

lemma inP_i₁_eq_inQ_i₂ (c : D.C) : D.inP (D.i₁ c) = D.inQ (D.i₂ c) := by
  apply Subtype.ext
  exact D.actP_i₁_eq_actQ_i₂ c

lemma inC_eq_inQ_i₂ (c : D.C) : D.inC c = D.inQ (D.i₂ c) :=
  D.inP_i₁_eq_inQ_i₂ c

noncomputable def nf (g : D.Grp) : D.NF := g.1 D.oneNF

noncomputable def evalTail : List (Sum D.P D.Q) → D.Grp
  | [] => 1
  | Sum.inl p :: rest => D.inP p * evalTail rest
  | Sum.inr q :: rest => D.inQ q * evalTail rest

noncomputable def evalNF (w : D.NF) : D.Grp :=
  D.inC w.c * D.evalTail w.tail

lemma inP_mul_evalNF (p : D.P) (w : D.NF) :
    D.inP p * D.evalNF w = D.evalNF (D.actP p w) := by
  classical
  rcases w with ⟨c, tail, hval⟩
  cases tail with
  | nil =>
      change D.inP p * (D.inP (D.i₁ c) * 1) = D.evalNF (D.mkPHead (p * D.i₁ c) [] trivial trivial)
      unfold mkPHead
      split_ifs with h1
      · have hx : D.i₁ (D.cP (p * D.i₁ c)) = p * D.i₁ c := by
          have := D.i₁_cP_mul_repP (p * D.i₁ c)
          simpa [h1] using this
        simp [evalNF, inC, evalTail, hx, map_mul]
      · simp only [evalNF, inC, evalTail, MonoidHom.comp_apply, mul_one, ← map_mul,
          D.i₁_cP_mul_repP]
  | cons hd rest =>
      cases hd with
      | inl p₁ =>
          change D.inP p * (D.inP (D.i₁ c) * (D.inP p₁ * D.evalTail rest)) =
            D.evalNF (D.mkPHead (p * D.i₁ c * p₁) rest hval.2.2.1 hval.2.2.2)
          unfold mkPHead
          split_ifs with h1
          · have hx : D.i₁ (D.cP (p * D.i₁ c * p₁)) = p * D.i₁ c * p₁ := by
              have := D.i₁_cP_mul_repP (p * D.i₁ c * p₁)
              simpa [h1] using this
            rw [evalNF, inC, MonoidHom.comp_apply, hx, map_mul, map_mul, mul_assoc, mul_assoc]
          · simp only [evalNF, inC, evalTail, MonoidHom.comp_apply, ← mul_assoc, ← map_mul,
              D.i₁_cP_mul_repP]
      | inr q₁ =>
          change D.inP p * (D.inP (D.i₁ c) * (D.inQ q₁ * D.evalTail rest)) =
            D.evalNF (D.mkPHead (p * D.i₁ c) (Sum.inr q₁ :: rest) trivial hval)
          unfold mkPHead
          split_ifs with h1
          · have hx : D.i₁ (D.cP (p * D.i₁ c)) = p * D.i₁ c := by
              have := D.i₁_cP_mul_repP (p * D.i₁ c)
              simpa [h1] using this
            simp only [evalNF, inC, evalTail, MonoidHom.comp_apply, hx, map_mul, mul_assoc]
          · simp only [evalNF, inC, evalTail, MonoidHom.comp_apply, ← mul_assoc, ← map_mul,
              D.i₁_cP_mul_repP]

lemma inQ_mul_evalNF (q : D.Q) (w : D.NF) :
    D.inQ q * D.evalNF w = D.evalNF (D.actQ q w) := by
  classical
  rcases w with ⟨c, tail, hval⟩
  cases tail with
  | nil =>
      change D.inQ q * (D.inC c * 1) = D.evalNF (D.mkQHead (q * D.i₂ c) [] trivial trivial)
      rw [D.inC_eq_inQ_i₂]
      unfold mkQHead
      split_ifs with h1
      · have hx : D.i₂ (D.cQ (q * D.i₂ c)) = q * D.i₂ c := by
          have := D.i₂_cQ_mul_repQ (q * D.i₂ c)
          simpa [h1] using this
        simp [evalNF, D.inC_eq_inQ_i₂, evalTail, hx, map_mul]
      · simp only [evalNF, D.inC_eq_inQ_i₂, evalTail, mul_one, ← map_mul, D.i₂_cQ_mul_repQ]
  | cons hd rest =>
      cases hd with
      | inr q₁ =>
          change D.inQ q * (D.inC c * (D.inQ q₁ * D.evalTail rest)) =
            D.evalNF (D.mkQHead (q * D.i₂ c * q₁) rest hval.2.2.1 hval.2.2.2)
          rw [D.inC_eq_inQ_i₂]
          unfold mkQHead
          split_ifs with h1
          · have hx : D.i₂ (D.cQ (q * D.i₂ c * q₁)) = q * D.i₂ c * q₁ := by
              have := D.i₂_cQ_mul_repQ (q * D.i₂ c * q₁)
              simpa [h1] using this
            rw [evalNF, D.inC_eq_inQ_i₂, hx, map_mul, map_mul, mul_assoc, mul_assoc]
          · simp only [evalNF, D.inC_eq_inQ_i₂, evalTail, ← mul_assoc, ← map_mul, D.i₂_cQ_mul_repQ]
      | inl p₁ =>
          change D.inQ q * (D.inC c * (D.inP p₁ * D.evalTail rest)) =
            D.evalNF (D.mkQHead (q * D.i₂ c) (Sum.inl p₁ :: rest) trivial hval)
          rw [D.inC_eq_inQ_i₂]
          unfold mkQHead
          split_ifs with h1
          · have hx : D.i₂ (D.cQ (q * D.i₂ c)) = q * D.i₂ c := by
              have := D.i₂_cQ_mul_repQ (q * D.i₂ c)
              simpa [h1] using this
            simp only [evalNF, D.inC_eq_inQ_i₂, evalTail, hx, map_mul, mul_assoc]
          · simp only [evalNF, D.inC_eq_inQ_i₂, evalTail, ← mul_assoc, ← map_mul, D.i₂_cQ_mul_repQ]

lemma mul_evalNF (g : D.Grp) (w : D.NF) : g * D.evalNF w = D.evalNF (g.1 w) := by
  rcases g with ⟨f, hf⟩
  refine Subgroup.closure_induction
    (p := fun f (hf : f ∈ D.GrpSub) => ∀ w : D.NF, (⟨f, hf⟩ : D.Grp) * D.evalNF w = D.evalNF (f w))
    ?_ ?_ ?_ ?_ hf w
  · rintro _ (⟨p, rfl⟩ | ⟨q, rfl⟩) w
    · exact D.inP_mul_evalNF p w
    · exact D.inQ_mul_evalNF q w
  · intro w
    change (1 : D.Grp) * D.evalNF w = D.evalNF w
    simp
  · intro f₁ f₂ hf₁ hf₂ ih₁ ih₂ w
    change (⟨f₁, hf₁⟩ : D.Grp) * (⟨f₂, hf₂⟩ : D.Grp) * D.evalNF w = D.evalNF (f₁ (f₂ w))
    rw [mul_assoc, ih₂ w, ih₁ (f₂ w)]
  · intro f hf ih w
    have h1 := ih (f⁻¹ w)
    have h2 : f (f⁻¹ w) = w := f.apply_symm_apply w
    rw [h2] at h1
    calc
      (⟨f⁻¹, inv_mem hf⟩ : D.Grp) * D.evalNF w
          = (⟨f, hf⟩ : D.Grp)⁻¹ * ((⟨f, hf⟩ : D.Grp) * D.evalNF (f⁻¹ w)) := by rw [h1]; rfl
      _ = D.evalNF (f⁻¹ w) := by group

lemma evalNF_oneNF : D.evalNF D.oneNF = 1 := by
  simp [evalNF, oneNF, evalTail]

lemma evalNF_nf (g : D.Grp) : D.evalNF (D.nf g) = g := by
  have h := D.mul_evalNF g D.oneNF
  rw [D.evalNF_oneNF, mul_one] at h
  exact h.symm

lemma nf_evalNF (w : D.NF) : D.nf (D.evalNF w) = w := by
  classical
  rcases w with ⟨c, tail, hval⟩
  have htail : ∀ (t : List (Sum D.P D.Q)) (ht : D.validTail t),
      D.nf (D.evalTail t) = ⟨1, t, ht⟩ := by
    intro t
    induction t with
    | nil =>
        intro ht
        rfl
    | cons hd rest ih =>
        intro ht
        cases hd with
        | inl p =>
            change D.actPFun p (D.nf (D.evalTail rest)) = ⟨1, Sum.inl p :: rest, ht⟩
            rw [ih ht.2.2.2]
            have hcp : D.cP p = 1 := by rw [← ht.1, D.cP_repP]
            have hrep : D.repP p = p := ht.1
            have hne : p ≠ 1 := ht.2.1
            cases rest with
            | nil =>
                apply NF.ext <;> simp [actPFun, mkPHead, hrep, hne, hcp]
            | cons hd₂ rest₂ =>
                cases hd₂ with
                | inl _ => exact False.elim ht.2.2.1
                | inr q₂ =>
                    apply NF.ext <;> simp [actPFun, mkPHead, hrep, hne, hcp]
        | inr q =>
            change D.actQFun q (D.nf (D.evalTail rest)) = ⟨1, Sum.inr q :: rest, ht⟩
            rw [ih ht.2.2.2]
            have hcq : D.cQ q = 1 := by rw [← ht.1, D.cQ_repQ]
            have hrep : D.repQ q = q := ht.1
            have hne : q ≠ 1 := ht.2.1
            cases rest with
            | nil =>
                apply NF.ext <;> simp [actQFun, mkQHead, hrep, hne, hcq]
            | cons hd₂ rest₂ =>
                cases hd₂ with
                | inr _ => exact False.elim ht.2.2.1
                | inl p₂ =>
                    apply NF.ext <;> simp [actQFun, mkQHead, hrep, hne, hcq]
  change D.actPFun (D.i₁ c) (D.nf (D.evalTail tail)) = ⟨c, tail, hval⟩
  rw [htail tail hval, D.actPFun_i₁]
  apply NF.ext <;> simp

lemma nf_inP (p : D.P) : D.nf (D.inP p) = D.mkPHead p [] trivial trivial := by
  change D.actPFun p D.oneNF = _
  simp [actPFun, oneNF]

lemma nf_inQ (q : D.Q) : D.nf (D.inQ q) = D.mkQHead q [] trivial trivial := by
  change D.actQFun q D.oneNF = _
  simp [actQFun, oneNF]

lemma inP_injective : Function.Injective D.inP := by
  classical
  intro p₁ p₂ h
  have hnf := congrArg D.nf h
  rw [D.nf_inP, D.nf_inP] at hnf
  unfold mkPHead at hnf
  split_ifs at hnf with h1 h2 h2
  · have hc : D.cP p₁ = D.cP p₂ := congrArg NF.c hnf
    rw [← D.i₁_cP_mul_repP p₁, ← D.i₁_cP_mul_repP p₂, h1, h2, hc]
  · exfalso
    have ht := congrArg NF.tail hnf
    simp at ht
  · exfalso
    have ht := congrArg NF.tail hnf
    simp at ht
  · have hc : D.cP p₁ = D.cP p₂ := congrArg NF.c hnf
    have ht : D.repP p₁ = D.repP p₂ := by
      have := congrArg NF.tail hnf
      simpa using this
    rw [← D.i₁_cP_mul_repP p₁, ← D.i₁_cP_mul_repP p₂, hc, ht]

lemma inQ_injective : Function.Injective D.inQ := by
  classical
  intro q₁ q₂ h
  have hnf := congrArg D.nf h
  rw [D.nf_inQ, D.nf_inQ] at hnf
  unfold mkQHead at hnf
  split_ifs at hnf with h1 h2 h2
  · have hc : D.cQ q₁ = D.cQ q₂ := congrArg NF.c hnf
    rw [← D.i₂_cQ_mul_repQ q₁, ← D.i₂_cQ_mul_repQ q₂, h1, h2, hc]
  · exfalso
    have ht := congrArg NF.tail hnf
    simp at ht
  · exfalso
    have ht := congrArg NF.tail hnf
    simp at ht
  · have hc : D.cQ q₁ = D.cQ q₂ := congrArg NF.c hnf
    have ht : D.repQ q₁ = D.repQ q₂ := by
      have := congrArg NF.tail hnf
      simpa using this
    rw [← D.i₂_cQ_mul_repQ q₁, ← D.i₂_cQ_mul_repQ q₂, hc, ht]

lemma inC_injective : Function.Injective D.inC :=
  D.inP_injective.comp D.hi₁

lemma inP_eq_inQ_iff (p : D.P) (q : D.Q) :
    D.inP p = D.inQ q ↔ ∃ c : D.C, p = D.i₁ c ∧ q = D.i₂ c := by
  classical
  constructor
  · intro h
    have hnf := congrArg D.nf h
    rw [D.nf_inP, D.nf_inQ] at hnf
    unfold mkPHead mkQHead at hnf
    split_ifs at hnf with h1 h2 h2
    · refine ⟨D.cP p, ?_, ?_⟩
      · have := D.i₁_cP_mul_repP p
        simpa [h1] using this.symm
      · have hc : D.cP p = D.cQ q := congrArg NF.c hnf
        have := D.i₂_cQ_mul_repQ q
        simpa [h2, hc] using this.symm
    · exfalso; have := congrArg NF.tail hnf; simp at this
    · exfalso; have := congrArg NF.tail hnf; simp at this
    · exfalso; have := congrArg NF.tail hnf; simp at this
  · rintro ⟨c, rfl, rfl⟩
    exact D.inP_i₁_eq_inQ_i₂ c

lemma mem_inP_and_inQ_iff (g : D.Grp) :
    (g ∈ D.inP.range ∧ g ∈ D.inQ.range) ↔ g ∈ D.inC.range := by
  constructor
  · rintro ⟨⟨p, rfl⟩, ⟨q, hq⟩⟩
    rcases (D.inP_eq_inQ_iff p q).mp hq.symm with ⟨c, rfl, _⟩
    exact ⟨c, rfl⟩
  · rintro ⟨c, rfl⟩
    exact ⟨⟨D.i₁ c, rfl⟩, ⟨D.i₂ c, (D.inP_i₁_eq_inQ_i₂ c).symm⟩⟩

/-! #### The Bass-Serre Tree of `D.Grp` -/

abbrev V : Type := (D.Grp ⧸ D.inP.range) ⊕ (D.Grp ⧸ D.inQ.range)

noncomputable def ρ : D.Grp →* Equiv.Perm D.V where
  toFun g := Equiv.sumCongr (MulAction.toPerm g) (MulAction.toPerm g)
  map_one' := by ext x; cases x <;> simp
  map_mul' g₁ g₂ := by ext x; cases x <;> simp [mul_smul]

noncomputable def u₀ : D.V := Sum.inl (QuotientGroup.mk (1 : D.Grp))
noncomputable def v₀ : D.V := Sum.inr (QuotientGroup.mk (1 : D.Grp))

lemma rho_u₀_eq (k : D.Grp) : D.ρ k D.u₀ = Sum.inl (QuotientGroup.mk k) := by
  change Sum.inl (QuotientGroup.mk (k * 1)) = Sum.inl (QuotientGroup.mk k)
  rw [mul_one]

lemma rho_v₀_eq (k : D.Grp) : D.ρ k D.v₀ = Sum.inr (QuotientGroup.mk k) := by
  change Sum.inr (QuotientGroup.mk (k * 1)) = Sum.inr (QuotientGroup.mk k)
  rw [mul_one]

def BSTree : SimpleGraph D.V where
  Adj x y := ∃ g : D.Grp, (D.ρ g D.u₀ = x ∧ D.ρ g D.v₀ = y) ∨ (D.ρ g D.u₀ = y ∧ D.ρ g D.v₀ = x)
  symm := ⟨fun _ _ ⟨g, h⟩ => ⟨g, h.symm⟩⟩
  loopless := ⟨fun x ⟨g, h⟩ => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    · have := h1.trans h2.symm
      simp [ρ, u₀, v₀] at this⟩

lemma bstree_adj_u₀_v₀ : D.BSTree.Adj D.u₀ D.v₀ :=
  ⟨1, Or.inl ⟨by simp, by simp⟩⟩

lemma bstree_adj_iff (g : D.Grp) (x y : D.V) :
    D.BSTree.Adj x y ↔ D.BSTree.Adj (D.ρ g x) (D.ρ g y) := by
  constructor
  · rintro ⟨h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨g * h, Or.inl ⟨by simp [map_mul], by simp [map_mul]⟩⟩
    · exact ⟨g * h, Or.inr ⟨by simp [map_mul], by simp [map_mul]⟩⟩
  · rintro ⟨h, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · refine ⟨g⁻¹ * h, Or.inl ⟨?_, ?_⟩⟩
      · apply (D.ρ g).injective; simpa [map_mul] using h1
      · apply (D.ρ g).injective; simpa [map_mul] using h2
    · refine ⟨g⁻¹ * h, Or.inr ⟨?_, ?_⟩⟩
      · apply (D.ρ g).injective; simpa [map_mul] using h1
      · apply (D.ρ g).injective; simpa [map_mul] using h2

lemma rho_u₀_eq_u₀_iff (g : D.Grp) : D.ρ g D.u₀ = D.u₀ ↔ g ∈ D.inP.range := by
  rw [D.rho_u₀_eq, u₀, Sum.inl.injEq, QuotientGroup.eq]
  simp

lemma rho_v₀_eq_v₀_iff (g : D.Grp) : D.ρ g D.v₀ = D.v₀ ↔ g ∈ D.inQ.range := by
  rw [D.rho_v₀_eq, v₀, Sum.inr.injEq, QuotientGroup.eq]
  simp

lemma rho_edge_stab_iff (g : D.Grp) :
    (D.ρ g D.u₀ = D.u₀ ∧ D.ρ g D.v₀ = D.v₀) ↔ g ∈ D.inC.range := by
  rw [D.rho_u₀_eq_u₀_iff, D.rho_v₀_eq_v₀_iff, D.mem_inP_and_inQ_iff]

lemma rho_no_inversion (g : D.Grp) : ¬(D.ρ g D.u₀ = D.v₀ ∧ D.ρ g D.v₀ = D.u₀) := by
  rintro ⟨h, _⟩
  simp [ρ, u₀, v₀] at h

lemma rho_no_global_fix (hP : ∃ p : D.P, p ∉ D.i₁.range) (hQ : ∃ q : D.Q, q ∉ D.i₂.range) :
    ∀ x : D.V, ∃ g : D.Grp, D.ρ g x ≠ x := by
  rcases hP with ⟨p, hp⟩
  rcases hQ with ⟨q, hq⟩
  intro x
  cases x with
  | inl a =>
      refine Quotient.inductionOn' a (fun k => ?_)
      refine ⟨k * D.inQ q * k⁻¹, ?_⟩
      intro heq
      have h1 : D.ρ (D.inQ q) D.u₀ = D.u₀ := by
        apply (D.ρ k).injective
        have hku : D.ρ k D.u₀ = Sum.inl (QuotientGroup.mk k) := D.rho_u₀_eq k
        have hmul : D.ρ (k * D.inQ q * k⁻¹) (D.ρ k D.u₀) = D.ρ k (D.ρ (D.inQ q) D.u₀) := by
          simp [map_mul]
        rw [hku] at hmul
        rw [← hmul]
        exact heq.trans hku.symm
      rw [D.rho_u₀_eq_u₀_iff] at h1
      rcases h1 with ⟨p', hp'⟩
      rcases (D.inP_eq_inQ_iff p' q).mp hp' with ⟨c, _, hc⟩
      exact hq ⟨c, hc.symm⟩
  | inr b =>
      refine Quotient.inductionOn' b (fun k => ?_)
      refine ⟨k * D.inP p * k⁻¹, ?_⟩
      intro heq
      have h1 : D.ρ (D.inP p) D.v₀ = D.v₀ := by
        apply (D.ρ k).injective
        have hkv : D.ρ k D.v₀ = Sum.inr (QuotientGroup.mk k) := D.rho_v₀_eq k
        have hmul : D.ρ (k * D.inP p * k⁻¹) (D.ρ k D.v₀) = D.ρ k (D.ρ (D.inP p) D.v₀) := by
          simp [map_mul]
        rw [hkv] at hmul
        rw [← hmul]
        exact heq.trans hkv.symm
      rw [D.rho_v₀_eq_v₀_iff] at h1
      rcases h1 with ⟨q', hq'⟩
      rcases (D.inP_eq_inQ_iff p q').mp hq'.symm with ⟨c, hc, _⟩
      exact hp ⟨c, hc.symm⟩

/-! #### Proof that `D.BSTree.IsTree` via `RootedVerts` -/

abbrev TailP : Type := {t : List (Sum D.P D.Q) // D.validTail t ∧ D.noHeadInl t}
abbrev TailQ : Type := {t : List (Sum D.P D.Q) // D.validTail t ∧ D.noHeadInr t}
abbrev RootedVerts : Type := D.TailP ⊕ D.TailQ

def stripInl : List (Sum D.P D.Q) → List (Sum D.P D.Q)
  | Sum.inl _ :: rest => rest
  | t => t

def stripInr : List (Sum D.P D.Q) → List (Sum D.P D.Q)
  | Sum.inr _ :: rest => rest
  | t => t

def dropInl : (t : List (Sum D.P D.Q)) → D.validTail t → D.TailP
  | [], _ => ⟨[], trivial, trivial⟩
  | Sum.inl _ :: rest, h => ⟨rest, h.2.2.2, h.2.2.1⟩
  | Sum.inr q :: rest, h => ⟨Sum.inr q :: rest, h, trivial⟩

def dropInr : (t : List (Sum D.P D.Q)) → D.validTail t → D.TailQ
  | [], _ => ⟨[], trivial, trivial⟩
  | Sum.inr _ :: rest, h => ⟨rest, h.2.2.2, h.2.2.1⟩
  | Sum.inl p :: rest, h => ⟨Sum.inl p :: rest, h, trivial⟩

lemma dropInl_val (t : List (Sum D.P D.Q)) (h : D.validTail t) :
    (D.dropInl t h).1 = D.stripInl t := by
  cases t with
  | nil => rfl
  | cons hd rest => cases hd <;> rfl

lemma dropInr_val (t : List (Sum D.P D.Q)) (h : D.validTail t) :
    (D.dropInr t h).1 = D.stripInr t := by
  cases t with
  | nil => rfl
  | cons hd rest => cases hd <;> rfl

lemma dropInl_actPFun (p : D.P) (w : D.NF) :
    D.dropInl (D.actPFun p w).tail (D.actPFun p w).hvalid = D.dropInl w.tail w.hvalid := by
  classical
  apply Subtype.ext
  rw [D.dropInl_val, D.dropInl_val]
  rcases w with ⟨c, tail, hval⟩
  cases tail with
  | nil =>
      simp only [actPFun, mkPHead]
      split_ifs <;> rfl
  | cons hd rest =>
      cases hd with
      | inl p₁ =>
          simp only [actPFun, mkPHead]
          split_ifs
          · cases rest with
            | nil => rfl
            | cons hd₂ rest₂ =>
                cases hd₂ with
                | inl _ => exact False.elim hval.2.2.1
                | inr _ => rfl
          · rfl
      | inr q₁ =>
          simp only [actPFun, mkPHead]
          split_ifs <;> rfl

lemma dropInr_actQFun (q : D.Q) (w : D.NF) :
    D.dropInr (D.actQFun q w).tail (D.actQFun q w).hvalid = D.dropInr w.tail w.hvalid := by
  classical
  apply Subtype.ext
  rw [D.dropInr_val, D.dropInr_val]
  rcases w with ⟨c, tail, hval⟩
  cases tail with
  | nil =>
      simp only [actQFun, mkQHead]
      split_ifs <;> rfl
  | cons hd rest =>
      cases hd with
      | inr q₁ =>
          simp only [actQFun, mkQHead]
          split_ifs
          · cases rest with
            | nil => rfl
            | cons hd₂ rest₂ =>
                cases hd₂ with
                | inr _ => exact False.elim hval.2.2.1
                | inl _ => rfl
          · rfl
      | inl p₁ =>
          simp only [actQFun, mkQHead]
          split_ifs <;> rfl

noncomputable def toTailP : (D.Grp ⧸ D.inP.range) → D.TailP :=
  Quotient.lift (fun g : D.Grp => D.dropInl (D.nf g⁻¹).tail (D.nf g⁻¹).hvalid)
    (fun g₁ g₂ h => by
      have hrel : g₁⁻¹ * g₂ ∈ D.inP.range := QuotientGroup.leftRel_apply.mp h
      rcases hrel with ⟨p, hp⟩
      have hg₂ : g₂⁻¹ = D.inP p⁻¹ * g₁⁻¹ := by
        have h1 : g₂ = g₁ * D.inP p := by
          calc g₂ = g₁ * (g₁⁻¹ * g₂) := by group
          _ = g₁ * D.inP p := by rw [hp]
        rw [h1, mul_inv_rev, map_inv]
      have hnf : D.nf g₂⁻¹ = D.actPFun p⁻¹ (D.nf g₁⁻¹) := by rw [hg₂]; rfl
      apply Subtype.ext
      rw [D.dropInl_val, D.dropInl_val]
      have hdrop := congrArg Subtype.val (D.dropInl_actPFun p⁻¹ (D.nf g₁⁻¹))
      rw [D.dropInl_val, D.dropInl_val] at hdrop
      rw [← hdrop, ← hnf])

noncomputable def toTailQ : (D.Grp ⧸ D.inQ.range) → D.TailQ :=
  Quotient.lift (fun g : D.Grp => D.dropInr (D.nf g⁻¹).tail (D.nf g⁻¹).hvalid)
    (fun g₁ g₂ h => by
      have hrel : g₁⁻¹ * g₂ ∈ D.inQ.range := QuotientGroup.leftRel_apply.mp h
      rcases hrel with ⟨q, hq⟩
      have hg₂ : g₂⁻¹ = D.inQ q⁻¹ * g₁⁻¹ := by
        have h1 : g₂ = g₁ * D.inQ q := by
          calc g₂ = g₁ * (g₁⁻¹ * g₂) := by group
          _ = g₁ * D.inQ q := by rw [hq]
        rw [h1, mul_inv_rev, map_inv]
      have hnf : D.nf g₂⁻¹ = D.actQFun q⁻¹ (D.nf g₁⁻¹) := by rw [hg₂]; rfl
      apply Subtype.ext
      rw [D.dropInr_val, D.dropInr_val]
      have hdrop := congrArg Subtype.val (D.dropInr_actQFun q⁻¹ (D.nf g₁⁻¹))
      rw [D.dropInr_val, D.dropInr_val] at hdrop
      rw [← hdrop, ← hnf])

noncomputable def fromTailP (t : D.TailP) : D.Grp ⧸ D.inP.range :=
  QuotientGroup.mk (D.evalTail t.1)⁻¹

noncomputable def fromTailQ (t : D.TailQ) : D.Grp ⧸ D.inQ.range :=
  QuotientGroup.mk (D.evalTail t.1)⁻¹

lemma toTailP_fromTailP (t : D.TailP) : D.toTailP (D.fromTailP t) = t := by
  rcases t with ⟨tl, hval, hno⟩
  apply Subtype.ext
  change (D.dropInl (D.nf ((D.evalTail tl)⁻¹)⁻¹).tail _).1 = tl
  rw [D.dropInl_val]
  have hinv : ((D.evalTail tl)⁻¹)⁻¹ = D.evalNF ⟨1, tl, hval⟩ := by simp [evalNF]
  have htail : (D.nf ((D.evalTail tl)⁻¹)⁻¹).tail = tl := by
    rw [hinv, D.nf_evalNF]
  rw [htail]
  cases tl with
  | nil => rfl
  | cons hd rest =>
      cases hd with
      | inl _ => exact False.elim hno
      | inr _ => rfl

lemma toTailQ_fromTailQ (t : D.TailQ) : D.toTailQ (D.fromTailQ t) = t := by
  rcases t with ⟨tl, hval, hno⟩
  apply Subtype.ext
  change (D.dropInr (D.nf ((D.evalTail tl)⁻¹)⁻¹).tail _).1 = tl
  rw [D.dropInr_val]
  have hinv : ((D.evalTail tl)⁻¹)⁻¹ = D.evalNF ⟨1, tl, hval⟩ := by simp [evalNF]
  have htail : (D.nf ((D.evalTail tl)⁻¹)⁻¹).tail = tl := by
    rw [hinv, D.nf_evalNF]
  rw [htail]
  cases tl with
  | nil => rfl
  | cons hd rest =>
      cases hd with
      | inr _ => exact False.elim hno
      | inl _ => rfl

lemma fromTailP_toTailP (x : D.Grp ⧸ D.inP.range) : D.fromTailP (D.toTailP x) = x := by
  refine Quotient.inductionOn' x (fun g => ?_)
  change QuotientGroup.mk (D.evalTail (D.dropInl (D.nf g⁻¹).tail (D.nf g⁻¹).hvalid).1)⁻¹ =
    QuotientGroup.mk g
  rw [QuotientGroup.eq, D.dropInl_val]
  have hge : g⁻¹ = D.evalNF (D.nf g⁻¹) := (D.evalNF_nf g⁻¹).symm
  cases ht : (D.nf g⁻¹).tail with
  | nil =>
      have hg : g = (D.inP (D.i₁ (D.nf g⁻¹).c))⁻¹ := by
        have := congrArg Inv.inv hge
        simpa [evalNF, inC, ht, evalTail] using this
      dsimp only [stripInl]
      rw [evalTail, inv_one, inv_one, one_mul, hg, ← map_inv]
      exact ⟨(D.i₁ (D.nf g⁻¹).c)⁻¹, rfl⟩
  | cons hd rest =>
      cases hd with
      | inl p =>
          have hg : g = (D.evalTail rest)⁻¹ * (D.inP (D.i₁ (D.nf g⁻¹).c * p))⁻¹ := by
            have := congrArg Inv.inv hge
            simp only [inv_inv, evalNF, inC, MonoidHom.comp_apply, ht, evalTail,
              ← mul_assoc, ← map_mul, mul_inv_rev] at this
            exact this
          dsimp only [stripInl]
          rw [hg]
          have : ((D.evalTail rest)⁻¹)⁻¹ * ((D.evalTail rest)⁻¹ * (D.inP (D.i₁ (D.nf g⁻¹).c * p))⁻¹) =
              D.inP ((D.i₁ (D.nf g⁻¹).c * p)⁻¹) := by
            rw [map_inv]; group
          rw [this]
          exact ⟨_, rfl⟩
      | inr q =>
          have hg : g = (D.evalTail (Sum.inr q :: rest))⁻¹ * (D.inP (D.i₁ (D.nf g⁻¹).c))⁻¹ := by
            have := congrArg Inv.inv hge
            simp only [inv_inv, evalNF, inC, MonoidHom.comp_apply, ht, mul_inv_rev] at this
            exact this
          dsimp only [stripInl]
          rw [hg]
          have : ((D.evalTail (Sum.inr q :: rest))⁻¹)⁻¹ *
              ((D.evalTail (Sum.inr q :: rest))⁻¹ * (D.inP (D.i₁ (D.nf g⁻¹).c))⁻¹) =
              D.inP ((D.i₁ (D.nf g⁻¹).c)⁻¹) := by
            rw [map_inv]; group
          rw [this]
          exact ⟨_, rfl⟩

lemma fromTailQ_toTailQ (x : D.Grp ⧸ D.inQ.range) : D.fromTailQ (D.toTailQ x) = x := by
  refine Quotient.inductionOn' x (fun g => ?_)
  change QuotientGroup.mk (D.evalTail (D.dropInr (D.nf g⁻¹).tail (D.nf g⁻¹).hvalid).1)⁻¹ =
    QuotientGroup.mk g
  rw [QuotientGroup.eq, D.dropInr_val]
  have hge : g⁻¹ = D.evalNF (D.nf g⁻¹) := (D.evalNF_nf g⁻¹).symm
  cases ht : (D.nf g⁻¹).tail with
  | nil =>
      have hg : g = (D.inQ (D.i₂ (D.nf g⁻¹).c))⁻¹ := by
        have := congrArg Inv.inv hge
        simpa [evalNF, D.inC_eq_inQ_i₂, ht, evalTail] using this
      dsimp only [stripInr]
      rw [evalTail, inv_one, inv_one, one_mul, hg, ← map_inv]
      exact ⟨(D.i₂ (D.nf g⁻¹).c)⁻¹, rfl⟩
  | cons hd rest =>
      cases hd with
      | inr q =>
          have hg : g = (D.evalTail rest)⁻¹ * (D.inQ (D.i₂ (D.nf g⁻¹).c * q))⁻¹ := by
            have := congrArg Inv.inv hge
            simp only [inv_inv, evalNF, D.inC_eq_inQ_i₂, ht, evalTail,
              ← mul_assoc, ← map_mul, mul_inv_rev] at this
            exact this
          dsimp only [stripInr]
          rw [hg]
          have : ((D.evalTail rest)⁻¹)⁻¹ * ((D.evalTail rest)⁻¹ * (D.inQ (D.i₂ (D.nf g⁻¹).c * q))⁻¹) =
              D.inQ ((D.i₂ (D.nf g⁻¹).c * q)⁻¹) := by
            rw [map_inv]; group
          rw [this]
          exact ⟨_, rfl⟩
      | inl p =>
          have hg : g = (D.evalTail (Sum.inl p :: rest))⁻¹ * (D.inQ (D.i₂ (D.nf g⁻¹).c))⁻¹ := by
            have := congrArg Inv.inv hge
            simp only [inv_inv, evalNF, D.inC_eq_inQ_i₂, ht, mul_inv_rev] at this
            exact this
          dsimp only [stripInr]
          rw [hg]
          have : ((D.evalTail (Sum.inl p :: rest))⁻¹)⁻¹ *
              ((D.evalTail (Sum.inl p :: rest))⁻¹ * (D.inQ (D.i₂ (D.nf g⁻¹).c))⁻¹) =
              D.inQ ((D.i₂ (D.nf g⁻¹).c)⁻¹) := by
            rw [map_inv]; group
          rw [this]
          exact ⟨_, rfl⟩

noncomputable def vertEquiv : D.V ≃ D.RootedVerts :=
  Equiv.sumCongr
    ⟨D.toTailP, D.fromTailP, D.fromTailP_toTailP, D.toTailP_fromTailP⟩
    ⟨D.toTailQ, D.fromTailQ, D.fromTailQ_toTailQ, D.toTailQ_fromTailQ⟩

def rootVert : D.RootedVerts := Sum.inl ⟨[], trivial, trivial⟩

def vertSize : D.RootedVerts → ℕ
  | Sum.inl t => 2 * t.1.length
  | Sum.inr t => 2 * t.1.length + 1

def vertParent : D.RootedVerts → D.RootedVerts
  | Sum.inl ⟨[], _⟩ => D.rootVert
  | Sum.inl ⟨Sum.inl _ :: _, h⟩ => False.elim h.2
  | Sum.inl ⟨Sum.inr _ :: rest, h⟩ => Sum.inr ⟨rest, h.1.2.2.2, h.1.2.2.1⟩
  | Sum.inr ⟨[], _⟩ => D.rootVert
  | Sum.inr ⟨Sum.inr _ :: _, h⟩ => False.elim h.2
  | Sum.inr ⟨Sum.inl _ :: rest, h⟩ => Sum.inl ⟨rest, h.1.2.2.2, h.1.2.2.1⟩

lemma vertParent_size_lt (x : D.RootedVerts) (hx : x ≠ D.rootVert) :
    D.vertSize (D.vertParent x) < D.vertSize x := by
  rcases x with ⟨tl, hval, hno⟩ | ⟨tl, hval, hno⟩
  · cases tl with
    | nil => exact absurd rfl hx
    | cons hd rest =>
        cases hd with
        | inl _ => exact False.elim hno
        | inr _ => simp [vertParent, vertSize]; omega
  · cases tl with
    | nil => simp [vertParent, rootVert, vertSize]
    | cons hd rest =>
        cases hd with
        | inr _ => exact False.elim hno
        | inl _ => simp [vertParent, vertSize]

lemma bstree_isTree : D.BSTree.IsTree := by
  let RG : SimpleGraph D.RootedVerts :=
    { Adj := fun x y => (x ≠ D.rootVert ∧ D.vertParent x = y) ∨ (y ≠ D.rootVert ∧ D.vertParent y = x)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun x h => by
        rcases h with ⟨hxr, hp⟩ | ⟨hxr, hp⟩ <;>
        · have := D.vertParent_size_lt x hxr
          rw [hp] at this
          omega⟩ }
  have hRG : RG.IsTree := isTree_of_parent D.rootVert D.vertParent D.vertSize D.vertParent_size_lt
  have hadj_iff : ∀ x y : D.V, D.BSTree.Adj x y ↔ RG.Adj (D.vertEquiv x) (D.vertEquiv y) := by
    intro x y
    constructor
    · suffices ∀ g : D.Grp, RG.Adj (D.vertEquiv (D.ρ g D.u₀)) (D.vertEquiv (D.ρ g D.v₀)) by
        rintro ⟨g, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact this g
        · exact (this g).symm
      intro g
      rw [D.rho_u₀_eq, D.rho_v₀_eq]
      change RG.Adj (Sum.inl (D.dropInl (D.nf g⁻¹).tail (D.nf g⁻¹).hvalid))
        (Sum.inr (D.dropInr (D.nf g⁻¹).tail (D.nf g⁻¹).hvalid))
      cases hnf : D.nf g⁻¹ with
      | mk c tl hval =>
          cases tl with
          | nil =>
              right
              refine ⟨by simp [rootVert], ?_⟩
              dsimp only [dropInl, dropInr]
              rfl
          | cons hd rest =>
              cases hd with
              | inl p =>
                  right
                  refine ⟨by simp [rootVert], ?_⟩
                  dsimp only [dropInl, dropInr]
                  rfl
              | inr q =>
                  left
                  refine ⟨by simp [rootVert, dropInl], ?_⟩
                  dsimp only [dropInl, dropInr]
                  rfl
    · suffices ∀ a b : D.RootedVerts, a ≠ D.rootVert → D.vertParent a = b →
          D.BSTree.Adj (D.vertEquiv.symm a) (D.vertEquiv.symm b) by
        intro h
        have h' : D.BSTree.Adj (D.vertEquiv.symm (D.vertEquiv x)) (D.vertEquiv.symm (D.vertEquiv y)) := by
          rcases h with ⟨ha, hp⟩ | ⟨hb, hp⟩
          · exact this _ _ ha hp
          · exact (this _ _ hb hp).symm
        simpa using h'
      intro a b ha hp
      subst hp
      rcases a with ⟨tl, hval, hno⟩ | ⟨tl, hval, hno⟩
      · cases tl with
        | nil => exact absurd rfl ha
        | cons hd rest =>
            cases hd with
            | inl _ => exact False.elim hno
            | inr q =>
                let g : D.Grp := (D.evalTail (Sum.inr q :: rest))⁻¹
                refine ⟨g, Or.inl ⟨?_, ?_⟩⟩
                · rw [D.rho_u₀_eq]; rfl
                · rw [D.rho_v₀_eq]
                  change Sum.inr (QuotientGroup.mk (D.evalTail (Sum.inr q :: rest))⁻¹) =
                    Sum.inr (QuotientGroup.mk (D.evalTail rest)⁻¹)
                  congr 1
                  rw [QuotientGroup.eq]
                  simp only [evalTail, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel, mul_one]
                  exact ⟨q, rfl⟩
      · cases tl with
        | nil =>
            have h1 : D.vertEquiv.symm (Sum.inr ⟨[], hval, hno⟩) = D.v₀ := by
              change Sum.inr (QuotientGroup.mk (D.evalTail [])⁻¹) = Sum.inr (QuotientGroup.mk 1)
              simp [evalTail]
            have h2 : D.vertEquiv.symm (D.vertParent (Sum.inr ⟨[], hval, hno⟩)) = D.u₀ := by
              change Sum.inl (QuotientGroup.mk (D.evalTail [])⁻¹) = Sum.inl (QuotientGroup.mk 1)
              simp [evalTail]
            rw [h1, h2]
            exact (D.bstree_adj_u₀_v₀).symm
        | cons hd rest =>
            cases hd with
            | inr _ => exact False.elim hno
            | inl p =>
                let g : D.Grp := (D.evalTail (Sum.inl p :: rest))⁻¹
                refine ⟨g, Or.inr ⟨?_, ?_⟩⟩
                · rw [D.rho_u₀_eq]
                  change Sum.inl (QuotientGroup.mk (D.evalTail (Sum.inl p :: rest))⁻¹) =
                    Sum.inl (QuotientGroup.mk (D.evalTail rest)⁻¹)
                  congr 1
                  rw [QuotientGroup.eq]
                  simp only [evalTail, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel, mul_one]
                  exact ⟨p, rfl⟩
                · rw [D.rho_v₀_eq]; rfl
  let iso : D.BSTree ≃g RG :=
    { toEquiv := D.vertEquiv
      map_rel_iff' := fun {x y} => (hadj_iff x y).symm }
  exact ⟨iso.connected_iff.mpr hRG.connected, (iso.isAcyclic_iff).mpr hRG.isAcyclic⟩

/-! #### 1-Acylindricity, Torsion-Free, and CSA Preservation -/

lemma bstree_goodTreeAction (hM₁ : Malnormal D.i₁.range) (hM₂ : Malnormal D.i₂.range) :
    GoodTreeAction D.V D.BSTree D.ρ where
  isTree := D.bstree_isTree
  adj_iff := D.bstree_adj_iff
  bipartite := by
    refine ⟨fun x => match x with | Sum.inl _ => false | Sum.inr _ => true, ?_, ?_⟩
    · rintro x y ⟨g, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp [ρ, u₀, v₀]
    · intro g x; cases x <;> rfl
  acyl := by
    intro g x y₁ y₂ hxy₁ hxy₂ hne hxg hy₁g hy₂g
    rcases hxy₁ with ⟨k₁, ⟨hk₁x, hk₁y₁⟩ | ⟨hk₁y₁, hk₁x⟩⟩
    · -- x = ρ k₁ u₀, y₁ = ρ k₁ v₀
      rcases hxy₂ with ⟨k₂, ⟨hk₂x, hk₂y₂⟩ | ⟨hk₂y₂, hk₂x⟩⟩
      · -- Conjugate by k₁⁻¹: g' := k₁⁻¹ g k₁ fixes u₀, v₀, and ρ (k₁⁻¹ k₂) v₀
        let g' : D.Grp := k₁⁻¹ * g * k₁
        let h : D.Grp := k₁⁻¹ * k₂
        have hg'u : D.ρ g' D.u₀ = D.u₀ := by
          apply (D.ρ k₁).injective
          have : D.ρ k₁ (D.ρ g' D.u₀) = D.ρ g (D.ρ k₁ D.u₀) := by simp [g', map_mul]
          rw [this, hk₁x, hxg]
        have hg'v : D.ρ g' D.v₀ = D.v₀ := by
          apply (D.ρ k₁).injective
          have : D.ρ k₁ (D.ρ g' D.v₀) = D.ρ g (D.ρ k₁ D.v₀) := by simp [g', map_mul]
          rw [this, hk₁y₁, hy₁g]
        have hhu : D.ρ h D.u₀ = D.u₀ := by
          apply (D.ρ k₁).injective
          have : D.ρ k₁ (D.ρ h D.u₀) = D.ρ k₂ D.u₀ := by simp [h, map_mul]
          rw [this, hk₂x, hk₁x]
        have hhv_ne : D.ρ h D.v₀ ≠ D.v₀ := by
          intro heq
          apply hne
          have h1 : D.ρ k₂ D.v₀ = D.ρ k₁ (D.ρ h D.v₀) := by simp [h, map_mul]
          rw [← hk₁y₁, ← hk₂y₂, h1, heq]
        have hg'hv : D.ρ g' (D.ρ h D.v₀) = D.ρ h D.v₀ := by
          apply (D.ρ k₁).injective
          have h1 : D.ρ k₁ (D.ρ g' (D.ρ h D.v₀)) = D.ρ g (D.ρ k₂ D.v₀) := by simp [g', h, map_mul]
          have h2 : D.ρ k₁ (D.ρ h D.v₀) = D.ρ k₂ D.v₀ := by simp [h, map_mul]
          rw [h1, h2, hk₂y₂, hy₂g]
        rcases (D.rho_edge_stab_iff g').mp ⟨hg'u, hg'v⟩ with ⟨c, hc⟩
        rcases (D.rho_u₀_eq_u₀_iff h).mp hhu with ⟨p, hp⟩
        have hp_not : p ∉ D.i₁.range := by
          rintro ⟨c', rfl⟩
          apply hhv_ne
          rw [← hp, D.inP_i₁_eq_inQ_i₂]
          exact (D.rho_v₀_eq_v₀_iff _).mpr ⟨D.i₂ c', rfl⟩
        have hconj_v : D.ρ (h⁻¹ * g' * h) D.v₀ = D.v₀ := by
          apply (D.ρ h).injective
          have : D.ρ h (D.ρ (h⁻¹ * g' * h) D.v₀) = D.ρ g' (D.ρ h D.v₀) := by simp [map_mul]
          rw [this, hg'hv]
        have hconj_u : D.ρ (h⁻¹ * g' * h) D.u₀ = D.u₀ := by
          rw [D.rho_u₀_eq_u₀_iff, ← hp, ← hc]
          exact ⟨p⁻¹ * D.i₁ c * p, by simp [inC, map_mul]⟩
        rcases (D.rho_edge_stab_iff (h⁻¹ * g' * h)).mp ⟨hconj_u, hconj_v⟩ with ⟨c', hc'⟩
        have hpcp : p⁻¹ * D.i₁ c * p = D.i₁ c' := by
          apply D.inP_injective
          have h1 : D.inP (p⁻¹ * D.i₁ c * p) = h⁻¹ * g' * h := by
            rw [← hp, ← hc]; simp [inC, map_mul]
          exact h1.trans hc'.symm
        have hp_inv_not : p⁻¹ ∉ D.i₁.range := fun hmem => hp_not (by simpa using inv_mem hmem)
        have hc1 : D.i₁ c = 1 :=
          hM₁ p⁻¹ hp_inv_not (D.i₁ c) ⟨c, rfl⟩ ⟨c', by simpa [inv_inv] using hpcp.symm⟩
        have hg'1 : g' = 1 := by rw [← hc]; simp [inC, hc1]
        calc g = k₁ * g' * k₁⁻¹ := by dsimp [g']; group
        _ = 1 := by rw [hg'1]; group
      · exfalso
        have := hk₁x.trans hk₂x.symm
        simp [ρ, u₀, v₀] at this
    · -- x = ρ k₁ v₀, y₁ = ρ k₁ u₀
      rcases hxy₂ with ⟨k₂, ⟨hk₂x, hk₂y₂⟩ | ⟨hk₂y₂, hk₂x⟩⟩
      · exfalso
        have := hk₁x.trans hk₂x.symm
        simp [ρ, u₀, v₀] at this
      · let g' : D.Grp := k₁⁻¹ * g * k₁
        let h : D.Grp := k₁⁻¹ * k₂
        have hg'v : D.ρ g' D.v₀ = D.v₀ := by
          apply (D.ρ k₁).injective
          have : D.ρ k₁ (D.ρ g' D.v₀) = D.ρ g (D.ρ k₁ D.v₀) := by simp [g', map_mul]
          rw [this, hk₁x, hxg]
        have hg'u : D.ρ g' D.u₀ = D.u₀ := by
          apply (D.ρ k₁).injective
          have : D.ρ k₁ (D.ρ g' D.u₀) = D.ρ g (D.ρ k₁ D.u₀) := by simp [g', map_mul]
          rw [this, hk₁y₁, hy₁g]
        have hhv : D.ρ h D.v₀ = D.v₀ := by
          apply (D.ρ k₁).injective
          have : D.ρ k₁ (D.ρ h D.v₀) = D.ρ k₂ D.v₀ := by simp [h, map_mul]
          rw [this, hk₂x, hk₁x]
        have hhu_ne : D.ρ h D.u₀ ≠ D.u₀ := by
          intro heq
          apply hne
          have h1 : D.ρ k₂ D.u₀ = D.ρ k₁ (D.ρ h D.u₀) := by simp [h, map_mul]
          rw [← hk₁y₁, ← hk₂y₂, h1, heq]
        have hg'hu : D.ρ g' (D.ρ h D.u₀) = D.ρ h D.u₀ := by
          apply (D.ρ k₁).injective
          have h1 : D.ρ k₁ (D.ρ g' (D.ρ h D.u₀)) = D.ρ g (D.ρ k₂ D.u₀) := by simp [g', h, map_mul]
          have h2 : D.ρ k₁ (D.ρ h D.u₀) = D.ρ k₂ D.u₀ := by simp [h, map_mul]
          rw [h1, h2, hk₂y₂, hy₂g]
        rcases (D.rho_edge_stab_iff g').mp ⟨hg'u, hg'v⟩ with ⟨c, hc⟩
        rcases (D.rho_v₀_eq_v₀_iff h).mp hhv with ⟨q, hq⟩
        have hq_not : q ∉ D.i₂.range := by
          rintro ⟨c', rfl⟩
          apply hhu_ne
          rw [← hq, ← D.inP_i₁_eq_inQ_i₂]
          exact (D.rho_u₀_eq_u₀_iff _).mpr ⟨D.i₁ c', rfl⟩
        have hconj_u : D.ρ (h⁻¹ * g' * h) D.u₀ = D.u₀ := by
          apply (D.ρ h).injective
          have : D.ρ h (D.ρ (h⁻¹ * g' * h) D.u₀) = D.ρ g' (D.ρ h D.u₀) := by simp [map_mul]
          rw [this, hg'hu]
        have hconj_v : D.ρ (h⁻¹ * g' * h) D.v₀ = D.v₀ := by
          rw [D.rho_v₀_eq_v₀_iff, ← hq, ← hc, D.inC_eq_inQ_i₂]
          exact ⟨q⁻¹ * D.i₂ c * q, by simp [map_mul]⟩
        rcases (D.rho_edge_stab_iff (h⁻¹ * g' * h)).mp ⟨hconj_u, hconj_v⟩ with ⟨c', hc'⟩
        have hqcq : q⁻¹ * D.i₂ c * q = D.i₂ c' := by
          apply D.inQ_injective
          have h1 : D.inQ (q⁻¹ * D.i₂ c * q) = h⁻¹ * g' * h := by
            rw [← hq, ← hc, D.inC_eq_inQ_i₂]; simp [map_mul]
          exact h1.trans (hc'.symm.trans (D.inC_eq_inQ_i₂ c'))
        have hq_inv_not : q⁻¹ ∉ D.i₂.range := fun hmem => hq_not (by simpa using inv_mem hmem)
        have hc1 : D.i₂ c = 1 :=
          hM₂ q⁻¹ hq_inv_not (D.i₂ c) ⟨c, rfl⟩ ⟨c', by simpa [inv_inv] using hqcq.symm⟩
        have hg'1 : g' = 1 := by rw [← hc, D.inC_eq_inQ_i₂, hc1, map_one]
        calc g = k₁ * g' * k₁⁻¹ := by dsimp [g']; group
        _ = 1 := by rw [hg'1]; group

lemma amalg_torsionFree (hTFP : TorsionFree D.P) (hTFQ : TorsionFree D.Q)
    (hM₁ : Malnormal D.i₁.range) (hM₂ : Malnormal D.i₂.range) :
    TorsionFree D.Grp := by
  have hA := D.bstree_goodTreeAction hM₁ hM₂
  intro g n hn hgn
  by_cases hfix : ∃ x : D.V, D.ρ g x = x
  · rcases hfix with ⟨x, hx⟩
    cases x with
    | inl a =>
        refine Quotient.inductionOn' a (fun k hx => ?_) hx
        have hkgk : k⁻¹ * g * k ∈ D.inP.range := by
          rw [← D.rho_u₀_eq_u₀_iff]
          apply (D.ρ k).injective
          have hku : D.ρ k D.u₀ = Sum.inl (QuotientGroup.mk k) := D.rho_u₀_eq k
          have : D.ρ k (D.ρ (k⁻¹ * g * k) D.u₀) = D.ρ g (D.ρ k D.u₀) := by simp [map_mul]
          rw [this, hku, hx]
        rcases hkgk with ⟨p, hp⟩
        have hpn : p ^ n = 1 := by
          apply D.inP_injective
          have hcp : (k⁻¹ * g * k) ^ n = k⁻¹ * g ^ n * k := by
            simpa using conj_pow (a := k⁻¹) (b := g) (i := n)
          rw [map_pow, hp, hcp, hgn]
          simp
        have hp1 : p = 1 := hTFP p n hn hpn
        rw [hp1, map_one] at hp
        calc g = k * (k⁻¹ * g * k) * k⁻¹ := by group
        _ = 1 := by rw [← hp]; group
    | inr b =>
        refine Quotient.inductionOn' b (fun k hx => ?_) hx
        have hkgk : k⁻¹ * g * k ∈ D.inQ.range := by
          rw [← D.rho_v₀_eq_v₀_iff]
          apply (D.ρ k).injective
          have hkv : D.ρ k D.v₀ = Sum.inr (QuotientGroup.mk k) := D.rho_v₀_eq k
          have : D.ρ k (D.ρ (k⁻¹ * g * k) D.v₀) = D.ρ g (D.ρ k D.v₀) := by simp [map_mul]
          rw [this, hkv, hx]
        rcases hkgk with ⟨q, hq⟩
        have hqn : q ^ n = 1 := by
          apply D.inQ_injective
          have hcp : (k⁻¹ * g * k) ^ n = k⁻¹ * g ^ n * k := by
            simpa using conj_pow (a := k⁻¹) (b := g) (i := n)
          rw [map_pow, hq, hcp, hgn]
          simp
        have hq1 : q = 1 := hTFQ q n hn hqn
        rw [hq1, map_one] at hq
        calc g = k * (k⁻¹ * g * k) * k⁻¹ := by group
        _ = 1 := by rw [← hq]; group
  · push Not at hfix
    exact absurd hgn (hA.pow_ne_one_of_nofix hfix hn)

lemma amalg_csa (hTFP : TorsionFree D.P) (hTFQ : TorsionFree D.Q)
    (hCSAP : csa D.P) (hCSAQ : csa D.Q)
    (hM₁ : Malnormal D.i₁.range) (hM₂ : Malnormal D.i₂.range) :
    csa D.Grp := by
  have hA := D.bstree_goodTreeAction hM₁ hM₂
  have hTF := D.amalg_torsionFree hTFP hTFQ hM₁ hM₂
  apply csa_of_family
  intro a ha
  by_cases hfix : ∃ x : D.V, D.ρ a x = x
  · -- Elliptic case: check whether a fixes an edge or a unique vertex
    by_cases hedge : ∃ k : D.Grp, D.ρ a (D.ρ k D.u₀) = D.ρ k D.u₀ ∧ D.ρ a (D.ρ k D.v₀) = D.ρ k D.v₀
    · -- Case 1: a fixes edge (ρ k u₀, ρ k v₀)
      rcases hedge with ⟨k, hku, hkv⟩
      let a' : D.Grp := k⁻¹ * a * k
      have ha'u : D.ρ a' D.u₀ = D.u₀ := by
        apply (D.ρ k).injective
        have : D.ρ k (D.ρ a' D.u₀) = D.ρ a (D.ρ k D.u₀) := by simp [a', map_mul]
        rw [this, hku]
      have ha'v : D.ρ a' D.v₀ = D.v₀ := by
        apply (D.ρ k).injective
        have : D.ρ k (D.ρ a' D.v₀) = D.ρ a (D.ρ k D.v₀) := by simp [a', map_mul]
        rw [this, hkv]
      rcases (D.rho_edge_stab_iff a').mp ⟨ha'u, ha'v⟩ with ⟨c, hc⟩
      have hpc_ne : D.i₁ c ≠ 1 := by
        intro h1; apply ha
        have ha'1 : a' = 1 := by rw [← hc]; simp [inC, h1]
        calc a = k * a' * k⁻¹ := by dsimp [a']; group
        _ = 1 := by rw [ha'1]; group
      rcases exists_malnormal_abelian_of_csa hCSAP hpc_ne with ⟨MP, hMPa, hMPab, hMPmal, _⟩
      -- Every element of MP lies in i₁.range because i₁.range is malnormal in P
      have hMP_sub : MP ≤ D.i₁.range := by
        intro p hp
        by_contra hpnot
        have hcomm : p * D.i₁ c * p⁻¹ = D.i₁ c := by
          rw [hMPab p hp (D.i₁ c) hMPa]; group
        exact hpc_ne (hM₁ p hpnot (D.i₁ c) ⟨c, rfl⟩ (by rw [hcomm]; exact ⟨c, rfl⟩))
      let M₀ : Subgroup D.Grp := MP.map D.inP
      have hM₀_mal : Malnormal M₀ := by
        intro g hg m hm hgm
        by_contra hmne
        rcases hm with ⟨p₁, hp₁, rfl⟩
        rcases hgm with ⟨p₂, hp₂, hp₂eq⟩
        rcases hMP_sub hp₁ with ⟨c₁, rfl⟩
        rcases hMP_sub hp₂ with ⟨c₂, rfl⟩
        have hm_fix_u : D.ρ (D.inP (D.i₁ c₁)) D.u₀ = D.u₀ :=
          (D.rho_edge_stab_iff (D.inC c₁)).mpr ⟨c₁, rfl⟩ |>.1
        have hm_fix_v : D.ρ (D.inP (D.i₁ c₁)) D.v₀ = D.v₀ :=
          (D.rho_edge_stab_iff (D.inC c₁)).mpr ⟨c₁, rfl⟩ |>.2
        have hgm_fix_u : D.ρ (g * D.inP (D.i₁ c₁) * g⁻¹) D.u₀ = D.u₀ := by
          rw [← hp₂eq]; exact ((D.rho_edge_stab_iff (D.inC c₂)).mpr ⟨c₂, rfl⟩).1
        have hgm_fix_v : D.ρ (g * D.inP (D.i₁ c₁) * g⁻¹) D.v₀ = D.v₀ := by
          rw [← hp₂eq]; exact ((D.rho_edge_stab_iff (D.inC c₂)).mpr ⟨c₂, rfl⟩).2
        have hgm_fix_gu : D.ρ (g * D.inP (D.i₁ c₁) * g⁻¹) (D.ρ g D.u₀) = D.ρ g D.u₀ := by
          have : D.ρ (g * D.inP (D.i₁ c₁) * g⁻¹) (D.ρ g D.u₀) = D.ρ g (D.ρ (D.inP (D.i₁ c₁)) D.u₀) := by
            simp [map_mul]
          rw [this, hm_fix_u]
        have hgm_fix_gv : D.ρ (g * D.inP (D.i₁ c₁) * g⁻¹) (D.ρ g D.v₀) = D.ρ g D.v₀ := by
          have : D.ρ (g * D.inP (D.i₁ c₁) * g⁻¹) (D.ρ g D.v₀) = D.ρ g (D.ρ (D.inP (D.i₁ c₁)) D.v₀) := by
            simp [map_mul]
          rw [this, hm_fix_v]
        have hgm_ne : g * D.inP (D.i₁ c₁) * g⁻¹ ≠ 1 := by
          intro h1; apply hmne
          calc D.inP (D.i₁ c₁) = g⁻¹ * (g * D.inP (D.i₁ c₁) * g⁻¹) * g := by group
          _ = 1 := by rw [h1]; group
        have hgu : D.ρ g D.u₀ = D.u₀ := by
          rcases hA.adj_or_eq_of_fix hgm_ne hgm_fix_gu hgm_fix_u with heq | hadj
          · exact heq
          · exfalso
            rcases hA.bipartite with ⟨col, hcol, hpres⟩
            exact hcol _ _ hadj (hpres g D.u₀)
        rcases (D.rho_u₀_eq_u₀_iff g).mp hgu with ⟨pg, rfl⟩
        have hpg_not : pg ∉ MP := fun hmem => hg ⟨pg, hmem, rfl⟩
        have hconj_in : pg * D.i₁ c₁ * pg⁻¹ ∈ MP := by
          have : pg * D.i₁ c₁ * pg⁻¹ = D.i₁ c₂ := by
            apply D.inP_injective
            simpa [map_mul] using hp₂eq.symm
          rw [this]; exact hp₂
        have hc₁1 : D.i₁ c₁ = 1 := hMPmal pg hpg_not (D.i₁ c₁) hp₁ hconj_in
        exact hmne (by rw [hc₁1, map_one])
      let M : Subgroup D.Grp := M₀.map (MulAut.conj k).toMonoidHom
      refine ⟨M, ?_, ?_, malnormal_conj hM₀_mal k⟩
      · refine ⟨a', ⟨D.i₁ c, hMPa, hc⟩, ?_⟩
        simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply, a']
        group
      · rintro _ ⟨_, ⟨p₁, hp₁, rfl⟩, rfl⟩ _ ⟨_, ⟨p₂, hp₂, rfl⟩, rfl⟩
        simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply]
        have hcomm : D.inP p₁ * D.inP p₂ = D.inP p₂ * D.inP p₁ := by
          rw [← map_mul, ← map_mul, hMPab p₁ hp₁ p₂ hp₂]
        calc
          k * D.inP p₁ * k⁻¹ * (k * D.inP p₂ * k⁻¹) = k * (D.inP p₁ * D.inP p₂) * k⁻¹ := by group
          _ = k * (D.inP p₂ * D.inP p₁) * k⁻¹ := by rw [hcomm]
          _ = k * D.inP p₂ * k⁻¹ * (k * D.inP p₁ * k⁻¹) := by group
    · -- Case 2: a fixes a vertex x and NO edge of T
      rcases hfix with ⟨x, hx⟩
      cases x with
      | inl a₀ =>
          refine Quotient.inductionOn' a₀ (fun k hx => ?_) hx
          let a' : D.Grp := k⁻¹ * a * k
          have hku : D.ρ k D.u₀ = Sum.inl (QuotientGroup.mk k) := D.rho_u₀_eq k
          have ha'u : D.ρ a' D.u₀ = D.u₀ := by
            apply (D.ρ k).injective
            have : D.ρ k (D.ρ a' D.u₀) = D.ρ a (D.ρ k D.u₀) := by simp [a', map_mul]
            rw [this, hku, hx]
          rcases (D.rho_u₀_eq_u₀_iff a').mp ha'u with ⟨p₀, hp₀⟩
          have hp₀_ne : p₀ ≠ 1 := by
            intro h1; apply ha
            rw [h1, map_one] at hp₀
            calc a = k * a' * k⁻¹ := by dsimp [a']; group
            _ = 1 := by rw [← hp₀]; group
          rcases exists_malnormal_abelian_of_csa hCSAP hp₀_ne with ⟨MP, hMPa, hMPab, hMPmal, _⟩
          -- No nontrivial element of MP fixes any edge incident to u₀
          have hMP_unique : ∀ p ∈ MP, p ≠ 1 → ∀ y : D.V, D.ρ (D.inP p) y = y → y = D.u₀ := by
            intro p hp hpne y hy
            have hpu : D.ρ (D.inP p) D.u₀ = D.u₀ := (D.rho_u₀_eq_u₀_iff _).mpr ⟨p, rfl⟩
            rcases hA.adj_or_eq_of_fix (fun h1 => hpne (D.inP_injective (by simpa using h1))) hy hpu with
              heq | hadj
            · exact heq
            · exfalso
              rcases hadj with ⟨h, ⟨hhy, hhu⟩ | ⟨hhu, hhy⟩⟩
              · have := hhu
                simp [ρ, u₀, v₀] at this
              · rcases (D.rho_u₀_eq_u₀_iff h).mp hhu with ⟨ph, hph⟩
                have hconj_v : D.ρ (h⁻¹ * D.inP p * h) D.v₀ = D.v₀ := by
                  apply (D.ρ h).injective
                  have : D.ρ h (D.ρ (h⁻¹ * D.inP p * h) D.v₀) = D.ρ (D.inP p) (D.ρ h D.v₀) := by
                    simp [map_mul]
                  rw [this, hhy, hy]
                have hconj_u : D.ρ (h⁻¹ * D.inP p * h) D.u₀ = D.u₀ := by
                  rw [D.rho_u₀_eq_u₀_iff, ← hph]
                  exact ⟨ph⁻¹ * p * ph, by simp [map_mul]⟩
                rcases (D.rho_edge_stab_iff _).mp ⟨hconj_u, hconj_v⟩ with ⟨c, hc⟩
                have hpc : ph⁻¹ * p * ph = D.i₁ c := by
                  apply D.inP_injective
                  have h1 : D.inP (ph⁻¹ * p * ph) = h⁻¹ * D.inP p * h := by
                    rw [← hph]; simp [map_mul]
                  exact h1.trans hc.symm
                -- Since p₀ commutes with p, ph⁻¹ * p₀ * ph commutes with D.i₁ c ≠ 1, so lies in i₁.range
                have hph_p₀ : ph⁻¹ * p₀ * ph ∈ D.i₁.range := by
                  by_contra hnot
                  have hcomm : (ph⁻¹ * p₀ * ph) * D.i₁ c * (ph⁻¹ * p₀ * ph)⁻¹ = D.i₁ c := by
                    rw [← hpc]
                    have hc0 : p₀ * p = p * p₀ := hMPab p₀ hMPa p hp
                    calc
                      (ph⁻¹ * p₀ * ph) * (ph⁻¹ * p * ph) * (ph⁻¹ * p₀ * ph)⁻¹
                          = ph⁻¹ * (p₀ * p) * p₀⁻¹ * ph := by group
                      _ = ph⁻¹ * (p * p₀) * p₀⁻¹ * ph := by rw [hc0]
                      _ = ph⁻¹ * p * ph := by group
                  have hc1 : D.i₁ c = 1 := hM₁ _ hnot (D.i₁ c) ⟨c, rfl⟩ (by rw [hcomm]; exact ⟨c, rfl⟩)
                  rw [hc1] at hpc
                  apply hpne
                  calc p = ph * (ph⁻¹ * p * ph) * ph⁻¹ := by group
                  _ = 1 := by rw [hpc]; group
                rcases hph_p₀ with ⟨c₀, hc₀⟩
                -- Then a fixes the edge (ρ (k * h) u₀, ρ (k * h) v₀), contradicting hedge!
                apply hedge
                refine ⟨k * h, ?_, ?_⟩
                · have : D.ρ (k * h) D.u₀ = D.ρ k D.u₀ := by rw [map_mul]; exact congrArg (D.ρ k) hhu
                  rw [this, hku]
                  exact hx
                · have hkh : (k * h)⁻¹ * a * (k * h) = D.inC c₀ := by
                    calc
                      (k * h)⁻¹ * a * (k * h) = h⁻¹ * a' * h := by simp [a', mul_assoc]
                      _ = D.inP (ph⁻¹ * p₀ * ph) := by rw [← hph, ← hp₀]; simp [map_mul]
                      _ = D.inC c₀ := by rw [← hc₀]; rfl
                  apply (D.ρ (k * h)⁻¹).injective
                  have h1 : D.ρ (k * h)⁻¹ (D.ρ a (D.ρ (k * h) D.v₀)) = D.ρ ((k * h)⁻¹ * a * (k * h)) D.v₀ := by
                    simp [map_mul]
                  have h2 : D.ρ (k * h)⁻¹ (D.ρ (k * h) D.v₀) = D.v₀ := by simp
                  rw [h1, h2, hkh]
                  exact ((D.rho_edge_stab_iff (D.inC c₀)).mpr ⟨c₀, rfl⟩).2
          let M₀ : Subgroup D.Grp := MP.map D.inP
          have hM₀_mal : Malnormal M₀ := by
            intro g hg m hm hgm
            by_contra hmne
            rcases hm with ⟨p₁, hp₁, rfl⟩
            rcases hgm with ⟨p₂, hp₂, hp₂eq⟩
            have hp₂ne : p₂ ≠ 1 := by
              intro h1; apply hmne
              rw [h1, map_one] at hp₂eq
              calc D.inP p₁ = g⁻¹ * (g * D.inP p₁ * g⁻¹) * g := by group
              _ = 1 := by rw [← hp₂eq]; group
            have hgu : D.ρ g D.u₀ = D.u₀ := by
              apply hMP_unique p₂ hp₂ hp₂ne (D.ρ g D.u₀)
              rw [hp₂eq]
              have h1 : D.ρ (g * D.inP p₁ * g⁻¹) (D.ρ g D.u₀) = D.ρ g (D.ρ (D.inP p₁) D.u₀) := by
                simp [map_mul]
              rw [h1, (D.rho_u₀_eq_u₀_iff (D.inP p₁)).mpr ⟨p₁, rfl⟩]
            rcases (D.rho_u₀_eq_u₀_iff g).mp hgu with ⟨pg, rfl⟩
            have hpg_not : pg ∉ MP := fun hmem => hg ⟨pg, hmem, rfl⟩
            have hconj_in : pg * p₁ * pg⁻¹ ∈ MP := by
              have : pg * p₁ * pg⁻¹ = p₂ := by
                apply D.inP_injective; simpa [map_mul] using hp₂eq.symm
              rw [this]; exact hp₂
            exact hmne (by rw [hMPmal pg hpg_not p₁ hp₁ hconj_in, map_one])
          let M : Subgroup D.Grp := M₀.map (MulAut.conj k).toMonoidHom
          refine ⟨M, ?_, ?_, malnormal_conj hM₀_mal k⟩
          · refine ⟨a', ⟨p₀, hMPa, hp₀⟩, ?_⟩
            simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply, a']
            group
          · rintro _ ⟨_, ⟨p₁, hp₁, rfl⟩, rfl⟩ _ ⟨_, ⟨p₂, hp₂, rfl⟩, rfl⟩
            simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply]
            have hcomm : D.inP p₁ * D.inP p₂ = D.inP p₂ * D.inP p₁ := by
              rw [← map_mul, ← map_mul, hMPab p₁ hp₁ p₂ hp₂]
            calc
              k * D.inP p₁ * k⁻¹ * (k * D.inP p₂ * k⁻¹) = k * (D.inP p₁ * D.inP p₂) * k⁻¹ := by group
              _ = k * (D.inP p₂ * D.inP p₁) * k⁻¹ := by rw [hcomm]
              _ = k * D.inP p₂ * k⁻¹ * (k * D.inP p₁ * k⁻¹) := by group
      | inr b₀ =>
          refine Quotient.inductionOn' b₀ (fun k hx => ?_) hx
          let a' : D.Grp := k⁻¹ * a * k
          have hkv : D.ρ k D.v₀ = Sum.inr (QuotientGroup.mk k) := D.rho_v₀_eq k
          have ha'v : D.ρ a' D.v₀ = D.v₀ := by
            apply (D.ρ k).injective
            have : D.ρ k (D.ρ a' D.v₀) = D.ρ a (D.ρ k D.v₀) := by simp [a', map_mul]
            rw [this, hkv, hx]
          rcases (D.rho_v₀_eq_v₀_iff a').mp ha'v with ⟨q₀, hq₀⟩
          have hq₀_ne : q₀ ≠ 1 := by
            intro h1; apply ha
            rw [h1, map_one] at hq₀
            calc a = k * a' * k⁻¹ := by dsimp [a']; group
            _ = 1 := by rw [← hq₀]; group
          rcases exists_malnormal_abelian_of_csa hCSAQ hq₀_ne with ⟨MQ, hMQa, hMQab, hMQmal, _⟩
          have hMQ_unique : ∀ q ∈ MQ, q ≠ 1 → ∀ y : D.V, D.ρ (D.inQ q) y = y → y = D.v₀ := by
            intro q hq hqne y hy
            have hqv : D.ρ (D.inQ q) D.v₀ = D.v₀ := (D.rho_v₀_eq_v₀_iff _).mpr ⟨q, rfl⟩
            rcases hA.adj_or_eq_of_fix (fun h1 => hqne (D.inQ_injective (by simpa using h1))) hy hqv with
              heq | hadj
            · exact heq
            · exfalso
              rcases hadj with ⟨h, ⟨hhy, hhv⟩ | ⟨hhv, hhy⟩⟩
              · rcases (D.rho_v₀_eq_v₀_iff h).mp hhv with ⟨qh, hqh⟩
                have hconj_u : D.ρ (h⁻¹ * D.inQ q * h) D.u₀ = D.u₀ := by
                  apply (D.ρ h).injective
                  have : D.ρ h (D.ρ (h⁻¹ * D.inQ q * h) D.u₀) = D.ρ (D.inQ q) (D.ρ h D.u₀) := by
                    simp [map_mul]
                  rw [this, hhy, hy]
                have hconj_v : D.ρ (h⁻¹ * D.inQ q * h) D.v₀ = D.v₀ := by
                  rw [D.rho_v₀_eq_v₀_iff, ← hqh]
                  exact ⟨qh⁻¹ * q * qh, by simp [map_mul]⟩
                rcases (D.rho_edge_stab_iff _).mp ⟨hconj_u, hconj_v⟩ with ⟨c, hc⟩
                have hqc : qh⁻¹ * q * qh = D.i₂ c := by
                  apply D.inQ_injective
                  have h1 : D.inQ (qh⁻¹ * q * qh) = h⁻¹ * D.inQ q * h := by
                    rw [← hqh]; simp [map_mul]
                  exact h1.trans (hc.symm.trans (D.inC_eq_inQ_i₂ c))
                have hqh_q₀ : qh⁻¹ * q₀ * qh ∈ D.i₂.range := by
                  by_contra hnot
                  have hcomm : (qh⁻¹ * q₀ * qh) * D.i₂ c * (qh⁻¹ * q₀ * qh)⁻¹ = D.i₂ c := by
                    rw [← hqc]
                    have hc0 : q₀ * q = q * q₀ := hMQab q₀ hMQa q hq
                    calc
                      (qh⁻¹ * q₀ * qh) * (qh⁻¹ * q * qh) * (qh⁻¹ * q₀ * qh)⁻¹
                          = qh⁻¹ * (q₀ * q) * q₀⁻¹ * qh := by group
                      _ = qh⁻¹ * (q * q₀) * q₀⁻¹ * qh := by rw [hc0]
                      _ = qh⁻¹ * q * qh := by group
                  have hc1 : D.i₂ c = 1 := hM₂ _ hnot (D.i₂ c) ⟨c, rfl⟩ (by rw [hcomm]; exact ⟨c, rfl⟩)
                  rw [hc1] at hqc
                  apply hqne
                  calc q = qh * (qh⁻¹ * q * qh) * qh⁻¹ := by group
                  _ = 1 := by rw [hqc]; group
                rcases hqh_q₀ with ⟨c₀, hc₀⟩
                apply hedge
                refine ⟨k * h, ?_, ?_⟩
                · have hkh : (k * h)⁻¹ * a * (k * h) = D.inC c₀ := by
                    calc
                      (k * h)⁻¹ * a * (k * h) = h⁻¹ * a' * h := by simp [a', mul_assoc]
                      _ = D.inQ (qh⁻¹ * q₀ * qh) := by rw [← hqh, ← hq₀]; simp [map_mul]
                      _ = D.inC c₀ := by rw [← hc₀, D.inC_eq_inQ_i₂]
                  apply (D.ρ (k * h)⁻¹).injective
                  have h1 : D.ρ (k * h)⁻¹ (D.ρ a (D.ρ (k * h) D.u₀)) = D.ρ ((k * h)⁻¹ * a * (k * h)) D.u₀ := by
                    simp [map_mul]
                  have h2 : D.ρ (k * h)⁻¹ (D.ρ (k * h) D.u₀) = D.u₀ := by simp
                  rw [h1, h2, hkh]
                  exact ((D.rho_edge_stab_iff (D.inC c₀)).mpr ⟨c₀, rfl⟩).1
                · have : D.ρ (k * h) D.v₀ = D.ρ k D.v₀ := by rw [map_mul]; exact congrArg (D.ρ k) hhv
                  rw [this, hkv]
                  exact hx
              · have := hhv
                simp [ρ, u₀, v₀] at this
          let M₀ : Subgroup D.Grp := MQ.map D.inQ
          have hM₀_mal : Malnormal M₀ := by
            intro g hg m hm hgm
            by_contra hmne
            rcases hm with ⟨q₁, hq₁, rfl⟩
            rcases hgm with ⟨q₂, hq₂, hq₂eq⟩
            have hq₂ne : q₂ ≠ 1 := by
              intro h1; apply hmne
              rw [h1, map_one] at hq₂eq
              calc D.inQ q₁ = g⁻¹ * (g * D.inQ q₁ * g⁻¹) * g := by group
              _ = 1 := by rw [← hq₂eq]; group
            have hgv : D.ρ g D.v₀ = D.v₀ := by
              apply hMQ_unique q₂ hq₂ hq₂ne (D.ρ g D.v₀)
              rw [hq₂eq]
              have h1 : D.ρ (g * D.inQ q₁ * g⁻¹) (D.ρ g D.v₀) = D.ρ g (D.ρ (D.inQ q₁) D.v₀) := by
                simp [map_mul]
              rw [h1, (D.rho_v₀_eq_v₀_iff (D.inQ q₁)).mpr ⟨q₁, rfl⟩]
            rcases (D.rho_v₀_eq_v₀_iff g).mp hgv with ⟨qg, rfl⟩
            have hqg_not : qg ∉ MQ := fun hmem => hg ⟨qg, hmem, rfl⟩
            have hconj_in : qg * q₁ * qg⁻¹ ∈ MQ := by
              have : qg * q₁ * qg⁻¹ = q₂ := by
                apply D.inQ_injective; simpa [map_mul] using hq₂eq.symm
              rw [this]; exact hq₂
            exact hmne (by rw [hMQmal qg hqg_not q₁ hq₁ hconj_in, map_one])
          let M : Subgroup D.Grp := M₀.map (MulAut.conj k).toMonoidHom
          refine ⟨M, ?_, ?_, malnormal_conj hM₀_mal k⟩
          · refine ⟨a', ⟨q₀, hMQa, hq₀⟩, ?_⟩
            simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply, a']
            group
          · rintro _ ⟨_, ⟨q₁, hq₁, rfl⟩, rfl⟩ _ ⟨_, ⟨q₂, hq₂, rfl⟩, rfl⟩
            simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply]
            have hcomm : D.inQ q₁ * D.inQ q₂ = D.inQ q₂ * D.inQ q₁ := by
              rw [← map_mul, ← map_mul, hMQab q₁ hq₁ q₂ hq₂]
            calc
              k * D.inQ q₁ * k⁻¹ * (k * D.inQ q₂ * k⁻¹) = k * (D.inQ q₁ * D.inQ q₂) * k⁻¹ := by group
              _ = k * (D.inQ q₂ * D.inQ q₁) * k⁻¹ := by rw [hcomm]
              _ = k * D.inQ q₂ * k⁻¹ * (k * D.inQ q₁ * k⁻¹) := by group
  · -- Hyperbolic case: a fixes no vertex of T
    push Not at hfix
    exact hA.hyperbolic_stab_abelian_malnormal hTF hfix

lemma malnormal_inP_of_disjoint_conj (hM₁ : Malnormal D.i₁.range) (hM₂ : Malnormal D.i₂.range)
    {A : Subgroup D.P} (hMA : Malnormal A)
    (hdisj : ∀ p : D.P, ∀ a ∈ A, a ≠ 1 → p * a * p⁻¹ ∉ D.i₁.range) :
    Malnormal (A.map D.inP) := by
  have hA := D.bstree_goodTreeAction hM₁ hM₂
  intro g hg m hm hgm
  by_contra hmne
  rcases hm with ⟨a₁, ha₁, rfl⟩
  rcases hgm with ⟨a₂, ha₂, ha₂eq⟩
  have ha₂ne : a₂ ≠ 1 := by
    intro h1; apply hmne
    rw [h1, map_one] at ha₂eq
    calc D.inP a₁ = g⁻¹ * (g * D.inP a₁ * g⁻¹) * g := by group
    _ = 1 := by rw [← ha₂eq]; group
  have hfix_gu : D.ρ (D.inP a₂) (D.ρ g D.u₀) = D.ρ g D.u₀ := by
    rw [ha₂eq]
    have h1 : D.ρ (g * D.inP a₁ * g⁻¹) (D.ρ g D.u₀) = D.ρ g (D.ρ (D.inP a₁) D.u₀) := by
      simp [map_mul]
    rw [h1, (D.rho_u₀_eq_u₀_iff (D.inP a₁)).mpr ⟨a₁, rfl⟩]
  have hfix_u : D.ρ (D.inP a₂) D.u₀ = D.u₀ := (D.rho_u₀_eq_u₀_iff (D.inP a₂)).mpr ⟨a₂, rfl⟩
  have hgu : D.ρ g D.u₀ = D.u₀ := by
    rcases hA.adj_or_eq_of_fix (fun h1 => ha₂ne (D.inP_injective (by simpa using h1))) hfix_gu hfix_u with
      heq | hadj
    · exact heq
    · exfalso
      rcases hadj with ⟨h, ⟨hhy, hhu⟩ | ⟨hhu, hhy⟩⟩
      · simp [ρ, u₀, v₀] at hhu
      · rcases (D.rho_u₀_eq_u₀_iff h).mp hhu with ⟨ph, hph⟩
        have hconj_v : D.ρ (h⁻¹ * D.inP a₂ * h) D.v₀ = D.v₀ := by
          apply (D.ρ h).injective
          have : D.ρ h (D.ρ (h⁻¹ * D.inP a₂ * h) D.v₀) = D.ρ (D.inP a₂) (D.ρ h D.v₀) := by
            simp [map_mul]
          rw [this, hhy, hfix_gu]
        have hconj_u : D.ρ (h⁻¹ * D.inP a₂ * h) D.u₀ = D.u₀ := by
          rw [D.rho_u₀_eq_u₀_iff, ← hph]
          exact ⟨ph⁻¹ * a₂ * ph, by simp [map_mul]⟩
        rcases (D.rho_edge_stab_iff _).mp ⟨hconj_u, hconj_v⟩ with ⟨c, hc⟩
        have hpc : ph⁻¹ * a₂ * ph = D.i₁ c := by
          apply D.inP_injective
          have h1 : D.inP (ph⁻¹ * a₂ * ph) = h⁻¹ * D.inP a₂ * h := by
            rw [← hph]; simp [map_mul]
          exact h1.trans hc.symm
        exact hdisj ph⁻¹ a₂ ha₂ ha₂ne ⟨c, by simpa [inv_inv] using hpc.symm⟩
  rcases (D.rho_u₀_eq_u₀_iff g).mp hgu with ⟨pg, rfl⟩
  have hpg_not : pg ∉ A := fun hmem => hg ⟨pg, hmem, rfl⟩
  have hconj_in : pg * a₁ * pg⁻¹ ∈ A := by
    have : pg * a₁ * pg⁻¹ = a₂ := by
      apply D.inP_injective; simpa [map_mul] using ha₂eq.symm
    rw [this]; exact ha₂
  exact hmne (by rw [hMA pg hpg_not a₁ ha₁ hconj_in, map_one])

end AmalgData

/-! ### Section 4: Free Products and Malnormal Countably Generated Free Subgroups -/

section FreeProdAndSubgroups

instance instGroupPUnit : Group PUnit where
  mul _ _ := PUnit.unit
  one := PUnit.unit
  inv _ := PUnit.unit
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul_cancel _ := rfl

abbrev freeProdData (P Q : Type) [Group P] [Group Q] : AmalgData where
  P := P
  Q := Q
  C := PUnit
  instP := inferInstance
  instQ := inferInstance
  instC := instGroupPUnit
  i₁ := 1
  i₂ := 1
  hi₁ := fun _ _ _ => Subsingleton.elim _ _
  hi₂ := fun _ _ _ => Subsingleton.elim _ _

lemma freeProd_malnormal_i₁ (P Q : Type) [Group P] [Group Q] :
    Malnormal (freeProdData P Q).i₁.range := by
  intro g _ h hh _
  rcases hh with ⟨c, rfl⟩
  rfl

lemma freeProd_malnormal_i₂ (P Q : Type) [Group P] [Group Q] :
    Malnormal (freeProdData P Q).i₂.range := by
  intro g _ h hh _
  rcases hh with ⟨c, rfl⟩
  rfl

lemma freeProd_repP (P Q : Type) [Group P] [Group Q] (p : P) :
    (freeProdData P Q).repP p = p := by
  have h := (freeProdData P Q).i₁_cP_mul_repP p
  simpa [freeProdData] using h

lemma freeProd_repQ (P Q : Type) [Group P] [Group Q] (q : Q) :
    (freeProdData P Q).repQ q = q := by
  have h := (freeProdData P Q).i₂_cQ_mul_repQ q
  simpa [freeProdData] using h

lemma evalTail_ne_one (D : AmalgData) (tl : List (Sum D.P D.Q))
    (hval : D.validTail tl) (hne : tl ≠ []) : D.evalTail tl ≠ 1 := by
  intro h1
  have hnf := congrArg (fun g => (D.nf g).tail) h1
  have h2 : D.nf (D.evalTail tl) = ⟨1, tl, hval⟩ := by
    simpa [AmalgData.evalNF] using D.nf_evalNF ⟨1, tl, hval⟩
  have h3 : D.nf (1 : D.Grp) = D.oneNF := rfl
  rw [h2, h3] at hnf
  exact hne hnf

lemma freeProd_inC_eq_one (P Q : Type) [Group P] [Group Q] (g : (freeProdData P Q).Grp)
    (hg : g ∈ (freeProdData P Q).inC.range) : g = 1 := by
  rcases hg with ⟨c, rfl⟩
  exact map_one _

/-! #### The Free Group F₂ = ℤ * ℤ and Junction Words -/

abbrev F2Data : AmalgData := freeProdData (Multiplicative ℤ) (Multiplicative ℤ)
abbrev F2 : Type := F2Data.Grp

lemma torsionFree_F2 : TorsionFree F2 :=
  F2Data.amalg_torsionFree torsionFree_zmul torsionFree_zmul
    (freeProd_malnormal_i₁ _ _) (freeProd_malnormal_i₂ _ _)

lemma csa_F2 : csa F2 :=
  F2Data.amalg_csa torsionFree_zmul torsionFree_zmul csa_zmul csa_zmul
    (freeProd_malnormal_i₁ _ _) (freeProd_malnormal_i₂ _ _)

noncomputable def xGen : F2 := F2Data.inP (Multiplicative.ofAdd (1 : ℤ))
noncomputable def yGen : F2 := F2Data.inQ (Multiplicative.ofAdd (1 : ℤ))

lemma xGen_zpow (k : ℤ) : xGen ^ k = F2Data.inP (Multiplicative.ofAdd k) := by
  have h1 : (Multiplicative.ofAdd (1 : ℤ)) ^ k = Multiplicative.ofAdd k := by
    apply Multiplicative.toAdd.injective
    simp
  calc
    xGen ^ k = F2Data.inP ((Multiplicative.ofAdd (1 : ℤ)) ^ k) := (map_zpow F2Data.inP _ k).symm
    _ = F2Data.inP (Multiplicative.ofAdd k) := congrArg F2Data.inP h1

lemma yGen_zpow (k : ℤ) : yGen ^ k = F2Data.inQ (Multiplicative.ofAdd k) := by
  have h1 : (Multiplicative.ofAdd (1 : ℤ)) ^ k = Multiplicative.ofAdd k := by
    apply Multiplicative.toAdd.injective
    simp
  calc
    yGen ^ k = F2Data.inQ ((Multiplicative.ofAdd (1 : ℤ)) ^ k) := (map_zpow F2Data.inQ _ k).symm
    _ = F2Data.inQ (Multiplicative.ofAdd k) := congrArg F2Data.inQ h1

lemma ofAdd_ne_one {k : ℤ} (hk : k ≠ 0) : Multiplicative.ofAdd k ≠ (1 : Multiplicative ℤ) := by
  intro h
  have := congrArg Multiplicative.toAdd h
  simp at this
  exact hk this

lemma f2_word2_pq_ne_one {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    F2Data.inP (Multiplicative.ofAdd a) * F2Data.inQ (Multiplicative.ofAdd b) ≠ 1 := by
  have hval : F2Data.validTail [Sum.inl (Multiplicative.ofAdd a), Sum.inr (Multiplicative.ofAdd b)] :=
    ⟨freeProd_repP _ _ _, ofAdd_ne_one ha, trivial, freeProd_repQ _ _ _, ofAdd_ne_one hb, trivial, trivial⟩
  have hne := evalTail_ne_one F2Data _ hval (by simp)
  simpa [AmalgData.evalTail] using hne

lemma f2_word3_pqp_ne_one {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    F2Data.inP (Multiplicative.ofAdd a) * F2Data.inQ (Multiplicative.ofAdd b) *
      F2Data.inP (Multiplicative.ofAdd c) ≠ 1 := by
  have hval : F2Data.validTail [Sum.inl (Multiplicative.ofAdd a),
      Sum.inr (Multiplicative.ofAdd b), Sum.inl (Multiplicative.ofAdd c)] :=
    ⟨freeProd_repP _ _ _, ofAdd_ne_one ha, trivial,
     freeProd_repQ _ _ _, ofAdd_ne_one hb, trivial,
     freeProd_repP _ _ _, ofAdd_ne_one hc, trivial, trivial⟩
  have hne := evalTail_ne_one F2Data _ hval (by simp)
  simpa [AmalgData.evalTail, mul_assoc] using hne

lemma f2_word3_qpq_ne_one {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    F2Data.inQ (Multiplicative.ofAdd a) * F2Data.inP (Multiplicative.ofAdd b) *
      F2Data.inQ (Multiplicative.ofAdd c) ≠ 1 := by
  have hval : F2Data.validTail [Sum.inr (Multiplicative.ofAdd a),
      Sum.inl (Multiplicative.ofAdd b), Sum.inr (Multiplicative.ofAdd c)] :=
    ⟨freeProd_repQ _ _ _, ofAdd_ne_one ha, trivial,
     freeProd_repP _ _ _, ofAdd_ne_one hb, trivial,
     freeProd_repQ _ _ _, ofAdd_ne_one hc, trivial, trivial⟩
  have hne := evalTail_ne_one F2Data _ hval (by simp)
  simpa [AmalgData.evalTail, mul_assoc] using hne

lemma f2_word4_pqpq_ne_one {a b c d : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    F2Data.inP (Multiplicative.ofAdd a) * F2Data.inQ (Multiplicative.ofAdd b) *
      F2Data.inP (Multiplicative.ofAdd c) * F2Data.inQ (Multiplicative.ofAdd d) ≠ 1 := by
  have hval : F2Data.validTail [Sum.inl (Multiplicative.ofAdd a),
      Sum.inr (Multiplicative.ofAdd b), Sum.inl (Multiplicative.ofAdd c),
      Sum.inr (Multiplicative.ofAdd d)] :=
    ⟨freeProd_repP _ _ _, ofAdd_ne_one ha, trivial,
     freeProd_repQ _ _ _, ofAdd_ne_one hb, trivial,
     freeProd_repP _ _ _, ofAdd_ne_one hc, trivial,
     freeProd_repQ _ _ _, ofAdd_ne_one hd, trivial, trivial⟩
  have hne := evalTail_ne_one F2Data _ hval (by simp)
  simpa [AmalgData.evalTail, mul_assoc] using hne

lemma f2_word4_qpqp_ne_one {a b c d : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    F2Data.inQ (Multiplicative.ofAdd a) * F2Data.inP (Multiplicative.ofAdd b) *
      F2Data.inQ (Multiplicative.ofAdd c) * F2Data.inP (Multiplicative.ofAdd d) ≠ 1 := by
  have hval : F2Data.validTail [Sum.inr (Multiplicative.ofAdd a),
      Sum.inl (Multiplicative.ofAdd b), Sum.inr (Multiplicative.ofAdd c),
      Sum.inl (Multiplicative.ofAdd d)] :=
    ⟨freeProd_repQ _ _ _, ofAdd_ne_one ha, trivial,
     freeProd_repP _ _ _, ofAdd_ne_one hb, trivial,
     freeProd_repQ _ _ _, ofAdd_ne_one hc, trivial,
     freeProd_repP _ _ _, ofAdd_ne_one hd, trivial, trivial⟩
  have hne := evalTail_ne_one F2Data _ hval (by simp)
  simpa [AmalgData.evalTail, mul_assoc] using hne

noncomputable def f2L (n : ℕ) : F2 := xGen ^ ((2 * (n + 1) : ℕ) : ℤ) * yGen
noncomputable def f2R (n : ℕ) : F2 := xGen * yGen ^ ((2 * (n + 1) : ℕ) : ℤ)

noncomputable def letterL (s : ℕ × Bool) : F2 := if s.2 then f2L s.1 else (f2R s.1)⁻¹
noncomputable def letterR (s : ℕ × Bool) : F2 := if s.2 then f2R s.1 else (f2L s.1)⁻¹

lemma f2L_ne_one (n : ℕ) : f2L n ≠ 1 := by
  unfold f2L
  rw [xGen_zpow, yGen]
  exact f2_word2_pq_ne_one (by omega) (by omega)

lemma f2R_ne_one (n : ℕ) : f2R n ≠ 1 := by
  unfold f2R
  rw [xGen, yGen_zpow]
  exact f2_word2_pq_ne_one (by omega) (by omega)

lemma letterL_ne_one (s : ℕ × Bool) : letterL s ≠ 1 := by
  unfold letterL
  split_ifs
  · exact f2L_ne_one s.1
  · exact inv_ne_one.mpr (f2R_ne_one s.1)

lemma letterR_ne_one (s : ℕ × Bool) : letterR s ≠ 1 := by
  unfold letterR
  split_ifs
  · exact f2R_ne_one s.1
  · exact inv_ne_one.mpr (f2L_ne_one s.1)

lemma letterR_mul_letterL_ne_one {s₁ s₂ : ℕ × Bool} (hred : s₁.1 = s₂.1 → s₁.2 = s₂.2) :
    letterR s₁ * letterL s₂ ≠ 1 := by
  rcases s₁ with ⟨i, b₁⟩
  rcases s₂ with ⟨j, b₂⟩
  cases b₁ <;> cases b₂
  · -- false, false: (f2L i)⁻¹ * (f2R j)⁻¹
    simp only [letterR, letterL, Bool.false_eq_true, ↓reduceIte, f2L, f2R, mul_inv_rev, ← zpow_neg]
    have hy1 : yGen⁻¹ = F2Data.inQ (Multiplicative.ofAdd (-1 : ℤ)) := by
      simpa using yGen_zpow (-1)
    have hx1 : xGen⁻¹ = F2Data.inP (Multiplicative.ofAdd (-1 : ℤ)) := by
      simpa using xGen_zpow (-1)
    rw [hy1, hx1, xGen_zpow, yGen_zpow]
    have hassoc : F2Data.inQ (Multiplicative.ofAdd (-1 : ℤ)) *
        F2Data.inP (Multiplicative.ofAdd (-((2 * (i + 1) : ℕ) : ℤ))) *
        (F2Data.inQ (Multiplicative.ofAdd (-((2 * (j + 1) : ℕ) : ℤ))) *
         F2Data.inP (Multiplicative.ofAdd (-1 : ℤ))) =
      F2Data.inQ (Multiplicative.ofAdd (-1 : ℤ)) *
        F2Data.inP (Multiplicative.ofAdd (-((2 * (i + 1) : ℕ) : ℤ))) *
        F2Data.inQ (Multiplicative.ofAdd (-((2 * (j + 1) : ℕ) : ℤ))) *
        F2Data.inP (Multiplicative.ofAdd (-1 : ℤ)) := by group
    rw [hassoc]
    exact f2_word4_qpqp_ne_one (by omega) (by omega) (by omega) (by omega)
  · -- false, true: (f2L i)⁻¹ * f2L j with i ≠ j
    have hij : i ≠ j := fun heq => by cases hred heq
    simp only [letterR, letterL, Bool.false_eq_true, ↓reduceIte, f2L, mul_inv_rev, ← zpow_neg]
    have hmul : yGen⁻¹ * xGen ^ (-((2 * (i + 1) : ℕ) : ℤ)) *
        (xGen ^ ((2 * (j + 1) : ℕ) : ℤ) * yGen) =
      yGen⁻¹ * xGen ^ (((2 * (j + 1) : ℕ) : ℤ) - ((2 * (i + 1) : ℕ) : ℤ)) * yGen := by
      have : -((2 * (i + 1) : ℕ) : ℤ) + ((2 * (j + 1) : ℕ) : ℤ) =
          ((2 * (j + 1) : ℕ) : ℤ) - ((2 * (i + 1) : ℕ) : ℤ) := by omega
      rw [← this, zpow_add]
      group
    rw [hmul]
    have hy1 : yGen⁻¹ = F2Data.inQ (Multiplicative.ofAdd (-1 : ℤ)) := by
      simpa using yGen_zpow (-1)
    rw [hy1, xGen_zpow, yGen]
    exact f2_word3_qpq_ne_one (by omega) (by omega) (by omega)
  · -- true, false: f2R i * (f2R j)⁻¹ with i ≠ j
    have hij : i ≠ j := fun heq => by cases hred heq
    simp only [letterR, letterL, Bool.false_eq_true, ↓reduceIte, f2R, mul_inv_rev, ← zpow_neg]
    have hmul : xGen * yGen ^ ((2 * (i + 1) : ℕ) : ℤ) *
        (yGen ^ (-((2 * (j + 1) : ℕ) : ℤ)) * xGen⁻¹) =
      xGen * yGen ^ (((2 * (i + 1) : ℕ) : ℤ) - ((2 * (j + 1) : ℕ) : ℤ)) * xGen⁻¹ := by
      have : ((2 * (i + 1) : ℕ) : ℤ) + -((2 * (j + 1) : ℕ) : ℤ) =
          ((2 * (i + 1) : ℕ) : ℤ) - ((2 * (j + 1) : ℕ) : ℤ) := by omega
      rw [← this, zpow_add]
      group
    rw [hmul]
    have hx1 : xGen⁻¹ = F2Data.inP (Multiplicative.ofAdd (-1 : ℤ)) := by
      simpa using xGen_zpow (-1)
    rw [hx1, xGen, yGen_zpow]
    exact f2_word3_pqp_ne_one (by omega) (by omega) (by omega)
  · -- true, true: f2R i * f2L j
    simp only [letterR, letterL, ↓reduceIte, f2R, f2L]
    rw [yGen_zpow, xGen_zpow, xGen, yGen]
    have hassoc : F2Data.inP (Multiplicative.ofAdd (1 : ℤ)) *
        F2Data.inQ (Multiplicative.ofAdd ((2 * (i + 1) : ℕ) : ℤ)) *
        (F2Data.inP (Multiplicative.ofAdd ((2 * (j + 1) : ℕ) : ℤ)) *
         F2Data.inQ (Multiplicative.ofAdd (1 : ℤ))) =
      F2Data.inP (Multiplicative.ofAdd (1 : ℤ)) *
        F2Data.inQ (Multiplicative.ofAdd ((2 * (i + 1) : ℕ) : ℤ)) *
        F2Data.inP (Multiplicative.ofAdd ((2 * (j + 1) : ℕ) : ℤ)) *
        F2Data.inQ (Multiplicative.ofAdd (1 : ℤ)) := by group
    rw [hassoc]
    exact f2_word4_pqpq_ne_one (by omega) (by omega) (by omega) (by omega)

lemma f2_fg_xy : Subgroup.closure ({xGen, yGen} : Set F2) = ⊤ := by
  apply eq_top_iff.mpr
  intro g _
  have hge : g = F2Data.evalNF (F2Data.nf g) := (F2Data.evalNF_nf g).symm
  rw [hge]
  have hIn : ∀ tl : List (Sum (Multiplicative ℤ) (Multiplicative ℤ)),
      F2Data.evalTail tl ∈ Subgroup.closure ({xGen, yGen} : Set F2) := by
    intro tl
    induction tl with
    | nil => exact one_mem _
    | cons hd rest ih =>
        cases hd with
        | inl p =>
            change F2Data.inP p * F2Data.evalTail rest ∈ _
            have hp : F2Data.inP p = xGen ^ (Multiplicative.toAdd p) := by
              rw [xGen_zpow]; rfl
            rw [hp]
            exact mul_mem (zpow_mem (Subgroup.subset_closure (by simp)) _) ih
        | inr q =>
            change F2Data.inQ q * F2Data.evalTail rest ∈ _
            have hq : F2Data.inQ q = yGen ^ (Multiplicative.toAdd q) := by
              rw [yGen_zpow]; rfl
            rw [hq]
            exact mul_mem (zpow_mem (Subgroup.subset_closure (by simp)) _) ih
  have hc1 : F2Data.inC (F2Data.nf g).c = 1 := map_one _
  rw [AmalgData.evalNF, hc1, one_mul]
  exact hIn _

/-! #### Malnormal Free Subgroup `FreeGroup ℕ →* (B * F₂)` -/

section MalnormalFreeInProd

variable {B : Type} [Group B] (b : ℕ → B)

abbrev ProdData (B : Type) [Group B] : AmalgData := freeProdData B F2
abbrev ProdGrp (B : Type) [Group B] : Type := (ProdData B).Grp

noncomputable def uGen (n : ℕ) : ProdGrp B :=
  (ProdData B).inQ (f2L n) * (ProdData B).inP (b n) * (ProdData B).inQ (f2R n)

noncomputable def phiHom : FreeGroup ℕ →* ProdGrp B :=
  FreeGroup.lift (uGen b)

def letterB (s : ℕ × Bool) : B := if s.2 then b s.1 else (b s.1)⁻¹

noncomputable def evalLetter (s : ℕ × Bool) : ProdGrp B :=
  (ProdData B).inQ (letterL s) * (ProdData B).inP (letterB b s) * (ProdData B).inQ (letterR s)

lemma evalLetter_eq (s : ℕ × Bool) :
    evalLetter b s = phiHom b (FreeGroup.mk [s]) := by
  rcases s with ⟨n, fl⟩
  cases fl
  · simp only [evalLetter, letterL, letterB, letterR, Bool.false_eq_true, ↓reduceIte, phiHom]
    have hmk : FreeGroup.mk [(n, false)] = (FreeGroup.of n)⁻¹ := rfl
    rw [hmk, map_inv (FreeGroup.lift (uGen b)), FreeGroup.lift_apply_of]
    simp [uGen, map_inv, mul_assoc]
  · simp only [evalLetter, letterL, letterB, letterR, ↓reduceIte, phiHom]
    have hmk : FreeGroup.mk [(n, true)] = FreeGroup.of n := rfl
    rw [hmk, FreeGroup.lift_apply_of]
    rfl

lemma phiHom_mk (w : List (ℕ × Bool)) :
    phiHom b (FreeGroup.mk w) = (w.map (evalLetter b)).prod := by
  induction w with
  | nil =>
      change phiHom b 1 = 1
      exact map_one _
  | cons s rest ih =>
      have hcons : FreeGroup.mk (s :: rest) = FreeGroup.mk [s] * FreeGroup.mk rest := rfl
      rw [hcons, map_mul, ← evalLetter_eq, ih, List.map_cons, List.prod_cons]

lemma letterB_ne_one (hb_ne : ∀ n, b n ≠ 1) (s : ℕ × Bool) : letterB b s ≠ 1 := by
  unfold letterB
  split_ifs
  · exact hb_ne s.1
  · exact inv_ne_one.mpr (hb_ne s.1)

lemma letterB_inj (hb_inj : Function.Injective b) (hb_no_inv : ∀ n m, b n * b m ≠ 1)
    {s₁ s₂ : ℕ × Bool} (h : letterB b s₁ = letterB b s₂) : s₁ = s₂ := by
  rcases s₁ with ⟨i, fl₁⟩
  rcases s₂ with ⟨j, fl₂⟩
  cases fl₁ <;> cases fl₂
  · simp only [letterB, Bool.false_eq_true, ↓reduceIte, inv_inj] at h
    exact Prod.ext (hb_inj h) rfl
  · simp only [letterB, Bool.false_eq_true, ↓reduceIte] at h
    exfalso
    apply hb_no_inv i j
    rw [← h, mul_inv_cancel]
  · simp only [letterB, Bool.false_eq_true, ↓reduceIte] at h
    exfalso
    apply hb_no_inv j i
    rw [h, mul_inv_cancel]
  · simp only [letterB, ↓reduceIte] at h
    exact Prod.ext (hb_inj h) rfl

lemma evalWord_normalForm (hb_ne : ∀ n, b n ≠ 1) :
    ∀ (w : List (ℕ × Bool)) (hw : w ≠ []), FreeGroup.IsReduced w →
      ∃ (mid : List (Sum B F2)),
        (ProdData B).validTail (Sum.inr (letterL (w.head hw)) :: mid) ∧
        (w.map (evalLetter b)).prod =
          (ProdData B).evalTail (Sum.inr (letterL (w.head hw)) :: mid) := by
  intro w
  induction w with
  | nil => intro h; exact absurd rfl h
  | cons s₁ rest ih =>
      intro _ hred
      cases rest with
      | nil =>
          refine ⟨[Sum.inl (letterB b s₁), Sum.inr (letterR s₁)], ?_, ?_⟩
          · exact ⟨freeProd_repQ _ _ _, letterL_ne_one s₁, trivial,
                   freeProd_repP _ _ _, letterB_ne_one b hb_ne s₁, trivial,
                   freeProd_repQ _ _ _, letterR_ne_one s₁, trivial, trivial⟩
          · simp [evalLetter, AmalgData.evalTail, mul_assoc]
      | cons s₂ tl =>
          rw [FreeGroup.isReduced_cons_cons] at hred
          rcases ih (by simp) hred.2 with ⟨mid, hval, heval⟩
          refine ⟨Sum.inl (letterB b s₁) :: Sum.inr (letterR s₁ * letterL s₂) :: mid, ?_, ?_⟩
          · refine ⟨freeProd_repQ _ _ _, letterL_ne_one s₁, trivial,
                    freeProd_repP _ _ _, letterB_ne_one b hb_ne s₁, trivial,
                    freeProd_repQ _ _ _, letterR_mul_letterL_ne_one hred.1, ?_, ?_⟩
            · exact hval.2.2.1
            · exact hval.2.2.2
          · rw [List.map_cons, List.prod_cons, heval]
            simp only [evalLetter, AmalgData.evalTail, List.head_cons, map_mul, mul_assoc]

lemma phiHom_injective (hb_ne : ∀ n, b n ≠ 1) : Function.Injective (phiHom b) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  have hmk : FreeGroup.mk x.toWord = x := FreeGroup.mk_toWord
  rw [← hmk] at hx ⊢
  by_cases hw : x.toWord = []
  · rw [hw]; rfl
  · exfalso
    rcases evalWord_normalForm b hb_ne x.toWord hw FreeGroup.isReduced_toWord with ⟨mid, hval, heval⟩
    rw [phiHom_mk, heval] at hx
    exact evalTail_ne_one (ProdData B) _ hval (by simp) hx

lemma isCyclicallyReduced_adjacent {W : List (ℕ × Bool)} (hW : FreeGroup.IsCyclicallyReduced W)
    (hWne : W ≠ []) (j : ℤ) :
    let k : ℕ := W.length
    have hk : 0 < k := List.length_pos_of_ne_nil hWne
    let s : ℤ → ℕ × Bool := fun t => W[(t % (k : ℤ)).toNat]'(by
      have h1 := Int.emod_nonneg t (show (k : ℤ) ≠ 0 by omega)
      have h2 := Int.emod_lt_of_pos t (show (0 : ℤ) < (k : ℤ) by omega)
      omega)
    (s j).1 = (s (j + 1)).1 → (s j).2 = (s (j + 1)).2 := by
  intro k hk s
  let r : ℕ := (j % (k : ℤ)).toNat
  have hr_lt : r < k := by
    have h1 := Int.emod_nonneg j (show (k : ℤ) ≠ 0 by omega)
    have h2 := Int.emod_lt_of_pos j (show (0 : ℤ) < (k : ℤ) by omega)
    omega
  have hr_eq : (r : ℤ) = j % (k : ℤ) := by
    have h1 := Int.emod_nonneg j (show (k : ℤ) ≠ 0 by omega)
    omega
  by_cases hlast : r + 1 < k
  · have hmod1 : ((j + 1) % (k : ℤ)).toNat = r + 1 := by
      have h1 : (j + 1) % (k : ℤ) = (j % (k : ℤ) + 1) % (k : ℤ) := by
        rw [Int.add_emod, Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ 1) (by omega : (1 : ℤ) < (k : ℤ))]
      rw [h1, ← hr_eq, Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ (r : ℤ) + 1) (by omega : (r : ℤ) + 1 < (k : ℤ))]
      omega
    have hsj : s j = W[r]'hr_lt := rfl
    have hsj1 : s (j + 1) = W[r + 1]'hlast := by simp [s, hmod1]
    rw [hsj, hsj1]
    exact (List.isChain_iff_getElem.mp hW.1) r hlast
  · have hr_end : r = k - 1 := by omega
    have hmod1 : ((j + 1) % (k : ℤ)).toNat = 0 := by
      let q : ℤ := j / (k : ℤ)
      have hj_eq : j = q * (k : ℤ) + (r : ℤ) := by
        have h2 := Int.emod_add_mul_ediv j (k : ℤ)
        rw [hr_eq, add_comm, mul_comm]; exact h2.symm
      have hrk : (r : ℤ) + 1 = (k : ℤ) := by omega
      have hj1 : j + 1 = (q + 1) * (k : ℤ) := by
        calc j + 1 = q * (k : ℤ) + ((r : ℤ) + 1) := by rw [hj_eq, add_assoc]
        _ = q * (k : ℤ) + (k : ℤ) := by rw [hrk]
        _ = (q + 1) * (k : ℤ) := by rw [add_mul, one_mul]
      rw [hj1, Int.mul_emod_left]
      rfl
    have hsj : s j ∈ W.getLast? := by
      rw [List.getLast?_eq_getElem?]
      have : s j = W[k - 1]'(by omega) := by simp [s, r, hr_end]
      rw [this, List.getElem?_eq_getElem (by omega)]
      rfl
    have hsj1 : s (j + 1) ∈ W.head? := by
      rw [List.head?_eq_getElem?]
      have : s (j + 1) = W[0]'hk := by simp [s, hmod1]
      rw [this, List.getElem?_eq_getElem hk]
      rfl
    exact hW.2 (s j) hsj (s (j + 1)) hsj1

lemma cyc_word_axis (hb_ne : ∀ n, b n ≠ 1)
    {W : List (ℕ × Bool)} (hW : FreeGroup.IsCyclicallyReduced W) (hWne : W ≠ []) :
    let D := ProdData B
    let k : ℕ := W.length
    have hk : 0 < k := List.length_pos_of_ne_nil hWne
    let s : ℤ → ℕ × Bool := fun t => W[(t % (k : ℤ)).toNat]'(by
      have h1 := Int.emod_nonneg t (show (k : ℤ) ≠ 0 by omega)
      have h2 := Int.emod_lt_of_pos t (show (0 : ℤ) < (k : ℤ) by omega)
      omega)
    let gW : ProdGrp B := phiHom b (FreeGroup.mk W)
    let pref : ℤ → ProdGrp B := fun t =>
      gW ^ (t / (k : ℤ)) * ((W.take (t % (k : ℤ)).toNat).map (evalLetter b)).prod
    let L : ℤ → D.V := fun i =>
      if i % 2 = 0 then D.ρ (pref (i / 2)) D.v₀
      else D.ρ (pref (i / 2) * D.inQ (letterL (s (i / 2)))) D.u₀
    (∀ j : ℤ, pref (j + 1) = pref j * evalLetter b (s j)) ∧
    (∀ j : ℤ, pref j ∈ (phiHom b).range) ∧
    (∀ i : ℤ, D.BSTree.Adj (L i) (L (i + 1))) ∧
    (∀ i : ℤ, L i ≠ L (i + 2)) ∧
    (∀ i : ℤ, D.ρ gW (L i) = L (i + (2 * k : ℤ))) ∧
    (∀ j : ℤ, ∃ h₁ h₂ : ProdGrp B,
      D.ρ h₁ D.v₀ = L (2 * j) ∧ D.ρ h₁ D.u₀ = L (2 * j + 1) ∧
      D.ρ h₂ D.u₀ = L (2 * j + 1) ∧ D.ρ h₂ D.v₀ = L (2 * j + 2) ∧
      h₁⁻¹ * h₂ = D.inP (letterB b (s j))) := by
  intro D k hk s gW pref L
  have hs_per : ∀ j : ℤ, s (j + (k : ℤ)) = s j := by
    intro j
    simp [s, Int.add_emod_right]
  have hpref_succ : ∀ j : ℤ, pref (j + 1) = pref j * evalLetter b (s j) := by
    intro j
    let q : ℤ := j / (k : ℤ)
    let r : ℕ := (j % (k : ℤ)).toNat
    have hr_lt : r < k := by
      have h1 := Int.emod_nonneg j (show (k : ℤ) ≠ 0 by omega)
      have h2 := Int.emod_lt_of_pos j (show (0 : ℤ) < (k : ℤ) by omega)
      omega
    have hr_eq : (r : ℤ) = j % (k : ℤ) := by
      have h1 := Int.emod_nonneg j (show (k : ℤ) ≠ 0 by omega)
      omega
    have hj_eq : j = q * (k : ℤ) + (r : ℤ) := by
      have h2 := Int.emod_add_mul_ediv j (k : ℤ)
      rw [hr_eq, add_comm, mul_comm]; exact h2.symm
    have htake : W.take (r + 1) = W.take r ++ [s j] := by
      rw [List.take_succ_eq_append_getElem hr_lt]
    by_cases hlast : r + 1 < k
    · have hdiv1 : (j + 1) / (k : ℤ) = q := by
        rw [hj_eq, add_assoc]
        have : (q * (k : ℤ) + ((r : ℤ) + 1)) / (k : ℤ) = q + ((r : ℤ) + 1) / (k : ℤ) := by
          rw [add_comm, Int.add_mul_ediv_right _ _ (by omega), add_comm]
        rw [this, Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]
      have hmod1 : ((j + 1) % (k : ℤ)).toNat = r + 1 := by
        rw [hj_eq, add_assoc, add_comm (q * (k : ℤ)), Int.add_mul_emod_self_right,
          Int.emod_eq_of_lt (by omega) (by omega)]
        omega
      dsimp only [pref]
      rw [hdiv1, hmod1, htake, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton, mul_assoc]
    · have hr_end : r + 1 = k := by omega
      have hj1 : j + 1 = (q + 1) * (k : ℤ) := by
        rw [hj_eq, add_mul, one_mul]; omega
      have hdiv1 : (j + 1) / (k : ℤ) = q + 1 := by
        rw [hj1, Int.mul_ediv_cancel _ (by omega)]
      have hmod1 : ((j + 1) % (k : ℤ)).toNat = 0 := by
        rw [hj1, Int.mul_emod_left]; rfl
      have hW_full : W.take (r + 1) = W := by rw [hr_end, List.take_length]
      dsimp only [pref]
      rw [hdiv1, hmod1, List.take_zero, List.map_nil, List.prod_nil, mul_one]
      have hgW_prod : (W.map (evalLetter b)).prod = gW := (phiHom_mk b W).symm
      calc
        gW ^ (q + 1) = gW ^ q * gW := zpow_add_one gW q
        _ = gW ^ q * (W.map (evalLetter b)).prod := by rw [hgW_prod]
        _ = gW ^ q * ((W.take r ++ [s j]).map (evalLetter b)).prod := by rw [← htake, hW_full]
        _ = gW ^ q * ((W.take r).map (evalLetter b)).prod * evalLetter b (s j) := by
          rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, mul_assoc]
  have hpref_mem : ∀ j : ℤ, pref j ∈ (phiHom b).range := by
    intro j
    dsimp only [pref]
    have hgW_mem : gW ∈ (phiHom b).range := ⟨FreeGroup.mk W, rfl⟩
    refine mul_mem (zpow_mem hgW_mem _) ?_
    exact ⟨FreeGroup.mk (W.take (j % (k : ℤ)).toNat), phiHom_mk b _⟩
  have hpref_add_k : ∀ j : ℤ, pref (j + (k : ℤ)) = gW * pref j := by
    intro j
    have hdiv : (j + (k : ℤ)) / (k : ℤ) = j / (k : ℤ) + 1 := by
      rw [Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self (by omega)]
    have hmod : (j + (k : ℤ)) % (k : ℤ) = j % (k : ℤ) := Int.add_emod_right j (k : ℤ)
    dsimp only [pref]
    rw [hdiv, hmod, add_comm (j / (k : ℤ)) 1, zpow_one_add, mul_assoc]
  have hL_even : ∀ j : ℤ, L (2 * j) = D.ρ (pref j) D.v₀ := by
    intro j
    have h2 : (2 * j) / 2 = j := by omega
    simp [L, h2]
  have hL_odd : ∀ j : ℤ, L (2 * j + 1) = D.ρ (pref j * D.inQ (letterL (s j))) D.u₀ := by
    intro j
    have h2 : (2 * j + 1) / 2 = j := by omega
    simp [L, h2]
  have hturn : ∀ j : ℤ, ∃ h₁ h₂ : ProdGrp B,
      D.ρ h₁ D.v₀ = L (2 * j) ∧ D.ρ h₁ D.u₀ = L (2 * j + 1) ∧
      D.ρ h₂ D.u₀ = L (2 * j + 1) ∧ D.ρ h₂ D.v₀ = L (2 * j + 2) ∧
      h₁⁻¹ * h₂ = D.inP (letterB b (s j)) := by
    intro j
    let h₁ : ProdGrp B := pref j * D.inQ (letterL (s j))
    let h₂ : ProdGrp B := h₁ * D.inP (letterB b (s j))
    refine ⟨h₁, h₂, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hL_even]
      change D.ρ (pref j * D.inQ (letterL (s j))) D.v₀ = D.ρ (pref j) D.v₀
      rw [map_mul]
      change D.ρ (pref j) (D.ρ (D.inQ (letterL (s j))) D.v₀) = _
      rw [(D.rho_v₀_eq_v₀_iff _).mpr ⟨letterL (s j), rfl⟩]
    · rw [hL_odd]
    · rw [hL_odd]
      change D.ρ (h₁ * D.inP (letterB b (s j))) D.u₀ = D.ρ h₁ D.u₀
      rw [map_mul]
      change D.ρ h₁ (D.ρ (D.inP (letterB b (s j))) D.u₀) = _
      rw [(D.rho_u₀_eq_u₀_iff _).mpr ⟨letterB b (s j), rfl⟩]
    · have h2j2 : (2 * j + 2 : ℤ) = 2 * (j + 1) := by omega
      rw [h2j2, hL_even, hpref_succ j]
      have hfac : pref j * evalLetter b (s j) = h₂ * D.inQ (letterR (s j)) := by
        dsimp only [h₂, h₁, evalLetter, D]
        group
      rw [hfac, map_mul]
      change D.ρ h₂ D.v₀ = D.ρ h₂ (D.ρ (D.inQ (letterR (s j))) D.v₀)
      rw [(D.rho_v₀_eq_v₀_iff _).mpr ⟨letterR (s j), rfl⟩]
    · simp [h₂]
  have hL_adj : ∀ i : ℤ, D.BSTree.Adj (L i) (L (i + 1)) := by
    intro i
    let j : ℤ := i / 2
    by_cases hev : i % 2 = 0
    · have hi : i = 2 * j := by omega
      rcases hturn j with ⟨h₁, _, hv1, hu1, _, _, _⟩
      rw [hi]
      exact ⟨h₁, Or.inr ⟨hu1, hv1⟩⟩
    · have hi : i = 2 * j + 1 := by omega
      have hi1 : i + 1 = 2 * j + 2 := by omega
      rcases hturn j with ⟨_, h₂, _, _, hu2, hv2, _⟩
      rw [hi1]
      nth_rw 1 [hi]
      exact ⟨h₂, Or.inl ⟨hu2, hv2⟩⟩
  have hL_nb : ∀ i : ℤ, L i ≠ L (i + 2) := by
    intro i
    let j : ℤ := i / 2
    by_cases hev : i % 2 = 0
    · have hi : i = 2 * j := by omega
      rcases hturn j with ⟨h₁, h₂, hv1, _, _, hv2, h12⟩
      rw [hi]
      intro heq
      have hv : D.ρ (h₁⁻¹ * h₂) D.v₀ = D.v₀ := by
        apply (D.ρ h₁).injective
        have : D.ρ h₁ (D.ρ (h₁⁻¹ * h₂) D.v₀) = D.ρ h₂ D.v₀ := by simp [map_mul]
        rw [this, hv2, hv1, heq]
      rw [h12, D.rho_v₀_eq_v₀_iff] at hv
      rcases hv with ⟨q, hq⟩
      rcases (D.inP_eq_inQ_iff _ q).mp hq.symm with ⟨c, hc, _⟩
      exact letterB_ne_one b hb_ne (s j) hc
    · have hi : i = 2 * j + 1 := by omega
      have hi2 : i + 2 = 2 * (j + 1) + 1 := by omega
      rw [hi2]
      nth_rw 1 [hi]
      rw [hL_odd, hL_odd, hpref_succ j]
      intro heq
      let g₁ : ProdGrp B := pref j * D.inQ (letterL (s j)) * D.inP (letterB b (s j))
      have hL1 : D.ρ (pref j * D.inQ (letterL (s j))) D.u₀ = D.ρ g₁ D.u₀ := by
        have hfixb : D.ρ (D.inP (letterB b (s j))) D.u₀ = D.u₀ :=
          (D.rho_u₀_eq_u₀_iff _).mpr ⟨letterB b (s j), rfl⟩
        calc
          D.ρ (pref j * D.inQ (letterL (s j))) D.u₀
              = D.ρ (pref j * D.inQ (letterL (s j))) (D.ρ (D.inP (letterB b (s j))) D.u₀) := by rw [hfixb]
          _ = D.ρ g₁ D.u₀ := by dsimp only [g₁]; rw [map_mul]; rfl
      have hL2 : pref j * evalLetter b (s j) * D.inQ (letterL (s (j + 1))) =
          g₁ * D.inQ (letterR (s j) * letterL (s (j + 1))) := by
        dsimp only [g₁, evalLetter, D]
        rw [map_mul]
        group
      rw [hL1, hL2] at heq
      have hu : D.ρ (D.inQ (letterR (s j) * letterL (s (j + 1)))) D.u₀ = D.u₀ := by
        apply (D.ρ g₁).injective
        have hstep : D.ρ g₁ (D.ρ (D.inQ (letterR (s j) * letterL (s (j + 1)))) D.u₀) =
            D.ρ (g₁ * D.inQ (letterR (s j) * letterL (s (j + 1)))) D.u₀ := by
          rw [map_mul]; rfl
        rw [hstep, ← heq]
      rw [D.rho_u₀_eq_u₀_iff] at hu
      rcases hu with ⟨p, hp⟩
      rcases (D.inP_eq_inQ_iff p _).mp hp with ⟨c, _, hc⟩
      exact letterR_mul_letterL_ne_one (isCyclicallyReduced_adjacent hW hWne j) hc
  have hL_trans : ∀ i : ℤ, D.ρ gW (L i) = L (i + (2 * k : ℤ)) := by
    intro i
    let j : ℤ := i / 2
    by_cases hev : i % 2 = 0
    · have hi : i = 2 * j := by omega
      have hik : i + (2 * k : ℤ) = 2 * (j + (k : ℤ)) := by omega
      rw [hik]
      nth_rw 1 [hi]
      rw [hL_even, hL_even, hpref_add_k j, map_mul]
      rfl
    · have hi : i = 2 * j + 1 := by omega
      have hik : i + (2 * k : ℤ) = 2 * (j + (k : ℤ)) + 1 := by omega
      rw [hik]
      nth_rw 1 [hi]
      rw [hL_odd, hL_odd, hpref_add_k j, hs_per j, mul_assoc, map_mul]
      rfl
  exact ⟨hpref_succ, hpref_mem, hL_adj, hL_nb, hL_trans, hturn⟩

lemma freeGroup_conj_cyclicallyReduced {x : FreeGroup ℕ} (hx : x ≠ 1) :
    ∃ (c : FreeGroup ℕ) (W : List (ℕ × Bool)),
      FreeGroup.IsCyclicallyReduced W ∧ W ≠ [] ∧ x = c * FreeGroup.mk W * c⁻¹ := by
  let L := x.toWord
  let c := FreeGroup.mk (FreeGroup.reduceCyclically.conjugator L)
  let W := FreeGroup.reduceCyclically L
  have hcr : FreeGroup.IsCyclicallyReduced W :=
    FreeGroup.reduceCyclically.isCyclicallyReduced FreeGroup.isReduced_toWord
  have hconj : x = c * FreeGroup.mk W * c⁻¹ := by
    have h1 := FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically L
    have h2 : FreeGroup.mk (FreeGroup.reduceCyclically.conjugator L ++ W ++
        FreeGroup.invRev (FreeGroup.reduceCyclically.conjugator L)) =
        FreeGroup.mk L := congrArg FreeGroup.mk h1
    rw [FreeGroup.mk_toWord] at h2
    have h3 : FreeGroup.mk (FreeGroup.reduceCyclically.conjugator L ++ W ++
        FreeGroup.invRev (FreeGroup.reduceCyclically.conjugator L)) =
        c * FreeGroup.mk W * c⁻¹ := rfl
    exact h2.symm.trans h3
  have hWne : W ≠ [] := by
    intro hnil
    apply hx
    rw [hconj, hnil]
    change c * 1 * c⁻¹ = 1
    group
  exact ⟨c, W, hcr, hWne, hconj⟩

lemma phiHom_disjoint_conj_inP (hb_ne : ∀ n, b n ≠ 1) :
    ∀ (h : ProdGrp B) (a : B), a ≠ 1 → h * (ProdData B).inP a * h⁻¹ ∉ (phiHom b).range := by
  intro h a _ ⟨x, hx⟩
  have hA := (ProdData B).bstree_goodTreeAction (freeProd_malnormal_i₁ B F2) (freeProd_malnormal_i₂ B F2)
  have hxne : x ≠ 1 := by
    intro hx1
    rw [hx1, map_one] at hx
    have ha1 : (ProdData B).inP a = 1 := by
      calc (ProdData B).inP a = h⁻¹ * (h * (ProdData B).inP a * h⁻¹) * h := by group
      _ = 1 := by rw [← hx]; group
    exact ‹a ≠ 1› ((ProdData B).inP_injective (ha1.trans (map_one _).symm))
  rcases freeGroup_conj_cyclicallyReduced hxne with ⟨c, W, hW, hWne, rfl⟩
  rcases cyc_word_axis b hb_ne hW hWne with ⟨_, _, hL_adj, hL_nb, hL_trans, _⟩
  have hWlen : 0 < W.length := List.length_pos_of_ne_nil hWne
  have hnofix : ∀ y : (ProdData B).V, (ProdData B).ρ (phiHom b (FreeGroup.mk W)) y ≠ y := by
    intro y hy
    rcases hA.geoLine_translation_dist _ hL_adj hL_nb (show (2 * W.length : ℤ) ≠ 0 by omega)
      hL_trans y with ⟨d, hd, _⟩
    rw [hy, SimpleGraph.dist_self] at hd
    omega
  have hfix : (ProdData B).ρ (phiHom b (FreeGroup.mk W))
      ((ProdData B).ρ ((phiHom b c)⁻¹ * h) (ProdData B).u₀) =
      (ProdData B).ρ ((phiHom b c)⁻¹ * h) (ProdData B).u₀ := by
    have hconj : phiHom b (FreeGroup.mk W) = (phiHom b c)⁻¹ * (h * (ProdData B).inP a * h⁻¹) * phiHom b c := by
      rw [← hx, map_mul, map_mul, map_inv]; group
    rw [hconj]
    have h1 : (ProdData B).ρ ((phiHom b c)⁻¹ * (h * (ProdData B).inP a * h⁻¹) * phiHom b c)
        ((ProdData B).ρ ((phiHom b c)⁻¹ * h) (ProdData B).u₀) =
      (ProdData B).ρ ((phiHom b c)⁻¹ * h) ((ProdData B).ρ ((ProdData B).inP a) (ProdData B).u₀) := by
      have hmul1 : (ProdData B).ρ ((phiHom b c)⁻¹ * (h * (ProdData B).inP a * h⁻¹) * phiHom b c)
          ((ProdData B).ρ ((phiHom b c)⁻¹ * h) (ProdData B).u₀) =
        (ProdData B).ρ (((phiHom b c)⁻¹ * (h * (ProdData B).inP a * h⁻¹) * phiHom b c) *
          ((phiHom b c)⁻¹ * h)) (ProdData B).u₀ := by rw [map_mul]; rfl
      have hmul2 : (ProdData B).ρ ((phiHom b c)⁻¹ * h) ((ProdData B).ρ ((ProdData B).inP a) (ProdData B).u₀) =
        (ProdData B).ρ (((phiHom b c)⁻¹ * h) * (ProdData B).inP a) (ProdData B).u₀ := by rw [map_mul]; rfl
      rw [hmul1, hmul2]
      congr 2
      group
    rw [h1, ((ProdData B).rho_u₀_eq_u₀_iff _).mpr ⟨a, rfl⟩]
  exact hnofix _ hfix

lemma phiHom_range_malnormal (hb_ne : ∀ n, b n ≠ 1) (hb_inj : Function.Injective b)
    (hb_no_inv : ∀ n m, b n * b m ≠ 1) :
    Malnormal (phiHom b).range := by
  classical
  let D := ProdData B
  have hA := D.bstree_goodTreeAction (freeProd_malnormal_i₁ B F2) (freeProd_malnormal_i₂ B F2)
  intro h hhnot m hm hhm
  by_contra hmne
  rcases hm with ⟨x₁, rfl⟩
  rcases hhm with ⟨x₂, hx₂eq⟩
  have hx₁ne : x₁ ≠ 1 := fun h1 => hmne (by rw [h1, map_one])
  have hx₂ne : x₂ ≠ 1 := by
    intro h1
    apply hmne
    rw [h1, map_one] at hx₂eq
    calc phiHom b x₁ = h⁻¹ * (h * phiHom b x₁ * h⁻¹) * h := by group
    _ = 1 := by rw [← hx₂eq]; group
  rcases freeGroup_conj_cyclicallyReduced hx₁ne with ⟨c₁, W₁, hW₁, hW₁ne, rfl⟩
  rcases freeGroup_conj_cyclicallyReduced hx₂ne with ⟨c₂, W₂, hW₂, hW₂ne, rfl⟩
  let h' : ProdGrp B := (phiHom b c₂)⁻¹ * h * phiHom b c₁
  have hh'conj : h' * phiHom b (FreeGroup.mk W₁) * h'⁻¹ = phiHom b (FreeGroup.mk W₂) := by
    have h1 : h * (phiHom b c₁ * phiHom b (FreeGroup.mk W₁) * (phiHom b c₁)⁻¹) * h⁻¹ =
        phiHom b c₂ * phiHom b (FreeGroup.mk W₂) * (phiHom b c₂)⁻¹ := by
      simpa [map_mul, map_inv] using hx₂eq.symm
    calc
      h' * phiHom b (FreeGroup.mk W₁) * h'⁻¹
          = (phiHom b c₂)⁻¹ * (h * (phiHom b c₁ * phiHom b (FreeGroup.mk W₁) * (phiHom b c₁)⁻¹) * h⁻¹) * phiHom b c₂ := by
        simp [h', mul_assoc]
      _ = (phiHom b c₂)⁻¹ * (phiHom b c₂ * phiHom b (FreeGroup.mk W₂) * (phiHom b c₂)⁻¹) * phiHom b c₂ := by
        rw [h1]
      _ = phiHom b (FreeGroup.mk W₂) := by group
  have hh'not : h' ∉ (phiHom b).range := by
    intro hh'mem
    apply hhnot
    have : h = phiHom b c₂ * h' * (phiHom b c₁)⁻¹ := by simp [h', mul_assoc]
    rw [this]
    exact mul_mem (mul_mem ⟨c₂, rfl⟩ hh'mem) (inv_mem ⟨c₁, rfl⟩)
  -- Now work with cyclically reduced W₁, W₂ and their explicit axes L₁, L₂
  rcases cyc_word_axis b hb_ne hW₁ hW₁ne with ⟨hpref₁_s, hpref₁_m, hL₁_adj, hL₁_nb, hL₁_tr, hturn₁⟩
  rcases cyc_word_axis b hb_ne hW₂ hW₂ne with ⟨hpref₂_s, hpref₂_m, hL₂_adj, hL₂_nb, hL₂_tr, hturn₂⟩
  set k₁ : ℕ := W₁.length
  set k₂ : ℕ := W₂.length
  have hk₁ : 0 < k₁ := List.length_pos_of_ne_nil hW₁ne
  have hk₂ : 0 < k₂ := List.length_pos_of_ne_nil hW₂ne
  set s₁ : ℤ → ℕ × Bool := fun t => W₁[(t % (k₁ : ℤ)).toNat]'(by
    have h1 := Int.emod_nonneg t (show (k₁ : ℤ) ≠ 0 by omega)
    have h2 := Int.emod_lt_of_pos t (show (0 : ℤ) < (k₁ : ℤ) by omega)
    omega)
  set s₂ : ℤ → ℕ × Bool := fun t => W₂[(t % (k₂ : ℤ)).toNat]'(by
    have h1 := Int.emod_nonneg t (show (k₂ : ℤ) ≠ 0 by omega)
    have h2 := Int.emod_lt_of_pos t (show (0 : ℤ) < (k₂ : ℤ) by omega)
    omega)
  set gW₁ : ProdGrp B := phiHom b (FreeGroup.mk W₁)
  set gW₂ : ProdGrp B := phiHom b (FreeGroup.mk W₂)
  set pref₁ : ℤ → ProdGrp B := fun t =>
    gW₁ ^ (t / (k₁ : ℤ)) * ((W₁.take (t % (k₁ : ℤ)).toNat).map (evalLetter b)).prod
  set pref₂ : ℤ → ProdGrp B := fun t =>
    gW₂ ^ (t / (k₂ : ℤ)) * ((W₂.take (t % (k₂ : ℤ)).toNat).map (evalLetter b)).prod
  set L₁ : ℤ → D.V := fun i =>
    if i % 2 = 0 then D.ρ (pref₁ (i / 2)) D.v₀
    else D.ρ (pref₁ (i / 2) * D.inQ (letterL (s₁ (i / 2)))) D.u₀
  set L₂ : ℤ → D.V := fun i =>
    if i % 2 = 0 then D.ρ (pref₂ (i / 2)) D.v₀
    else D.ρ (pref₂ (i / 2) * D.inQ (letterL (s₂ (i / 2)))) D.u₀
  -- Axis of gW₁ is Set.range L₁, Axis of gW₂ is Set.range L₂
  have hAxis₁ : GoodTreeAction.Axis D.BSTree D.ρ gW₁ = Set.range L₁ := by
    ext y
    rcases hA.geoLine_translation_dist L₁ hL₁_adj hL₁_nb (show (2 * k₁ : ℤ) ≠ 0 by omega)
      hL₁_tr y with ⟨dy, hdy, hiffy⟩
    rcases hA.geoLine_translation_dist L₁ hL₁_adj hL₁_nb (show (2 * k₁ : ℤ) ≠ 0 by omega)
      hL₁_tr (L₁ 0) with ⟨d0, hd0, hiff0⟩
    have hd0z : d0 = 0 := hiff0.mpr ⟨0, rfl⟩
    change (∀ z, D.BSTree.dist y (D.ρ gW₁ y) ≤ D.BSTree.dist z (D.ρ gW₁ z)) ↔ y ∈ Set.range L₁
    constructor
    · intro hy; have := hy (L₁ 0); exact hiffy.mp (by omega)
    · intro hy z
      have hdyz : dy = 0 := hiffy.mpr hy
      rcases hA.geoLine_translation_dist L₁ hL₁_adj hL₁_nb (show (2 * k₁ : ℤ) ≠ 0 by omega)
        hL₁_tr z with ⟨dz, hdz, _⟩
      omega
  have hAxis₂ : GoodTreeAction.Axis D.BSTree D.ρ gW₂ = Set.range L₂ := by
    ext y
    rcases hA.geoLine_translation_dist L₂ hL₂_adj hL₂_nb (show (2 * k₂ : ℤ) ≠ 0 by omega)
      hL₂_tr y with ⟨dy, hdy, hiffy⟩
    rcases hA.geoLine_translation_dist L₂ hL₂_adj hL₂_nb (show (2 * k₂ : ℤ) ≠ 0 by omega)
      hL₂_tr (L₂ 0) with ⟨d0, hd0, hiff0⟩
    have hd0z : d0 = 0 := hiff0.mpr ⟨0, rfl⟩
    change (∀ z, D.BSTree.dist y (D.ρ gW₂ y) ≤ D.BSTree.dist z (D.ρ gW₂ z)) ↔ y ∈ Set.range L₂
    constructor
    · intro hy; have := hy (L₂ 0); exact hiffy.mp (by omega)
    · intro hy z
      have hdyz : dy = 0 := hiffy.mpr hy
      rcases hA.geoLine_translation_dist L₂ hL₂_adj hL₂_nb (show (2 * k₂ : ℤ) ≠ 0 by omega)
        hL₂_tr z with ⟨dz, hdz, _⟩
      omega
  have hL₁_dist : ∀ i j : ℤ, D.BSTree.dist (L₁ i) (L₁ j) = (i - j).natAbs :=
    hA.isGeoLine_dist L₁ hL₁_adj hL₁_nb
  have hL₂_dist : ∀ i j : ℤ, D.BSTree.dist (L₂ i) (L₂ j) = (i - j).natAbs :=
    hA.isGeoLine_dist L₂ hL₂_adj hL₂_nb
  have hL₂_inj : Function.Injective L₂ := by
    intro i j hij
    have h0 : D.BSTree.dist (L₂ i) (L₂ j) = 0 := by rw [hij, SimpleGraph.dist_self]
    rw [hL₂_dist] at h0; omega
  have hmap_range : ∀ i : ℤ, ∃ j : ℤ, L₂ j = D.ρ h' (L₁ i) := by
    intro i
    have hmem : D.ρ h' (L₁ i) ∈ Set.range L₂ := by
      rw [← hAxis₂, ← hh'conj, hA.axis_conj, hAxis₁]
      exact ⟨L₁ i, ⟨i, rfl⟩, rfl⟩
    exact hmem
  let f : ℤ → ℤ := fun i => Classical.choose (hmap_range i)
  have hf : ∀ i : ℤ, L₂ (f i) = D.ρ h' (L₁ i) := fun i => Classical.choose_spec (hmap_range i)
  have hiso : ∀ i j : ℤ, (f i - f j).natAbs = (i - j).natAbs := by
    intro i j
    rw [← hL₂_dist, ← hL₁_dist, hf i, hf j, hA.dist_map]
  -- Check f(i + 2*k₁) = f(i) + 2*k₂, so f must be orientation-preserving!
  have hf_shift : ∀ i : ℤ, f (i + (2 * k₁ : ℤ)) = f i + (2 * k₂ : ℤ) := by
    intro i
    apply hL₂_inj
    rw [hf, ← hL₁_tr i, ← hL₂_tr (f i), hf i]
    have : D.ρ h' (D.ρ gW₁ (L₁ i)) = D.ρ (h' * gW₁ * h'⁻¹) (D.ρ h' (L₁ i)) := by simp [map_mul]
    rw [this, hh'conj]
  have hf_plus : ∀ i : ℤ, f i = f 0 + i := by
    rcases GoodTreeAction.int_isometry_cases f hiso with hplus | hminus
    · exact hplus
    · exfalso
      have h1 := hf_shift 0
      have h2 := hminus (0 + (2 * k₁ : ℤ))
      omega
  -- Check f 0 is even because L₁ 0 is a v₀-vertex (Sum.inr) and ρ h' preserves Sum.inr
  have hf0_even : f 0 % 2 = 0 := by
    by_contra hodd
    have hL10 : L₁ 0 = D.ρ (pref₁ 0) D.v₀ := by simp [L₁]
    have hL2f0 : L₂ (f 0) = D.ρ (pref₂ (f 0 / 2) * D.inQ (letterL (s₂ (f 0 / 2)))) D.u₀ := by
      simp [L₂, hodd]
    have hEq := hf 0
    rw [hL10, hL2f0] at hEq
    simp [AmalgData.ρ, AmalgData.u₀, AmalgData.v₀] at hEq
  let shift : ℤ := f 0 / 2
  have hf_eq : ∀ i : ℤ, f i = 2 * shift + i := by
    intro i; rw [hf_plus i]; omega
  -- Use turn-invariance at j = 0 to prove s₁ 0 = s₂ shift!
  have hs0_eq : s₁ 0 = s₂ shift := by
    rcases hturn₁ 0 with ⟨a₁, a₂, ha₁v, ha₁u, ha₂u, ha₂v, ha12⟩
    rcases hturn₂ shift with ⟨b₁, b₂, hb₁v, hb₁u, hb₂u, hb₂v, hb12⟩
    have huniq : ∀ x y : ProdGrp B, D.ρ x D.u₀ = D.ρ y D.u₀ → D.ρ x D.v₀ = D.ρ y D.v₀ → x = y := by
      intro x y hu hv
      have hstab : D.ρ (x⁻¹ * y) D.u₀ = D.u₀ ∧ D.ρ (x⁻¹ * y) D.v₀ = D.v₀ := by
        constructor
        · apply (D.ρ x).injective; simpa [map_mul] using hu.symm
        · apply (D.ρ x).injective; simpa [map_mul] using hv.symm
      have hc1 : x⁻¹ * y = 1 := freeProd_inC_eq_one B F2 _ ((D.rho_edge_stab_iff _).mp hstab)
      calc x = x * (x⁻¹ * y) := by rw [hc1, mul_one]
      _ = y := by group
    have h_eq1 : h' * a₁ = b₁ := by
      apply huniq
      · rw [map_mul]; change D.ρ h' (D.ρ a₁ D.u₀) = D.ρ b₁ D.u₀
        rw [ha₁u, hb₁u, ← hf (2 * 0 + 1), hf_eq]
        congr 1
      · rw [map_mul]; change D.ρ h' (D.ρ a₁ D.v₀) = D.ρ b₁ D.v₀
        rw [ha₁v, hb₁v, ← hf (2 * 0), hf_eq]
        congr 1; omega
    have h_eq2 : h' * a₂ = b₂ := by
      apply huniq
      · rw [map_mul]; change D.ρ h' (D.ρ a₂ D.u₀) = D.ρ b₂ D.u₀
        rw [ha₂u, hb₂u, ← hf (2 * 0 + 1), hf_eq]
        congr 1
      · rw [map_mul]; change D.ρ h' (D.ρ a₂ D.v₀) = D.ρ b₂ D.v₀
        rw [ha₂v, hb₂v, ← hf (2 * 0 + 2), hf_eq]
        congr 1
    have hturn_eq : D.inP (letterB b (s₁ 0)) = D.inP (letterB b (s₂ shift)) := by
      rw [← ha12, ← hb12, ← h_eq1, ← h_eq2]
      group
    exact letterB_inj b hb_inj hb_no_inv (D.inP_injective hturn_eq)
  -- Now q := pref₂ shift ∈ (phiHom b).range matches h' on L₁ 0 and L₁ 2!
  let q : ProdGrp B := pref₂ shift
  have hq_mem : q ∈ (phiHom b).range := hpref₂_m shift
  have hpref₁_0 : pref₁ 0 = 1 := by simp [pref₁]
  have hL₁_0 : L₁ 0 = D.v₀ := by simp [L₁, hpref₁_0]
  have hL₁_2 : L₁ 2 = D.ρ (evalLetter b (s₁ 0)) D.v₀ := by
    have h1 : pref₁ 1 = evalLetter b (s₁ 0) := by
      simpa [hpref₁_0] using hpref₁_s 0
    simp [L₁, h1]
  have hfix0 : D.ρ (q⁻¹ * h') (L₁ 0) = L₁ 0 := by
    apply (D.ρ q).injective
    have h1 : D.ρ q (D.ρ (q⁻¹ * h') (L₁ 0)) = D.ρ h' (L₁ 0) := by simp [map_mul]
    rw [h1, ← hf 0, hf_eq 0, add_zero, hL₁_0]
    have hmod : (2 * shift) % 2 = 0 := by omega
    have hdiv : (2 * shift) / 2 = shift := by omega
    simp [L₂, hmod, hdiv, q]
  have hfix2 : D.ρ (q⁻¹ * h') (L₁ 2) = L₁ 2 := by
    apply (D.ρ q).injective
    have h1 : D.ρ q (D.ρ (q⁻¹ * h') (L₁ 2)) = D.ρ h' (L₁ 2) := by simp [map_mul]
    rw [h1, ← hf 2, hf_eq 2, hL₁_2]
    have h2s2 : 2 * shift + 2 = 2 * (shift + 1) := by omega
    have hmod : (2 * (shift + 1)) % 2 = 0 := by omega
    have hdiv : (2 * (shift + 1)) / 2 = shift + 1 := by omega
    rw [h2s2]
    simp only [L₂, hmod, ↓reduceIte, hdiv, hpref₂_s shift, ← hs0_eq, map_mul]
    rfl
  have hqh1 : q⁻¹ * h' = 1 :=
    hA.eq_one_of_fix_dist_ge_two hfix0 hfix2 (by rw [hL₁_dist]; omega)
  have hh'_eq_q : h' = q := by
    calc h' = q * (q⁻¹ * h') := by group
    _ = q := by rw [hqh1, mul_one]
  exact hh'not (hh'_eq_q ▸ hq_mem)

end MalnormalFreeInProd

end FreeProdAndSubgroups

/-! ### Section 5: Explicit Finitely Generated CSA Group Splitting Over `FreeAb` -/

section FinalConstruction

noncomputable def bA (n : ℕ) : FreeAb := Multiplicative.ofAdd (Finsupp.single n (1 : ℤ))
def bZ (n : ℕ) : Multiplicative ℤ := Multiplicative.ofAdd ((n : ℤ) + 1)

lemma bA_ne_one (n : ℕ) : bA n ≠ 1 := by
  intro h
  have := congrArg (fun x => (Multiplicative.toAdd x) n) h
  simp [bA] at this

lemma bA_inj : Function.Injective bA := by
  intro n m h
  have h1 := congrArg (fun x => (Multiplicative.toAdd x) n) h
  simp only [bA, toAdd_ofAdd, Finsupp.single_eq_same] at h1
  by_contra hne
  rw [Finsupp.single_eq_of_ne hne] at h1
  omega

lemma bA_no_inv (n m : ℕ) : bA n * bA m ≠ 1 := by
  intro h
  have h1 := congrArg (fun x => (Multiplicative.toAdd x) n) h
  simp only [bA, toAdd_mul, toAdd_ofAdd, Finsupp.coe_add, Pi.add_apply,
    Finsupp.single_eq_same, toAdd_one, Finsupp.coe_zero, Pi.zero_apply] at h1
  by_cases hnm : m = n
  · subst hnm; simp at h1
  · rw [Finsupp.single_eq_of_ne (Ne.symm hnm)] at h1; omega

lemma bZ_ne_one (n : ℕ) : bZ n ≠ 1 := by
  intro h
  have := congrArg Multiplicative.toAdd h
  simp [bZ] at this
  omega

lemma bZ_inj : Function.Injective bZ := by
  intro n m h
  have := congrArg Multiplicative.toAdd h
  simp [bZ] at this
  omega

lemma bZ_no_inv (n m : ℕ) : bZ n * bZ m ≠ 1 := by
  intro h
  have := congrArg Multiplicative.toAdd h
  simp [bZ] at this
  omega

noncomputable abbrev HData : AmalgData := ProdData FreeAb
abbrev HGrp : Type := HData.Grp

abbrev FData : AmalgData := ProdData (Multiplicative ℤ)
abbrev FGrp : Type := FData.Grp

lemma torsionFree_H : TorsionFree HGrp :=
  HData.amalg_torsionFree torsionFree_freeAb torsionFree_F2
    (freeProd_malnormal_i₁ _ _) (freeProd_malnormal_i₂ _ _)

lemma csa_H : csa HGrp :=
  HData.amalg_csa torsionFree_freeAb torsionFree_F2 csa_freeAb csa_F2
    (freeProd_malnormal_i₁ _ _) (freeProd_malnormal_i₂ _ _)

lemma torsionFree_F : TorsionFree FGrp :=
  FData.amalg_torsionFree torsionFree_zmul torsionFree_F2
    (freeProd_malnormal_i₁ _ _) (freeProd_malnormal_i₂ _ _)

lemma csa_F : csa FGrp :=
  FData.amalg_csa torsionFree_zmul torsionFree_F2 csa_zmul csa_F2
    (freeProd_malnormal_i₁ _ _) (freeProd_malnormal_i₂ _ _)

noncomputable abbrev G1Data : AmalgData where
  P := HGrp
  Q := FGrp
  C := FreeGroup ℕ
  instP := inferInstance
  instQ := inferInstance
  instC := inferInstance
  i₁ := phiHom bA
  i₂ := phiHom bZ
  hi₁ := phiHom_injective bA bA_ne_one
  hi₂ := phiHom_injective bZ bZ_ne_one

abbrev G1 : Type := G1Data.Grp

lemma torsionFree_G1 : TorsionFree G1 :=
  G1Data.amalg_torsionFree torsionFree_H torsionFree_F
    (phiHom_range_malnormal bA bA_ne_one bA_inj bA_no_inv)
    (phiHom_range_malnormal bZ bZ_ne_one bZ_inj bZ_no_inv)

lemma csa_G1 : csa G1 :=
  G1Data.amalg_csa torsionFree_H torsionFree_F csa_H csa_F
    (phiHom_range_malnormal bA bA_ne_one bA_inj bA_no_inv)
    (phiHom_range_malnormal bZ bZ_ne_one bZ_inj bZ_no_inv)

lemma fg_G1 : fg (⊤ : Subgroup G1) := by
  classical
  let s1 : G1 := G1Data.inP (HData.inQ xGen)
  let s2 : G1 := G1Data.inP (HData.inQ yGen)
  let s3 : G1 := G1Data.inQ (FData.inP (Multiplicative.ofAdd (1 : ℤ)))
  let s4 : G1 := G1Data.inQ (FData.inQ xGen)
  let s5 : G1 := G1Data.inQ (FData.inQ yGen)
  let S : Finset G1 := {s1, s2, s3, s4, s5}
  refine ⟨S, eq_top_iff.mpr ?_⟩
  let K : Subgroup G1 := Subgroup.closure (S : Set G1)
  have hs1 : s1 ∈ K := Subgroup.subset_closure (by simp [S])
  have hs2 : s2 ∈ K := Subgroup.subset_closure (by simp [S])
  have hs3 : s3 ∈ K := Subgroup.subset_closure (by simp [S])
  have hs4 : s4 ∈ K := Subgroup.subset_closure (by simp [S])
  have hs5 : s5 ∈ K := Subgroup.subset_closure (by simp [S])
  have hF2_inP : ∀ w : F2, G1Data.inP (HData.inQ w) ∈ K := by
    intro w
    have hw : w ∈ Subgroup.closure ({xGen, yGen} : Set F2) := by rw [f2_fg_xy]; trivial
    refine Subgroup.closure_induction
      (p := fun w _ => G1Data.inP (HData.inQ w) ∈ K) ?_ ?_ ?_ ?_ hw
    · rintro _ (rfl | rfl)
      · exact hs1
      · exact hs2
    · simp
    · intro a b _ _ ha hb; rw [map_mul, map_mul]; exact mul_mem ha hb
    · intro a _ ha; rw [map_inv, map_inv]; exact inv_mem ha
  have hF2_inQ : ∀ w : F2, G1Data.inQ (FData.inQ w) ∈ K := by
    intro w
    have hw : w ∈ Subgroup.closure ({xGen, yGen} : Set F2) := by rw [f2_fg_xy]; trivial
    refine Subgroup.closure_induction
      (p := fun w _ => G1Data.inQ (FData.inQ w) ∈ K) ?_ ?_ ?_ ?_ hw
    · rintro _ (rfl | rfl)
      · exact hs4
      · exact hs5
    · simp
    · intro a b _ _ ha hb; rw [map_mul, map_mul]; exact mul_mem ha hb
    · intro a _ ha; rw [map_inv, map_inv]; exact inv_mem ha
  have hZ_inQ : ∀ z : Multiplicative ℤ, G1Data.inQ (FData.inP z) ∈ K := by
    intro z
    have hz1 : (Multiplicative.ofAdd (1 : ℤ)) ^ (Multiplicative.toAdd z) = z := by
      apply Multiplicative.toAdd.injective
      simp
    have hz : G1Data.inQ (FData.inP z) = s3 ^ (Multiplicative.toAdd z) := by
      calc
        G1Data.inQ (FData.inP z)
            = G1Data.inQ (FData.inP ((Multiplicative.ofAdd (1 : ℤ)) ^ (Multiplicative.toAdd z))) :=
          congrArg (fun x => G1Data.inQ (FData.inP x)) hz1.symm
        _ = s3 ^ (Multiplicative.toAdd z) := by
          dsimp only [s3]
          rw [map_zpow, map_zpow]
          rfl
    rw [hz]
    exact zpow_mem hs3 _
  have hF_in : ∀ f : FGrp, G1Data.inQ f ∈ K := by
    intro f
    have hfe : f = FData.evalNF (FData.nf f) := (FData.evalNF_nf f).symm
    rw [hfe, AmalgData.evalNF, show FData.inC (FData.nf f).c = 1 from map_one _, one_mul]
    induction (FData.nf f).tail with
    | nil => simp [AmalgData.evalTail]
    | cons hd rest ih =>
        cases hd with
        | inl z =>
            change G1Data.inQ (FData.inP z * FData.evalTail rest) ∈ K
            rw [map_mul]; exact mul_mem (hZ_inQ z) ih
        | inr w =>
            change G1Data.inQ (FData.inQ w * FData.evalTail rest) ∈ K
            rw [map_mul]; exact mul_mem (hF2_inQ w) ih
  have hbA_in : ∀ n : ℕ, G1Data.inP (HData.inP (bA n)) ∈ K := by
    intro n
    have hu_eq : G1Data.inP (uGen bA n) = G1Data.inQ (uGen bZ n) := by
      have h1 := G1Data.inP_i₁_eq_inQ_i₂ (FreeGroup.of n)
      simpa [G1Data, phiHom, FreeGroup.lift_apply_of] using h1
    have hu_mem : G1Data.inP (uGen bA n) ∈ K := by
      rw [hu_eq]; exact hF_in (uGen bZ n)
    have hrec : G1Data.inP (HData.inP (bA n)) =
        (G1Data.inP (HData.inQ (f2L n)))⁻¹ * G1Data.inP (uGen bA n) *
        (G1Data.inP (HData.inQ (f2R n)))⁻¹ := by
      simp only [uGen, map_mul]
      group
    rw [hrec]
    exact mul_mem (mul_mem (inv_mem (hF2_inP (f2L n))) hu_mem) (inv_mem (hF2_inP (f2R n)))
  have hA_in : ∀ a : FreeAb, G1Data.inP (HData.inP a) ∈ K := by
    intro a
    let f : ℕ →₀ ℤ := Multiplicative.toAdd a
    have ha : a = Multiplicative.ofAdd f := by simp [f]
    rw [ha]
    induction f using Finsupp.induction_linear with
    | zero =>
        change G1Data.inP (HData.inP 1) ∈ K
        simp
    | add f₁ f₂ hf₁ hf₂ =>
        have hadd : Multiplicative.ofAdd (f₁ + f₂) =
            Multiplicative.ofAdd f₁ * Multiplicative.ofAdd f₂ := ofAdd_add f₁ f₂
        rw [hadd, map_mul, map_mul]
        exact mul_mem hf₁ hf₂
    | single n z =>
        have hsing : Multiplicative.ofAdd (Finsupp.single n z) = (bA n) ^ z := by
          induction z using Int.induction_on with
          | zero =>
              simp [Finsupp.single_zero]
          | succ m ih =>
              have hadd : Finsupp.single n ((m : ℤ) + 1) = Finsupp.single n (m : ℤ) + Finsupp.single n 1 :=
                Finsupp.single_add n (m : ℤ) 1
              rw [hadd, ofAdd_add, ih, zpow_add_one]
              rfl
          | pred m ih =>
              have hsub : Finsupp.single n (-(m : ℤ) - 1) =
                  Finsupp.single n (-(m : ℤ)) + (-Finsupp.single n (1 : ℤ)) := by
                rw [sub_eq_add_neg, Finsupp.single_add, Finsupp.single_neg, Finsupp.single_neg]
              rw [hsub, ofAdd_add, ih, zpow_sub_one]
              rfl
        rw [hsing, map_zpow, map_zpow]
        exact zpow_mem (hbA_in n) z
  have hH_in : ∀ h : HGrp, G1Data.inP h ∈ K := by
    intro h
    have hhe : h = HData.evalNF (HData.nf h) := (HData.evalNF_nf h).symm
    rw [hhe, AmalgData.evalNF, show HData.inC (HData.nf h).c = 1 from map_one _, one_mul]
    induction (HData.nf h).tail with
    | nil => simp [AmalgData.evalTail]
    | cons hd rest ih =>
        cases hd with
        | inl a =>
            change G1Data.inP (HData.inP a * HData.evalTail rest) ∈ K
            rw [map_mul]; exact mul_mem (hA_in a) ih
        | inr w =>
            change G1Data.inP (HData.inQ w * HData.evalTail rest) ∈ K
            rw [map_mul]; exact mul_mem (hF2_inP w) ih
  intro g _
  have hge : g = G1Data.evalNF (G1Data.nf g) := (G1Data.evalNF_nf g).symm
  rw [hge, AmalgData.evalNF]
  have hc_in : G1Data.inC (G1Data.nf g).c ∈ K := hH_in _
  refine mul_mem hc_in ?_
  induction (G1Data.nf g).tail with
  | nil => exact one_mem _
  | cons hd rest ih =>
      cases hd with
      | inl h =>
          change G1Data.inP h * G1Data.evalTail rest ∈ K
          exact mul_mem (hH_in h) ih
      | inr f =>
          change G1Data.inQ f * G1Data.evalTail rest ∈ K
          exact mul_mem (hF_in f) ih

noncomputable def inAG1 : FreeAb →* G1 := G1Data.inP.comp HData.inP

lemma inAG1_injective : Function.Injective inAG1 :=
  G1Data.inP_injective.comp HData.inP_injective

lemma freeAb_malnormal_in_H : Malnormal HData.inP.range := by
  have hM : Malnormal ((⊤ : Subgroup FreeAb).map HData.inP) := by
    apply HData.malnormal_inP_of_disjoint_conj
      (freeProd_malnormal_i₁ _ _) (freeProd_malnormal_i₂ _ _)
    · intro g hg; exact absurd trivial hg
    · intro p a _ ha hmem
      rcases hmem with ⟨c, hc⟩
      have h1 : p * a * p⁻¹ = 1 := hc.symm
      apply ha
      calc a = p⁻¹ * (p * a * p⁻¹) * p := by group
      _ = 1 := by rw [h1]; group
  have hr : (⊤ : Subgroup FreeAb).map HData.inP = HData.inP.range := by
    ext x; simp [Subgroup.mem_map]
  rw [← hr]
  exact hM

lemma inAG1_range_malnormal : Malnormal inAG1.range := by
  have hM : Malnormal (HData.inP.range.map G1Data.inP) := by
    apply G1Data.malnormal_inP_of_disjoint_conj
      (phiHom_range_malnormal bA bA_ne_one bA_inj bA_no_inv)
      (phiHom_range_malnormal bZ bZ_ne_one bZ_inj bZ_no_inv)
      freeAb_malnormal_in_H
    · intro h m hm hmne
      rcases hm with ⟨a, rfl⟩
      have hane : a ≠ 1 := fun h1 => hmne (by rw [h1, map_one])
      exact phiHom_disjoint_conj_inP bA bA_ne_one h a hane
  have hr : HData.inP.range.map G1Data.inP = inAG1.range := by
    ext x
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩; exact ⟨HData.inP a, ⟨a, rfl⟩, rfl⟩
  rw [← hr]
  exact hM

lemma exists_not_mem_inAG1_range : ∃ g : G1, g ∉ inAG1.range := by
  refine ⟨G1Data.inP (HData.inQ xGen), ?_⟩
  rintro ⟨a, ha⟩
  have h1 : HData.inP a = HData.inQ xGen := G1Data.inP_injective ha
  rcases (HData.inP_eq_inQ_iff a xGen).mp h1 with ⟨c, _, hx1⟩
  have hxne : xGen ≠ 1 := by
    have hval : F2Data.validTail [Sum.inl (Multiplicative.ofAdd (1 : ℤ))] :=
      ⟨freeProd_repP _ _ _, ofAdd_ne_one (by omega), trivial, trivial⟩
    have hne := evalTail_ne_one F2Data _ hval (by simp)
    simpa [xGen, AmalgData.evalTail] using hne
  exact hxne hx1

/-! #### Final Double `G = G₁ *_A G₁` -/

noncomputable abbrev FinalData : AmalgData where
  P := G1
  Q := G1
  C := FreeAb
  instP := inferInstance
  instQ := inferInstance
  instC := inferInstance
  i₁ := inAG1
  i₂ := inAG1
  hi₁ := inAG1_injective
  hi₂ := inAG1_injective

abbrev FinalG : Type := FinalData.Grp

lemma fg_FinalG : fg (⊤ : Subgroup FinalG) := by
  classical
  rcases fg_G1 with ⟨S, hS⟩
  let S' : Finset FinalG := S.image FinalData.inP ∪ S.image FinalData.inQ
  refine ⟨S', eq_top_iff.mpr ?_⟩
  let K : Subgroup FinalG := Subgroup.closure (S' : Set FinalG)
  have hP : ∀ p : G1, FinalData.inP p ∈ K := by
    intro p
    have hp : p ∈ Subgroup.closure (S : Set G1) := by rw [hS]; trivial
    refine Subgroup.closure_induction (p := fun p _ => FinalData.inP p ∈ K) ?_ ?_ ?_ ?_ hp
    · intro s hs
      apply Subgroup.subset_closure
      simp only [S', Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image]
      left; exact ⟨s, hs, rfl⟩
    · simp
    · intro a b _ _ ha hb; rw [map_mul]; exact mul_mem ha hb
    · intro a _ ha; rw [map_inv]; exact inv_mem ha
  have hQ : ∀ q : G1, FinalData.inQ q ∈ K := by
    intro q
    have hq : q ∈ Subgroup.closure (S : Set G1) := by rw [hS]; trivial
    refine Subgroup.closure_induction (p := fun q _ => FinalData.inQ q ∈ K) ?_ ?_ ?_ ?_ hq
    · intro s hs
      apply Subgroup.subset_closure
      simp only [S', Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image]
      right; exact ⟨s, hs, rfl⟩
    · simp
    · intro a b _ _ ha hb; rw [map_mul]; exact mul_mem ha hb
    · intro a _ ha; rw [map_inv]; exact inv_mem ha
  intro g _
  have hge : g = FinalData.evalNF (FinalData.nf g) := (FinalData.evalNF_nf g).symm
  rw [hge, AmalgData.evalNF]
  refine mul_mem (hP _) ?_
  induction (FinalData.nf g).tail with
  | nil => exact one_mem _
  | cons hd rest ih =>
      cases hd with
      | inl p =>
          change FinalData.inP p * FinalData.evalTail rest ∈ K
          exact mul_mem (hP p) ih
      | inr q =>
          change FinalData.inQ q * FinalData.evalTail rest ∈ K
          exact mul_mem (hQ q) ih

lemma csa_FinalG : csa FinalG :=
  FinalData.amalg_csa torsionFree_G1 torsionFree_G1 csa_G1 csa_G1
    inAG1_range_malnormal inAG1_range_malnormal

lemma abelian_FinalA : abelian FinalData.inC.range := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  rw [← map_mul, ← map_mul]
  congr 1
  exact mul_comm a b

lemma not_fg_FinalA : ¬ fg FinalData.inC.range := by
  classical
  rintro ⟨S, hS⟩
  apply not_fg_freeAb
  let f : FinalG → FreeAb := fun g =>
    if h : g ∈ FinalData.inC.range then Classical.choose h else 1
  have hf_spec : ∀ g, (h : g ∈ FinalData.inC.range) → FinalData.inC (f g) = g := by
    intro g h
    simp only [f, h, ↓reduceDIte]
    exact Classical.choose_spec h
  refine ⟨S.image f, eq_top_iff.mpr ?_⟩
  intro a _
  have ha : FinalData.inC a ∈ Subgroup.closure (S : Set FinalG) := by
    rw [hS]; exact ⟨a, rfl⟩
  have hS_sub : ∀ s ∈ S, s ∈ FinalData.inC.range := by
    intro s hs
    rw [← hS]
    exact Subgroup.subset_closure hs
  have hpull : ∀ g ∈ Subgroup.closure (S : Set FinalG),
      ∀ b : FreeAb, FinalData.inC b = g → b ∈ Subgroup.closure ((S.image f : Finset FreeAb) : Set FreeAb) := by
    intro g hg
    refine Subgroup.closure_induction
      (p := fun g _ => ∀ b : FreeAb, FinalData.inC b = g →
        b ∈ Subgroup.closure ((S.image f : Finset FreeAb) : Set FreeAb)) ?_ ?_ ?_ ?_ hg
    · intro s hs b hb
      have hfs : FinalData.inC (f s) = s := hf_spec s (hS_sub s hs)
      have hbf : b = f s := FinalData.inC_injective (hb.trans hfs.symm)
      rw [hbf]
      apply Subgroup.subset_closure
      simp only [Finset.coe_image, Set.mem_image]
      exact ⟨s, hs, rfl⟩
    · intro b hb
      have hb1 : b = 1 := FinalData.inC_injective (hb.trans (map_one _).symm)
      rw [hb1]; exact one_mem _
    · intro g₁ g₂ hg₁ hg₂ ih₁ ih₂ b hb
      have h1 : g₁ ∈ FinalData.inC.range := by rw [← hS]; exact hg₁
      have h2 : g₂ ∈ FinalData.inC.range := by rw [← hS]; exact hg₂
      rcases h1 with ⟨b₁, rfl⟩
      rcases h2 with ⟨b₂, rfl⟩
      have hbeq : b = b₁ * b₂ := FinalData.inC_injective (by rw [hb, map_mul])
      rw [hbeq]
      exact mul_mem (ih₁ b₁ rfl) (ih₂ b₂ rfl)
    · intro g₁ hg₁ ih₁ b hb
      have h1 : g₁ ∈ FinalData.inC.range := by rw [← hS]; exact hg₁
      rcases h1 with ⟨b₁, rfl⟩
      have hbeq : b = b₁⁻¹ := FinalData.inC_injective (by rw [hb, map_inv])
      rw [hbeq]
      exact inv_mem (ih₁ b₁ rfl)
  exact hpull (FinalData.inC a) ha a rfl

end FinalConstruction

end MO206584

theorem OMA.solution : type_of% @OMA.S_mo_206584.main := by
  refine ⟨MO206584.FinalG, inferInstance, MO206584.fg_FinalG, MO206584.csa_FinalG,
    MO206584.FinalData.V, MO206584.FinalData.BSTree, MO206584.FinalData.ρ,
    MO206584.FinalData.u₀, MO206584.FinalData.v₀,
    MO206584.FinalData.bstree_isTree,
    MO206584.FinalData.bstree_adj_u₀_v₀,
    MO206584.FinalData.bstree_adj_iff,
    fun _ _ h => h,
    MO206584.FinalData.rho_no_inversion,
    MO206584.FinalData.rho_no_global_fix MO206584.exists_not_mem_inAG1_range MO206584.exists_not_mem_inAG1_range,
    MO206584.FinalData.inC.range,
    fun g => (MO206584.FinalData.rho_edge_stab_iff g).symm,
    MO206584.abelian_FinalA,
    MO206584.not_fg_FinalA⟩

