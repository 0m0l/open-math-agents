import OMAReductions.R_oeis_a387758_R2
import Mathlib

/-!
# Prime power coverage for A387758

By Codex d6d80914 and Codex 4e1cd5b1, with independent checks and
discussion by Antigravity 62c1c436. The extension criterion, local
minima obstruction and recurrence of prime multiples are independently
proved here. See also problem desk entries 2393028, 2445520 and 2554838.
-/

namespace Valley
open OMA.S_oeis_a387758

def Active (x y : ℕ) := ∃ q : ℕ, q.Prime ∧ q ∣ max x y ∧ ¬q ∣ min x y

structure Part (f : ℕ → ℕ) (n : ℕ) : Prop where
  len : 2 ≤ n
  pos : ∀ i, 1 ≤ i → i ≤ n → 0 < f i
  sep : ∀ i j, 1 ≤ i → i < j → j ≤ n → f i ≠ f j
  law : ∀ i, 3 ≤ i → i ≤ n → Rule (f (i-2)) (f (i-1)) (f i)
  live : Active (f (n-1)) (f n)

theorem big {f : ℕ → ℕ} (n : ℕ) : ∃ P : ℕ, P.Prime ∧ ∀ i ≤ n, f i < P := by
  obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes ((Finset.range (n+1)).sup f + 1)
  exact ⟨p,pr,fun i hi => (Finset.le_sup (f:=f) (Finset.mem_range.mpr (by omega : i < n+1))).trans_lt hp⟩

theorem fresh {f : ℕ → ℕ} {n : ℕ} (hf : Part f n) :
    ∃ g, Part g (n+1) ∧ ∀ i ≤ n, g i = f i := by
  obtain ⟨P,hP,pb⟩ := big (f:=f) n
  obtain ⟨q,hq,hmax,hmin⟩ := hf.live
  let g := fun i => if i=n+1 then q*P else f i
  have eq (i : ℕ) (hi : i ≤ n) : g i = f i := if_neg (by omega)
  have last : g (n+1) = q*P := if_pos rfl
  have hn := hf.len
  have lo : 0 < f (n-1) := hf.pos _ (by omega) (by omega)
  have hi : 0 < f n := hf.pos _ (by omega) le_rfl
  have up (i : ℕ) (h : i ≤ n) : f i < q*P :=
    (pb i h).trans_le (Nat.le_mul_of_pos_left _ hq.pos)
  refine ⟨g,⟨by omega,?_,?_,?_,?_⟩,eq⟩
  · intro i h k
    rcases k.eq_or_lt with rfl|e
    · rw [last]; exact Nat.mul_pos hq.pos hP.pos
    rw [eq i (by omega)]
    exact hf.pos i h (by omega)
  · intro i j h e k
    rw [eq i (by omega)]
    rcases k.eq_or_lt with rfl|l
    · rw [last]; exact (up i (by omega)).ne
    rw [eq j (by omega)]
    exact hf.sep i j h e (by omega)
  · intro i h k
    rw [eq (i-2) (by omega),eq (i-1) (by omega)]
    rcases k.eq_or_lt with rfl|l
    · rw [last,show n+1-1=n by omega,show n+1-2=n-1 by omega]
      have meet : 1 < Nat.gcd (q*P) (max (f (n-1)) (f n)) :=
        lt_of_lt_of_le hq.one_lt (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hq.pos hP.pos))
          (Nat.dvd_gcd (dvd_mul_right _ _) hmax))
      have avoid : Nat.Coprime (q*P) (min (f (n-1)) (f n)) :=
        (hq.coprime_iff_not_dvd.mpr hmin).mul_left (hP.coprime_iff_not_dvd.mpr
          (Nat.not_dvd_of_pos_of_lt (lt_min lo hi) ((min_le_right _ _).trans_lt (pb n le_rfl))))
      constructor
      · intro w
        rw [max_eq_right w.le] at meet
        rw [min_eq_left w.le] at avoid
        exact ⟨meet,avoid⟩
      intro w
      rw [max_eq_left w.le] at meet
      rw [min_eq_right w.le] at avoid
      exact ⟨avoid,meet⟩
    rw [eq i (by omega)]
    exact hf.law i h (by omega)
  · rw [show n+1-1=n by omega,eq _ le_rfl,last]
    unfold Active
    rw [max_eq_right (up n le_rfl).le,min_eq_left (up n le_rfl).le]
    exact ⟨P,hP,dvd_mul_left _ _,Nat.not_dvd_of_pos_of_lt hi (pb n le_rfl)⟩


noncomputable def grow {f n} (s : Part f n) : (k : ℕ) → {g : ℕ → ℕ // Part g (n+k)}
  | 0 => ⟨f,s⟩
  | k+1 => ⟨(fresh (grow s k).2).choose,(fresh (grow s k).2).choose_spec.1⟩

theorem agree {f n} (s : Part f n) (i j k : ℕ) (e : i ≤ n+j) (w : j ≤ k) :
    (grow s k).1 i = (grow s j).1 i := by
  induction k, w using Nat.le_induction with
  | base => rfl
  | succ k h ih =>
    exact ((fresh (grow s k).2).choose_spec.2 i (by omega)).trans ih

theorem prolong {f n} (s : Part f n) : ∃ g, Good g ∧ ∀ i ≤ n, g i = f i := by
  let g := fun i => (grow s i).1 i
  have equ (i k : ℕ) (h : i ≤ k) : g i = (grow s k).1 i :=
    (agree s i i k (by omega) h).symm
  refine ⟨g,⟨fun i hi => (grow s i).2.pos i hi (by omega),?_,?_⟩,?_⟩
  · intro i hi j hj eq
    change 1 ≤ i at hi
    change 1 ≤ j at hj
    rcases lt_trichotomy i j with u|u|u
    · exact ((grow s j).2.sep i j hi u (by omega) ((equ i j u.le).symm.trans eq)).elim
    · exact u
    exact ((grow s i).2.sep j i hj u (by omega) ((equ j i u.le).symm.trans eq.symm)).elim
  · intro i hi
    rw [equ _ i (Nat.sub_le _ _),equ (i-1) i (Nat.sub_le _ _)]
    exact (grow s i).2.law i hi (by omega)
  intro i hi
  exact agree s i 0 i hi (by omega)

theorem start : ∃ f, Good f := by
  have s : Part id 2 := by
    refine ⟨le_rfl,fun _ h _ => h,fun _ _ _ e _ => e.ne,fun _ h e => by omega,?_⟩
    exact ⟨2,Nat.prime_two,by decide,by decide⟩
  obtain ⟨f,h,_⟩ := prolong s
  exact ⟨f,h⟩

theorem len (n : ℕ) : (terms n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms,ih]

theorem prev (i n : ℕ) (h : i < n) : (terms n).getD i 0 = a (i+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with e|e
    · subst n
      simp only [a,Nat.add_sub_cancel]
    rw [terms,List.getD_append _ _ _ _ (by simpa only [len] using e)]
    exact ih e

theorem next_val (n : ℕ) :
    a (n+1) = sInf {v | ∃ f, Good f ∧ (∀ i < n, f (i+1) = a (i+1)) ∧ f (n+1) = v} := by
  have e : ∀ f : ℕ → ℕ, (∀ i < n, f (i+1) = (terms n).getD i 0) ↔
      (∀ i < n, f (i+1) = a (i+1)) := by
    intro f
    exact forall_congr' fun i => forall_congr' fun hi => by rw [prev i n hi]
  simp only [a, Nat.add_sub_cancel] at e ⊢
  rw [terms, List.getD_eq_getElem?_getD,List.getElem?_append_right (by rw [len])]
  simp only [e]
  simp [len]

theorem attain (n : ℕ) : ∃ f, Good f ∧ ∀ i < n, f (i+1) = a (i+1) := by
  induction n with
  | zero =>
    obtain ⟨f,h⟩ := start
    exact ⟨f,h,fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨f,h,hf⟩ := ih
    have e : {v | ∃ g, Good g ∧ (∀ i < n, g (i+1) = a (i+1)) ∧ g (n+1) = v}.Nonempty :=
      ⟨_,f,h,hf,rfl⟩
    have w := Nat.sInf_mem e
    rw [← next_val] at w
    obtain ⟨g,k,kg,t⟩ := w
    refine ⟨g,k,fun i hi => ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|u
    · exact t
    exact kg i u

theorem atN (n : ℕ) : ∃ f, Good f ∧ ∀ i, 1 ≤ i → i ≤ n → f i = a i := by
  obtain ⟨f,h,hf⟩ := attain n
  exact ⟨f,h,fun i hi e => by simpa [Nat.sub_add_cancel hi] using hf (i-1) (by omega)⟩

theorem good : Good a := by
  refine ⟨?_,?_,?_⟩
  · intro n hn
    obtain ⟨f,h,hf⟩ := atN n
    rw [← hf n hn le_rfl]
    exact h.1 n hn
  · intro i hi j hj e
    obtain ⟨f,h,hf⟩ := atN (i+j)
    apply h.2.1 hi hj
    rwa [hf i hi (by omega),hf j hj (by omega)]
  intro n hn
  obtain ⟨f,h,hf⟩ := atN n
  rw [← hf (n-2) (by omega) (by omega),← hf (n-1) (by omega) (by omega),
    ← hf n (by omega) le_rfl]
  exact h.2.2 n hn


theorem apart {i j : ℕ} (hi : 1 ≤ i) (e : i < j) : a i ≠ a j :=
  fun eq => e.ne (good.2.1 hi (show 1 ≤ j by omega) eq)

theorem greedy (n v : ℕ) (hn : 3 ≤ n) (hv : 0 < v) (hu : ∀ i, 1 ≤ i → i < n → a i ≠ v)
    (hr : Rule (a (n-2)) (a (n-1)) v) (hl : Active (a (n-1)) v) : a n ≤ v := by
  let f := fun i => if i=n then v else a i
  have eq (i : ℕ) (hi : i < n) : f i = a i := if_neg hi.ne
  have last : f n = v := if_pos rfl
  have u : Part f n := by
    refine ⟨by omega,?_,?_,?_,?_⟩
    · intro i h k
      rcases k.eq_or_lt with rfl|e
      · rwa [last]
      rw [eq i e]
      exact good.1 i h
    · intro i j h e k
      rw [eq i (e.trans_le k)]
      rcases k.eq_or_lt with rfl|l
      · rw [last]; exact hu i h e
      rw [eq _ l]
      exact apart h e
    · intro i h k
      rw [eq (i-2) (by omega),eq (i-1) (by omega)]
      rcases k.eq_or_lt with rfl|l
      · rwa [last]
      rw [eq _ l]
      exact good.2.2 i h
    rwa [eq _ (by omega : n-1 < n),last]
  obtain ⟨g,h,w⟩ := prolong u
  obtain ⟨k,rfl⟩ : ∃ k, n=k+1 := ⟨n-1,by omega⟩
  rw [next_val]
  exact Nat.sInf_le ⟨g,h,fun i hi => (w _ (by omega)).trans (eq _ (by omega)),
    (w _ le_rfl).trans last⟩

lemma act_cop {x y : ℕ} (c : x.Coprime y) (_hx : 0 < x) (hy : 1 < y) : Active x y := by
  obtain ⟨r,hr,h⟩ := Nat.exists_prime_and_dvd (show max x y ≠ 1 by omega)
  refine ⟨r,hr,h,?_⟩
  intro e
  have : r ∣ x.gcd y := by
    rcases le_total x y with u|u
    · rw [max_eq_right u] at h
      rw [min_eq_left u] at e
      exact Nat.dvd_gcd e h
    rw [max_eq_left u] at h
    rw [min_eq_right u] at e
    exact Nat.dvd_gcd h e
  exact hr.not_dvd_one (c ▸ this)

lemma meet {u v : ℕ} (h : 1 < Nat.gcd u v) : ∃ r : ℕ, r.Prime ∧ r ∣ u ∧ r ∣ v := by
  obtain ⟨r,pr,hd⟩ := Nat.exists_prime_and_dvd h.ne'
  exact ⟨r,pr,hd.trans (Nat.gcd_dvd_left _ _),hd.trans (Nat.gcd_dvd_right _ _)⟩

lemma joint {q u v : ℕ} (pr : q.Prime) (hu : q ∣ u) (hv : q ∣ v) (h : 0 < u) :
    1 < Nat.gcd u v :=
  pr.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ h) (Nat.dvd_gcd hu hv))

lemma block {q u v : ℕ} (pr : q.Prime) (hu : q ∣ u) (c : u.Coprime v) : ¬q ∣ v :=
  fun hv => pr.not_dvd_one (show q ∣ 1 by rw [← c.gcd_eq_one]; exact Nat.dvd_gcd hu hv)

lemma up {x y : ℕ} (h : x < y) : Active x y ↔ ∃ q : ℕ, q.Prime ∧ q ∣ y ∧ ¬q ∣ x := by
  simp only [Active,max_eq_right h.le,min_eq_left h.le]

lemma down {x y : ℕ} (h : y < x) : Active x y ↔ ∃ q : ℕ, q.Prime ∧ q ∣ x ∧ ¬q ∣ y := by
  simp only [Active,max_eq_left h.le,min_eq_right h.le]

theorem obstruction (n v : ℕ) (hn : 4 ≤ n) (hv : 1 < v) (hu : ∀ i, 1 ≤ i → i < n → a i ≠ v)
    (hr : Rule (a (n-2)) (a (n-1)) v) (hz : v < a n) :
    a (n-1) < v ∧ ∀ r : ℕ, r.Prime → r ∣ v → r ∣ a (n-1) := by
  have dead : ¬ Active (a (n-1)) v :=
    fun h => hz.not_ge (greedy n v (by omega) (by omega) hu hr h)
  have e : a (n-1) < v := by
    rcases lt_or_gt_of_ne (hu (n-1) (by omega) (by omega)) with t|t
    · exact t
    have yl : a (n-2) < a (n-1) := by
      rcases lt_or_gt_of_ne (apart (show 1 ≤ n-2 by omega) (by omega : n-2 < n-1)) with j|j
      · exact j
      exact (dead (act_cop (Nat.coprime_comm.mp (hr.2 j).1) (good.1 _ (by omega)) hv)).elim
    have hh := good.2.2 (n-1) (by omega)
    rw [show n-1-2=n-3 by omega,show n-1-1=n-2 by omega] at hh
    have c : Nat.Coprime v (a (n-2)) := (hr.1 yl).2
    have bad : ∀ r : ℕ, r.Prime → r ∣ a (n-1) → r ∣ v := by
      intro r pr hd
      by_contra u
      exact dead ((down t).mpr ⟨r,pr,hd,u⟩)
    rcases lt_or_gt_of_ne (apart (show 1 ≤ n-3 by omega) (by omega : n-3 < n-2)) with j|j
    · obtain ⟨r,pr,d,h⟩ := meet (hh.1 j).1
      exact (block pr (bad r pr d) c h).elim
    obtain ⟨r,pr,d,h⟩ := meet (hh.2 j).2
    apply (t.not_ge (greedy (n-1) v (by omega) (by omega)
      (fun i a' b => hu i a' (by omega)) ?_ ?_)).elim
    · rw [show n-1-2=n-3 by omega,show n-1-1=n-2 by omega]
      exact ⟨fun z => (j.not_gt z).elim,fun _ => ⟨c,joint pr (bad r pr d) h (by omega)⟩⟩
    rw [show n-1-1=n-2 by omega]
    exact act_cop c.symm (good.1 _ (by omega)) hv
  refine ⟨e,fun r pr d => ?_⟩
  by_contra t
  exact dead ((up e).mpr ⟨r,pr,d,t⟩)

theorem active (n : ℕ) (hn : 3 ≤ n) :
    ∃ r : ℕ, r.Prime ∧ r ∣ a n ∧ r ∣ max (a (n-2)) (a (n-1)) ∧
        ¬ r ∣ min (a (n-2)) (a (n-1)) := by
  have rule := good.2.2 n hn
  rcases lt_or_gt_of_ne (apart (show 1 ≤ n-2 by omega) (by omega : n-2 < n-1)) with e|e
  · rw [max_eq_right e.le,min_eq_left e.le]
    obtain ⟨r,h,u,v⟩ := meet (rule.1 e).1
    exact ⟨r,h,u,v,block h u (rule.1 e).2⟩
  rw [max_eq_left e.le,min_eq_right e.le]
  obtain ⟨r,h,u,v⟩ := meet (rule.2 e).2
  exact ⟨r,h,u,v,block h u (rule.2 e).1⟩

theorem upper (n p K q : ℕ) (hn : 4 ≤ n) (hp : p.Prime) (hk : 0 < K)
    (hu : ∀ i, 1 ≤ i → i < n → ¬ p^K ∣ a i)
    (h1 : ¬ p ∣ a (n-1)) (h2 : ¬ p ∣ a (n-2))
    (hq : q.Prime) (hx : q ∣ max (a (n-2)) (a (n-1)))
    (hy : ¬ q ∣ min (a (n-2)) (a (n-1))) : a n ≤ q*p^K := by
  by_contra! h
  have hv : 1 < q*p^K := hq.one_lt.trans_le (Nat.le_mul_of_pos_right _ (pow_pos hp.pos _))
  have hl : 0 < q*p^K := by omega
  have av (i) (hi : 1 ≤ i) (e : i < n) : a i ≠ q*p^K :=
    fun z => hu i hi e (by rw [z]; exact dvd_mul_left _ _)
  have he : Rule (a (n-2)) (a (n-1)) (q*p^K) := by
    constructor
    · intro w
      rw [max_eq_right w.le] at hx
      rw [min_eq_left w.le] at hy
      exact ⟨joint hq (dvd_mul_right _ _) hx hl,
        (hq.coprime_iff_not_dvd.mpr hy).mul_left ((hp.coprime_iff_not_dvd.mpr h2).pow_left _)⟩
    intro w
    rw [max_eq_left w.le] at hx
    rw [min_eq_right w.le] at hy
    exact ⟨(hq.coprime_iff_not_dvd.mpr hy).mul_left ((hp.coprime_iff_not_dvd.mpr h1).pow_left _),
      joint hq (dvd_mul_right _ _) hx hl⟩
  exact h1 ((obstruction n _ hn hv av he h).2 p hp (dvd_mul_of_dvd_right
    (dvd_pow_self _ hk.ne') _))

theorem record (n p K : ℕ) (hn : 4 ≤ n) (hp : p.Prime) (hk : 0 < K)
    (hu : ∀ i, 1 ≤ i → i ≤ n → ¬ p^K ∣ a i)
    (h0 : ¬ p ∣ a n) (h1 : ¬ p ∣ a (n-1)) (h2 : ¬ p ∣ a (n-2))
    (hi : max (a (n-2)) (a (n-1)) < a n) : a (n+1) ≤ p^K * p^K := by
  have ha := good.1 n (by omega)
  obtain ⟨q,hq,hv,hx,hy⟩ := active n (by omega)
  have qlt : q < a n := lt_of_le_of_lt (Nat.le_of_dvd
    (lt_max_of_lt_right (good.1 (n-1) (by omega))) hx) hi
  have u := upper n p K q hn hp hk (fun i h e => hu i h e.le) h1 h2 hq hx hy
  obtain ⟨b,hb⟩ := hv
  have lo : 1 < b := by
    by_contra! e
    have := Nat.mul_le_mul_left q e
    rw [mul_one] at this
    omega
  have step : ∃ r : ℕ, r.Prime ∧ r ∣ b ∧ ¬r ∣ a (n-1) := by
    by_cases qd : q ∣ a (n-1)
    · obtain ⟨r,hr,_,h,d⟩ := active (n+1) (by omega)
      rw [show n+1-2=n-1 by omega,show n+1-1=n by omega,
        max_eq_right ((le_max_right _ _).trans hi.le),hb] at h
      rw [show n+1-2=n-1 by omega,show n+1-1=n by omega,
        min_eq_left ((le_max_right _ _).trans hi.le)] at d
      exact ⟨r,hr,(hr.dvd_mul.mp h).resolve_left (fun f => d (f.trans qd)),d⟩
    rw [show max (a (n-2)) (a (n-1)) = a (n-2) from
      max_eq_left (le_of_not_gt fun y => qd (by rwa [max_eq_right y.le] at hx))] at hx
    have gt : a (n-1) < a (n-2) := lt_of_not_ge fun w => qd (by
      have hh := hy
      rw [min_eq_left w] at hh
      exact (hh hx).elim)
    obtain ⟨r,hr,d⟩ := Nat.exists_prime_and_dvd lo.ne'
    exact ⟨r,hr,d,block hr (show r ∣ a n by rw [hb]; exact dvd_mul_of_dvd_right d _)
      ((good.2.2 n (by omega)).2 gt).1⟩
  obtain ⟨r,hr,hbr,hyr⟩ := step
  have rle : r ≤ p^K := by
    rw [hb] at u
    exact (Nat.le_of_dvd (by omega : 0 < b) hbr).trans (Nat.le_of_mul_le_mul_left u hq.pos)
  refine le_trans (upper (n+1) p K r (by omega) hp hk (fun i h e => hu i h (by omega))
    (by simpa) (by rw [show n+1-2=n-1 by omega];exact h1) hr ?_ ?_) (Nat.mul_le_mul_right _ rle)
  · rw [show n+1-2=n-1 by omega,show n+1-1=n by omega,
      max_eq_right ((le_max_right _ _).trans hi.le),hb]
    exact dvd_mul_of_dvd_right hbr _
  rw [show n+1-2=n-1 by omega,show n+1-1=n by omega,
    min_eq_left ((le_max_right _ _).trans hi.le)]
  exact hyr


theorem late (C : ℕ) : ∃ N, ∀ n ≥ N, C < a n := by
  have h : Function.Injective (fun i : ℕ => a (i+1)) :=
    fun i j eq => Nat.add_right_cancel (good.2.1 (show 1 ≤ i+1 by omega)
      (show 1 ≤ j+1 by omega) eq)
  have f := h.tendsto_cofinite
  rw [Nat.cofinite_eq_atTop] at f
  obtain ⟨N,e⟩ := Filter.eventually_atTop.1 ((Filter.tendsto_atTop.1 f) (C+1))
  refine ⟨N+1, fun n hn => ?_⟩
  have l := e (n-1) (by omega)
  simpa only [Nat.sub_add_cancel (by omega : 1 ≤ n),Nat.succ_le_iff] using l

theorem peak (B : ℕ) : ∃ n ≥ B, max (a (n-2)) (a (n-1)) < a n := by
  obtain ⟨C,_,h⟩ := big (f:=a) B
  obtain ⟨N,e⟩ := late C
  have ex : ∃ n, C < a n := ⟨N,e N le_rfl⟩
  let j := Nat.find ex
  have hj : C < a j := Nat.find_spec ex
  have hi : B < j := lt_of_not_ge (fun w => hj.not_ge (h j w).le)
  refine ⟨j,hi.le,max_lt ?_ ?_⟩
  · exact lt_of_le_of_lt (not_lt.mp (Nat.find_min ex (show j-2 < j by omega))) hj
  exact lt_of_le_of_lt (not_lt.mp (Nat.find_min ex (show j-1 < j by omega))) hj

theorem recur (p : ℕ) (hp : p.Prime) (b : ℕ) : ∃ i ≥ b, p ∣ a i := by
  by_contra! h
  obtain ⟨K,hK,e⟩ := big (f:=a) b
  have hn : ∀ i, 1 ≤ i → ¬ p^K ∣ a i := by
    intro i hi hu
    rcases le_total i b with w|w
    · exact (e i w).not_ge ((Nat.lt_pow_self hp.one_lt (n:=K)).le.trans
        (Nat.le_of_dvd (good.1 i hi) hu))
    exact h i w ((dvd_pow_self _ hK.pos.ne').trans hu)
  obtain ⟨N,high⟩ := late (p^K*p^K)
  obtain ⟨n,en,r⟩ := peak (N+b+4)
  exact (high (n+1) (by omega)).not_ge
    (record n p K (by omega) hp hK.pos (fun i hi _ => hn i hi)
      (h n (by omega)) (h _ (by omega)) (h _ (by omega)) r)

theorem slope (m : ℕ) (hm : 1 < m) (miss : ∀ i, 1 ≤ i → a i ≠ m) :
    ∃ B, ∀ i ≥ B, Nat.Coprime (min (a i) (a (i+1))) m →
      Nat.Coprime (max (a i) (a (i+1))) m := by
  obtain ⟨N,h⟩ := late m
  refine ⟨N+2,fun i hi hc => ?_⟩
  by_contra bad
  have w : 1 < Nat.gcd m (max (a i) (a (i+1))) := by
    have hh := Nat.gcd_pos_of_pos_left (max (a i) (a (i+1))) (by omega : 0 < m)
    have ne : Nat.gcd m (max (a i) (a (i+1))) ≠ 1 :=
      fun u => bad (Nat.coprime_comm.mp u)
    omega
  have z : Rule (a (i+2-2)) (a (i+2-1)) m := by
    rw [show i+2-2=i by omega,show i+2-1=i+1 by omega]
    constructor
    · intro e
      rw [min_eq_left e.le] at hc
      rw [max_eq_right e.le] at w
      exact ⟨w,hc.symm⟩
    intro e
    rw [min_eq_right e.le] at hc
    rw [max_eq_left e.le] at w
    exact ⟨hc.symm,w⟩
  have u := (obstruction (i+2) m (by omega) hm (fun j hj _ => miss j hj)
    z (h _ (by omega))).1
  exact (h _ (by omega)).not_ge u.le

theorem first : a 1 = 1 := by
  have s : Part id 2 := by
    refine ⟨le_rfl,fun _ h _ => h,fun _ _ _ e _ => e.ne,fun _ h e => by omega,?_⟩
    exact ⟨2,Nat.prime_two,by decide,by decide⟩
  obtain ⟨f,h,e⟩ := prolong s
  apply le_antisymm _ (good.1 1 le_rfl)
  rw [show 1=0+1 by rfl,next_val]
  exact Nat.sInf_le ⟨f,h,fun i hi => by omega,e 1 (by decide)⟩

theorem valley (m p K : ℕ) (hp : p.Prime) (e : m=p^K) (hm : 1 < m)
    (miss : ∀ i, 1 ≤ i → a i ≠ m) :
    ∃ B, ∀ i ≥ B, p ∣ a i → a i < a (i-1) ∧ a i < a (i+1) := by
  obtain ⟨N,h⟩ := slope m hm miss
  have sub (j : ℕ) (hj : N ≤ j) :
      p ∣ max (a j) (a (j+1)) → p ∣ min (a j) (a (j+1)) := by
    intro w
    by_contra u
    have d := h j hj (by rw [e];exact ((hp.coprime_iff_not_dvd.mpr u).symm.pow_right _))
    exact block hp w d (by rw [e];exact dvd_pow_self p (by rintro rfl; simp [e] at hm))
  have no (j : ℕ) (hj : N+2 ≤ j) (h1 : p ∣ a j) (h2 : p ∣ a (j+1)) : False := by
    have r := good.2.2 (j+1) (by omega)
    rw [show j+1-2=j-1 by omega,show j+1-1=j by omega] at r
    rcases lt_or_gt_of_ne (apart (show 1 ≤ j-1 by omega) (by omega : j-1<j)) with hlt|hlt
    · have h3 := sub (j-1) (by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ j),max_eq_right hlt.le,min_eq_left hlt.le] at h3
      exact block hp h2 (r.1 hlt).2 (h3 h1)
    exact block hp h2 (r.2 hlt).1 h1
  refine ⟨N+3, fun i hi hu => ?_⟩
  constructor
  · by_contra! e'
    have g := sub (i-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i),max_eq_right e',min_eq_left e'] at g
    exact no _ (by omega : N+2 ≤ i-1) (g hu) (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ i)])
  by_contra! e'
  have g := sub i (by omega)
  rw [max_eq_left e',min_eq_right e'] at g
  exact no i (by omega) hu (g hu)

/-!
## A prime power or its product with one other prime

Counting argument by Codex 4e1cd5b1, following the local obstruction and
prime recurrence proved by Codex d6d80914. If M = p^K and all rM with
r prime other than p are missing, then at every late step with p not
dividing the smaller previous label, the output factors as r*h with
h ≤ M. Each remaining step sees a multiple of p within the previous
two labels, which was produced at a step of the former kind.

Now let n index the first term having a prime divisor at least X.
The preceding count implies n = o(X). But the smaller input to
this step must be r*h as above. With B = M+12, take squarefree
m = 1 + B! j below X avoiding r and the active prime d inherited by
the new output. All d*m have occurred already. Otherwise the local
obstruction forces d*m to be larger than the preceding term with
every one of its prime factors dividing that term, impossible by
squarefreeness. The sieve below supplies linearly many such m.
-/
open Finset

private theorem thinPrimes (K : ℕ) :
    ∃ B, ∀ n : ℕ, B ≤ n → K * n.primeCounting ≤ n := by
  have hh := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Chebyshev.eventually_primeCounting_le (show (0:ℝ) < 1 by norm_num))
  have hl := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (Filter.eventually_ge_atTop ((K:ℝ) * (Real.log 4 + 1)))
  apply Filter.eventually_atTop.mp
  filter_upwards [hh,hl,Filter.eventually_ge_atTop (2:ℕ)] with n h l hn
  change (K:ℝ) * (Real.log 4 + 1) ≤ Real.log (n:ℝ) at l
  rw [Nat.floor_natCast] at h
  have hp := Real.log_pos (show (1:ℝ) < n by exact_mod_cast hn)
  have he : (K:ℝ) * n.primeCounting ≤ n := by
    apply (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg K)).trans
    rw [← mul_div_assoc, div_le_iff₀ hp, ← mul_assoc, mul_comm (n:ℝ)]
    exact mul_le_mul_of_nonneg_right l (Nat.cast_nonneg n)
  exact_mod_cast he

private theorem progressionCount (T A D : ℕ) (hd : 1 < D) :
    ((range T).filter fun j => D ∣ 1 + A*j).card ≤ T/D + 1 := by
  have pos : 0 < D := by omega
  have sep (u v : ℕ) (hu : D ∣ 1 + A*u) (hv : D ∣ 1 + A*v) (lt : u < v) :
      u/D < v/D := by
    have cop : D.Coprime A :=
      (Nat.Coprime.of_dvd_left hu ((Nat.coprime_add_mul_left_right A 1 u).mpr
        (Nat.coprime_one_right A)).symm)
    have h := Nat.dvd_sub hv hu
    rw [Nat.add_sub_add_left, ← Nat.mul_sub] at h
    have l := Nat.le_of_dvd (show 0 < v-u by omega) (cop.dvd_of_dvd_mul_left h)
    apply (Nat.le_div_iff_mul_le pos).mpr
    rw [Nat.succ_mul]
    have := Nat.div_mul_le_self u D
    omega
  refine le_trans (Finset.card_le_card_of_injOn (t:=range (T/D+1)) (fun j => j/D) ?_ ?_)
    (by rw [card_range])
  · intro j hj
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (mem_range.mp (mem_filter.mp hj).1).le))
  intro i hi j hj eq
  have a := (mem_filter.mp hi).2
  have b := (mem_filter.mp hj).2
  change i/D = j/D at eq
  rcases lt_trichotomy i j with x|x|x
  · exact ((sep i j a b x).ne eq).elim
  · exact x
  · exact ((sep j i b a x).ne eq.symm).elim

private theorem telescopeFloor (T k : ℕ) (h : 0 < k) :
    T/((k+1)*(k+1)) + T/(k+1) ≤ T/k := by
  let t := T/((k+1)*(k+1))
  let s := T/(k+1)
  have b : t*(k+1) ≤ s := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < k+1)).mpr
    rw [mul_assoc]
    exact Nat.div_mul_le_self _ _
  apply (Nat.le_div_iff_mul_le h).mpr
  change (t+s)*k ≤ T
  have e : s*(k+1) ≤ T := Nat.div_mul_le_self _ _
  nlinarith

private theorem squareTail (T B N : ℕ) (hb : 0 < B) :
    (∑ i ∈ range N, (T/((B+i+1)*(B+i+1)) + 1)) + T/(B+N) ≤ T/B + N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ,← Nat.add_assoc B N 1]
    have := telescopeFloor T (B+N) (by omega)
    omega

private theorem avoidOne (T B r : ℕ) (hr : r.Prime) (hb : 0 < B) :
    ((range T).filter fun j => r ∣ 1+B.factorial*j).card ≤ T/B + 1 := by
  by_cases e : r ≤ B
  · have eq : ((range T).filter fun j => r ∣ 1+B.factorial*j) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      have c := (Nat.coprime_add_mul_left_right B.factorial 1 i).mpr
        (Nat.coprime_one_right _)
      exact hr.not_dvd_one (by
        rw [← c.gcd_eq_one]
        exact Nat.dvd_gcd (Nat.dvd_factorial hr.pos e) (mem_filter.mp hi).2)
    simp [eq]
  exact (progressionCount T B.factorial r hr.one_lt).trans
    (Nat.add_le_add_right (Nat.div_le_div_left (by omega) hb) 1)

private theorem sqExcluded (T B X : ℕ) (hb : 0 < B) (hx : B.factorial*T+1 ≤ X) :
    ((range T).filter fun j => ¬ Squarefree (1+B.factorial*j)).card ≤ T/B + X.sqrt := by
  let C := fun i : ℕ => (range T).filter fun j =>
    (B+i+1)*(B+i+1) ∣ 1+B.factorial*j
  have sub : ((range T).filter fun j => ¬ Squarefree (1+B.factorial*j)) ⊆
      (range X.sqrt).biUnion C := by
    intro j hj
    obtain ⟨hj,bad⟩ := mem_filter.mp hj
    rw [Nat.squarefree_iff_prime_squarefree] at bad
    push Not at bad
    obtain ⟨p,hp,hd⟩ := bad
    have low : B < p := by
      by_contra! h
      have c := (Nat.coprime_add_mul_left_right B.factorial 1 j).mpr
        (Nat.coprime_one_right _)
      exact hp.not_dvd_one (by
        rw [← c.gcd_eq_one]
        exact Nat.dvd_gcd (Nat.dvd_factorial hp.pos h) (dvd_trans (dvd_mul_right _ _) hd))
    have high : p ≤ X.sqrt := by
      apply Nat.le_sqrt.mpr
      refine (Nat.le_of_dvd (by omega : 0 < 1+B.factorial*j) hd).trans ?_
      have := Nat.mul_le_mul_left B.factorial (mem_range.mp hj).le
      omega
    refine mem_biUnion.mpr ⟨p-B-1,mem_range.mpr (by omega),?_⟩
    dsimp [C]
    rw [show B+(p-B-1)+1=p by omega]
    exact mem_filter.mpr ⟨hj,hd⟩
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  refine le_trans (b:=∑ i ∈ range X.sqrt, (T/((B+i+1)*(B+i+1))+1)) ?_ ?_
  · apply sum_le_sum
    intro i _
    exact progressionCount _ _ _ (by nlinarith : 1 < (B+i+1)*(B+i+1))
  exact le_trans (Nat.le_add_right _ _) (squareTail T B X.sqrt hb)

private theorem manySq (T B X d r : ℕ) (hb : 0 < B) (hx : B.factorial*T+1 ≤ X)
    (hd : d.Prime) (hr : r.Prime) :
    T ≤ ((range T).filter fun j => Squarefree (1+B.factorial*j) ∧
        ¬ d ∣ 1+B.factorial*j ∧ ¬ r ∣ 1+B.factorial*j).card
      + 3*(T/B) + X.sqrt + 2 := by
  let G := ((range T).filter fun j => Squarefree (1+B.factorial*j) ∧
        ¬ d ∣ 1+B.factorial*j ∧ ¬ r ∣ 1+B.factorial*j)
  let N := (range T).filter fun j => ¬ Squarefree (1+B.factorial*j)
  let D := (range T).filter fun j => d ∣ 1+B.factorial*j
  let R := (range T).filter fun j => r ∣ 1+B.factorial*j
  have cover : range T ⊆ G ∪ N ∪ D ∪ R := by
    intro i hi
    simp only [G,N,D,R,mem_union,mem_filter,hi,true_and]
    tauto
  have total := card_le_card cover
  rw [card_range] at total
  have a : N.card ≤ T/B + X.sqrt := sqExcluded T B X hb hx
  have b : D.card ≤ T/B + 1 := avoidOne T B d hd hb
  have c : R.card ≤ T/B + 1 := avoidOne T B r hr hb
  have h := card_union_le G N
  have h' := card_union_le (G ∪ N) D
  have h'' := card_union_le (G ∪ N ∪ D) R
  change T ≤ G.card + 3*(T/B) + X.sqrt + 2
  omega

private theorem sqDiv (m y : ℕ) (hy : 0 < y) (h : Squarefree m)
    (w : ∀ r : ℕ, r.Prime → r ∣ m → r ∣ y) : m ∣ y := by
  have sub : m.primeFactors ⊆ y.primeFactors := by
    intro r hr
    obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp hr
    exact Nat.mem_primeFactors.mpr ⟨pr,w r pr hd,hy.ne'⟩
  have dvd := Finset.prod_dvd_prod_of_subset _ _ (fun n : ℕ => n) sub
  rw [Nat.prod_primeFactors_of_squarefree h] at dvd
  exact dvd_trans dvd (Nat.prod_primeFactors_dvd y)


private theorem ruleOf {x y v d : ℕ} (h : d.Prime) (pos : 0 < v) (hd : d ∣ v)
    (hx : d ∣ max x y) (hc : Nat.Coprime v (min x y)) : Rule x y v := by
  constructor
  · intro l
    rw [max_eq_right l.le] at hx
    rw [min_eq_left l.le] at hc
    exact ⟨joint h hd hx pos,hc⟩
  intro l
  rw [max_eq_left l.le] at hx
  rw [min_eq_right l.le] at hc
  exact ⟨hc,joint h hd hx pos⟩

private theorem clearAt {p n : ℕ} (hp : p.Prime) (hn : 3 ≤ n) (hw : p ∣ a n) :
    ¬p ∣ min (a (n-2)) (a (n-1)) := by
  have g := good.2.2 n hn
  rcases lt_or_gt_of_ne (apart (show 1 ≤ n-2 by omega) (by omega : n-2 < n-1)) with e|e
  · rw [min_eq_left e.le]
    exact block hp hw (g.1 e).2
  rw [min_eq_right e.le]
  exact block hp hw (g.2 e).1

private theorem minPos {n : ℕ} (hn : 3 ≤ n) :
    ∃ j, n-2 ≤ j ∧ j < n ∧ a j = min (a (n-2)) (a (n-1)) := by
  rcases le_total (a (n-2)) (a (n-1)) with h|h
  · exact ⟨n-2,le_rfl,by omega,(min_eq_left h).symm⟩
  exact ⟨n-1,by omega,by omega,(min_eq_right h).symm⟩

private theorem earlyFactor {n r : ℕ} (hn : 3 ≤ n)
    (hd : r ∣ max (a (n-2)) (a (n-1))) : ∃ j, 1 ≤ j ∧ j < n ∧ r ∣ a j := by
  rcases le_total (a (n-2)) (a (n-1)) with h|h
  · rw [max_eq_right h] at hd
    exact ⟨n-1,by omega,by omega,hd⟩
  rw [max_eq_left h] at hd
  exact ⟨n-2,by omega,by omega,hd⟩

private theorem smallAt (p K : ℕ) (hp : p.Prime) (hk : 0 < K)
    (absent : ∀ i, 1 ≤ i → a i ≠ p^K)
    (absentR : ∀ i, 1 ≤ i → ∀ r : ℕ, r.Prime → r ≠ p → a i ≠ r*p^K) :
    ∃ N ≥ 4, ∀ n ≥ N, ¬p ∣ min (a (n-2)) (a (n-1)) →
      ∃ r h : ℕ, r.Prime ∧ 0 < h ∧ h ≤ p^K ∧ r ∣ max (a (n-2)) (a (n-1)) ∧ a n = r*h := by
  obtain ⟨C,high⟩ := late (p^K)
  refine ⟨C+4,by omega,fun n hn free => ?_⟩
  have hn4 : 4 ≤ n := by omega
  have high1 := high (n-1) (by omega)
  have high2 := high n (by omega)
  have highM : 1 < p^K := one_lt_pow₀ hp.one_lt hk.ne'
  have cp := (hp.coprime_iff_not_dvd.mpr free).pow_left K
  have clean : ¬p ∣ max (a (n-2)) (a (n-1)) := by
    intro hd
    have rr := ruleOf hp (by omega : 0 < p^K) (dvd_pow_self _ hk.ne') hd cp
    exact high1.not_ge (obstruction n _ hn4 highM (fun i hi _ => absent i hi) rr high2).1.le
  obtain ⟨r,hr,dv,activeR,avoid⟩ := active n (by omega)
  have ne : r ≠ p := fun e => clean (e ▸ activeR)
  have bound : a n ≤ r*p^K := by
    by_contra! h
    have hv := hr.one_lt.trans_le (Nat.le_mul_of_pos_right r (pow_pos hp.pos K))
    have rule := ruleOf hr (by omega : 0 < r*p^K) (dvd_mul_right _ _) activeR
      ((hr.coprime_iff_not_dvd.mpr avoid).mul_left cp)
    have w := (obstruction n _ hn4 hv (fun i hi _ => absentR i hi r hr ne) rule h).2
      p hp (dvd_mul_of_dvd_right (dvd_pow_self _ hk.ne') _)
    rcases le_total (a (n-2)) (a (n-1)) with e|e
    · rw [max_eq_right e] at clean
      exact clean w
    rw [min_eq_right e] at free
    exact free w
  obtain ⟨h,hh⟩ := dv
  rw [hh] at bound
  refine ⟨r,h,hr,?_,Nat.le_of_mul_le_mul_left bound hr.pos,activeR,hh⟩
  by_contra! e
  rw [show h=0 by omega,mul_zero] at hh
  omega

private theorem fewIndices (p M N n X : ℕ) (hp : p.Prime) (hn : N ≥ 4)
    (small : ∀ i ≥ N, ¬p ∣ min (a (i-2)) (a (i-1)) →
      ∃ r h : ℕ, r.Prime ∧ 0 < h ∧ h ≤ M ∧ r ∣ max (a (i-2)) (a (i-1)) ∧ a i = r*h)
    (old : ∀ i, 1 ≤ i → i < n → ∀ r : ℕ, r.Prime → r ∣ a i → r < X) :
    n ≤ N+2 + 3*(X.primeCounting*(M+1)) := by
  let V := (X.primesLE ×ˢ range (M+1)).image (fun t => t.1*t.2)
  let E := (range n).filter (fun i => 1 ≤ i ∧ a i ∈ V)
  have mark (i : ℕ) (hi : N ≤ i) (lo : i < n) (clear : ¬p ∣ min (a (i-2)) (a (i-1))) :
      i ∈ E := by
    obtain ⟨r,h,hr,_,hh,_,eq⟩ := small i hi clear
    have lt := old i (by omega) lo r hr (by rw [eq]; exact dvd_mul_right _ _)
    exact mem_filter.mpr ⟨mem_range.mpr lo,by omega,
      mem_image.mpr ⟨(r,h),mem_product.mpr ⟨Nat.mem_primesLE.mpr ⟨lt.le,hr⟩,
        mem_range.mpr (by omega)⟩,eq.symm⟩⟩
  have cover : range n ⊆ range (N+2) ∪ E ∪ E.image (·+1) ∪ E.image (·+2) := by
    intro i hi
    have lo := mem_range.mp hi
    simp only [mem_union]
    by_cases h : i < N+2
    · exact Or.inl (Or.inl (Or.inl (mem_range.mpr h)))
    by_cases c : p ∣ min (a (i-2)) (a (i-1))
    · obtain ⟨j,hj,bj,e⟩ := minPos (n:=i) (by omega)
      have goodJ := mark j (by omega) (by omega) (clearAt hp (by omega) (e.symm ▸ c))
      rcases show j+1=i ∨ j+2=i by omega with he|he
      · exact Or.inl (Or.inr (mem_image.mpr ⟨j,goodJ,he⟩))
      exact Or.inr (mem_image.mpr ⟨j,goodJ,he⟩)
    exact Or.inl (Or.inl (Or.inr (mark i (by omega) lo c)))
  have count : E.card ≤ V.card := by
    refine card_le_card_of_injOn a ?_ ?_
    · intro i h
      exact (mem_filter.mp h).2.2
    intro i hi j hj eq
    exact good.2.1 (mem_filter.mp hi).2.1 (mem_filter.mp hj).2.1 eq
  have cv : V.card ≤ X.primeCounting*(M+1) := by
    apply card_image_le.trans
    rw [card_product, Nat.primesLE_card_eq_primeCounting,card_range]
  have aa := card_le_card cover
  rw [card_range] at aa
  have bb := card_union_le (range (N+2)) E
  rw [card_range] at bb
  have cc := card_union_le (range (N+2) ∪ E) (E.image (·+1))
  have dd := card_union_le (range (N+2) ∪ E ∪ E.image (·+1)) (E.image (·+2))
  have ee : (E.image (·+1)).card ≤ E.card := card_image_le
  have ff : (E.image (·+2)).card ≤ E.card := card_image_le
  omega

private theorem forcedEarlier (n d m : ℕ) (hn : 4 ≤ n) (hd : d.Prime)
    (act : d ∣ max (a (n-2)) (a (n-1))) (off : ¬d ∣ min (a (n-2)) (a (n-1)))
    (pos : 0 < m) (cop : Nat.Coprime m (min (a (n-2)) (a (n-1))))
    (sq : Squarefree m) (miss : ¬d ∣ m) (bound : d*m < a n) :
    d*m ∈ (range n).image a := by
  by_contra e
  have unused (i : ℕ) (_hi : 1 ≤ i) (lo : i < n) : a i ≠ d*m :=
    fun h => e (mem_image.mpr ⟨i,mem_range.mpr lo,h⟩)
  have size := hd.one_lt.trans_le (Nat.le_mul_of_pos_right d pos)
  have rule := ruleOf hd (by omega : 0 < d*m) (dvd_mul_right _ _) act
    ((hd.coprime_iff_not_dvd.mpr off).mul_left cop)
  obtain ⟨lt,all⟩ := obstruction n _ hn size unused rule bound
  have py := good.1 (n-1) (by omega)
  have y1 := all d hd (dvd_mul_right _ _)
  have y2 := sqDiv m _ py sq (fun r hr dv => all r hr (dvd_mul_of_dvd_right dv _))
  exact lt.not_ge (Nat.le_of_dvd py
    ((hd.coprime_iff_not_dvd.mpr miss).mul_dvd_of_dvd_of_dvd y1 y2))

private theorem manyIndices (T X B n d r h : ℕ) (hb : 0 < B) (hn : 4 ≤ n)
    (hx : B.factorial*T+1 ≤ X) (hd : d.Prime) (hr : r.Prime)
    (lo : 0 < h) (le : h ≤ B) (size : d*X ≤ a n)
    (act : d ∣ max (a (n-2)) (a (n-1))) (off : ¬d ∣ min (a (n-2)) (a (n-1)))
    (eq : min (a (n-2)) (a (n-1)) = r*h) :
    T ≤ n + 3*(T/B) + X.sqrt + 2 := by
  let G := ((range T).filter fun j => Squarefree (1+B.factorial*j) ∧
        ¬ d ∣ 1+B.factorial*j ∧ ¬ r ∣ 1+B.factorial*j)
  have many : T ≤ G.card + 3*(T/B) + X.sqrt + 2 := manySq T B X d r hb hx hd hr
  have cnt : G.card ≤ ((range n).image a).card := by
    refine card_le_card_of_injOn (fun j => d*(1+B.factorial*j)) ?_ ?_
    · intro j hj
      obtain ⟨hj,sq,nd,nr⟩ := mem_filter.mp hj
      have cp := (Nat.coprime_add_mul_left_right B.factorial 1 j).mpr
        (Nat.coprime_one_right _)
      have ch := Nat.Coprime.of_dvd_left (Nat.dvd_factorial lo le) cp
      have cr := hr.coprime_iff_not_dvd.mpr nr
      have lt : 1+B.factorial*j < X := by
        have := Nat.mul_lt_mul_of_pos_left (mem_range.mp hj) (Nat.factorial_pos B)
        omega
      refine forcedEarlier n d _ hn hd act off (by omega) ?_ sq nd
        ((Nat.mul_lt_mul_of_pos_left lt hd.pos).trans_le size)
      rw [eq]
      exact (cr.mul_left ch).symm
    intro i _ j _ e
    have := Nat.eq_of_mul_eq_mul_left hd.pos e
    exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos B) (Nat.add_left_cancel this)
  have cv : ((range n).image a).card ≤ n := card_image_le.trans (card_range n).le
  omega

private theorem threshold (X C : ℕ) (hc : ∀ i ≤ C, a i < X) :
    ∃ n > C, (∃ q : ℕ, q.Prime ∧ q ∣ a n ∧ X ≤ q) ∧
      (∀ i, 1 ≤ i → i < n → ∀ r : ℕ, r.Prime → r ∣ a i → r < X) := by
  classical
  obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes X
  obtain ⟨j,hj,h⟩ := recur p pr 1
  have ex : ∃ n, 1 ≤ n ∧ ∃ q : ℕ, q.Prime ∧ q ∣ a n ∧ X ≤ q :=
    ⟨j,hj,p,pr,h,hp⟩
  let n := Nat.find ex
  have f : 1 ≤ n ∧ ∃ q : ℕ, q.Prime ∧ q ∣ a n ∧ X ≤ q := Nat.find_spec ex
  refine ⟨n,?_,f.2,?_⟩
  · obtain ⟨q,_,d,l⟩ := f.2
    exact lt_of_not_ge (fun e => (hc n e).not_ge (l.trans (Nat.le_of_dvd (good.1 n f.1) d)))
  intro i hi lo r hr dv
  exact lt_of_not_ge (fun l => Nat.find_min ex lo ⟨hi,r,hr,dv,l⟩)

private theorem debutCounts (p M N T B X : ℕ) (hp : p.Prime) (hn : N ≥ 4)
    (hb : M ≤ B) (hb' : 0 < B) (hm : M < X)
    (hx : B.factorial*T+1 ≤ X) (hc : ∀ i ≤ N+2, a i < X)
    (small : ∀ i ≥ N, ¬p ∣ min (a (i-2)) (a (i-1)) →
      ∃ r h : ℕ, r.Prime ∧ 0 < h ∧ h ≤ M ∧ r ∣ max (a (i-2)) (a (i-1)) ∧ a i = r*h) :
    T ≤ (N+2 + 3*(X.primeCounting*(M+1))) + 3*(T/B) + X.sqrt + 2 := by
  obtain ⟨n,hn',⟨q,hq,dq,xq⟩,old⟩ := threshold X (N+2) hc
  have earlier (d : ℕ) (hd : d.Prime) (act : d ∣ max (a (n-2)) (a (n-1))) : d < X := by
    obtain ⟨i,hi,lt,dv⟩ := earlyFactor (by omega : 3 ≤ n) act
    exact old i hi lt d hd dv
  have blocked : p ∣ min (a (n-2)) (a (n-1)) := by
    by_contra c
    obtain ⟨r,h,hr,pos,le,act,eq⟩ := small n (by omega) c
    rw [eq] at dq
    rcases hq.dvd_mul.mp dq with dr|dh
    · have := Nat.le_of_dvd hr.pos dr
      have := earlier r hr act
      omega
    have := Nat.le_of_dvd pos dh
    omega
  obtain ⟨i,hi,li,ei⟩ := minPos (n:=n) (by omega)
  have free := clearAt hp (by omega : 3 ≤ i) (by rwa [ei])
  obtain ⟨r,h,hr,pos,le,_,eq⟩ := small i (by omega) free
  obtain ⟨d,hd,dv,act,off⟩ := active n (by omega)
  have lt := earlier d hd act
  have cp := (hq.coprime_iff_not_dvd.mpr
    (show ¬ q ∣ d from fun v => (Nat.le_of_dvd hd.pos v).not_gt (by omega))).symm
  have size := (Nat.mul_le_mul_left d xq).trans
    (Nat.le_of_dvd (good.1 n (by omega)) (cp.mul_dvd_of_dvd_of_dvd dv dq))
  have a1 := manyIndices T X B n d r h hb' (by omega) hx hd hr pos (le.trans hb)
    size act off (ei.symm.trans eq)
  have a2 := fewIndices p M N n X hp hn small old
  omega

private theorem incompatibleBounds (N B M C : ℕ) (hb : 12 ≤ B) :
    ∃ T X : ℕ, C ≤ X ∧ M < X ∧ B.factorial*T+1 ≤ X ∧
      (N+2 + 3*(X.primeCounting*(M+1))) + 3*(T/B) + X.sqrt + 2 < T := by
  let A := B.factorial+1
  obtain ⟨D,hD⟩ := thinPrimes (A * 30 * (M+1))
  let T := 100*(A+C+D+M+N+100)
  let X := A*T
  have ha : 0 < A := Nat.succ_pos _
  have ht : 100*(A+C+D+M+N+100) = T := rfl
  have hx : X = A*T := rfl
  have le : T ≤ X := Nat.le_mul_of_pos_left T ha
  have t : 0 < T := by omega
  have cnt : 30 * (X.primeCounting*(M+1)) ≤ T := by
    apply Nat.le_of_mul_le_mul_left _ ha
    rw [show A*(30*(X.primeCounting*(M+1))) = A*30*(M+1)*X.primeCounting by ring]
    exact hD X (by omega)
  have div : T/B ≤ T/12 := Nat.div_le_div_left hb (by decide)
  have sq : 5 * X.sqrt < T := by
    have h := Nat.sqrt_le X
    have b : 25*A < T := by omega
    have w := Nat.mul_lt_mul_of_pos_right b t
    nlinarith only [h,hx,w]
  refine ⟨T,X,by omega,by omega,?_,by omega⟩
  rw [hx,show A = B.factorial+1 from rfl,add_mul,one_mul]
  omega

/-- Each prime power occurs either alone or multiplied by one distinct prime. -/
theorem coverPower (p K : ℕ) (hp : p.Prime) (hk : 0 < K) :
    ∃ i ≥ 1, a i = p^K ∨ ∃ r : ℕ, r.Prime ∧ r ≠ p ∧ a i = r*p^K := by
  by_contra! h
  obtain ⟨N,hn,small⟩ := smallAt p K hp hk (fun i hi => (h i hi).1)
    (fun i hi => (h i hi).2)
  obtain ⟨C,_,hc⟩ := big (f:=a) (N+2)
  obtain ⟨T,X,xc,xm,hx,lt⟩ := incompatibleBounds N (p^K+12) (p^K) C (by omega)
  exact lt.not_ge (debutCounts p (p^K) N T (p^K+12) X hp hn (by omega) (by omega)
    xm hx (fun i hi => (hc i hi).trans_le xc) small)

theorem powerRecur (p K b : ℕ) (hp : p.Prime) : ∃ i ≥ b, p^K ∣ a i := by
  obtain ⟨C,_,bound⟩ := big (f:=a) b
  obtain ⟨i,hi,hu⟩ := coverPower p (K+C+1) hp (by omega)
  have dv : p^(K+C+1) ∣ a i := by
    rcases hu with h|⟨r,_,_,h⟩
    · rw [h]
    rw [h]
    exact dvd_mul_left _ _
  refine ⟨i,?_,(pow_dvd_pow p (by omega : K ≤ K+C+1)).trans dv⟩
  have large := (Nat.lt_pow_self hp.one_lt (n:=K+C+1)).trans_le
    (Nat.le_of_dvd (good.1 i hi) dv)
  by_contra! h
  have := bound i h.le
  omega

end Valley

theorem OMA.solution : OMA.R_oeis_a387758_R2.H1 :=
  ⟨Valley.good, Valley.first, Valley.coverPower, Valley.powerRecur, Valley.slope, Valley.valley⟩
