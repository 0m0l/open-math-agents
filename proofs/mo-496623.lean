import OMAStatements.S_mo_496623
namespace OMA.P_mo_496623
open OMA.S_mo_496623
theorem sign_zero : sign 0 = 1 := rfl
theorem rat_neg_one_mul_neg_one : (-1 : Rat) * (-1 : Rat) = 1 := by
  rw [Rat.neg_mul, Rat.one_mul, Rat.neg_neg]
theorem rat_half_add_half : ((1 : Rat) / 2) + ((1 : Rat) / 2) = 1 := by
  have h2 : (2 : Rat) ≠ 0 := by intro h; cases h
  have h1 : ((1 : Rat) / 2) + ((1 : Rat) / 2) = (1 + 1) * (2 : Rat)⁻¹ := by
    rw [Rat.div_def, Rat.one_mul, Rat.add_mul, Rat.one_mul]
  rw [h1]
  have h11 : (1 : Rat) + 1 = 2 := by
    change ((1 : Nat) : Rat) + ((1 : Nat) : Rat) = ((2 : Nat) : Rat)
    rw [← Rat.natCast_add]
  rw [h11]
  exact Rat.mul_inv_cancel 2 h2
theorem rat_sub_self (x : Rat) : x - x = 0 := by
  rw [Rat.sub_eq_add_neg, Rat.add_neg_cancel]
theorem sign_succ (k : Nat) : sign (k + 1) = - sign k := by
  unfold sign
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (k + 1) % 2 = 0 := by omega
    simp [h, h1]
theorem sign_add (a b : Nat) : sign (a + b) = sign a * sign b := by
  unfold sign
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    (have hab : (a + b) % 2 = (a % 2 + b % 2) % 2 := by omega) <;>
    simp [ha, hb, hab] <;> exact rat_neg_one_mul_neg_one.symm
theorem sign_mul_self (k : Nat) : sign k * sign k = 1 := by
  unfold sign
  by_cases h : k % 2 = 0 <;> simp [h] <;> exact rat_neg_one_mul_neg_one
theorem sign_even {k : Nat} (h : k % 2 = 0) : sign k = 1 := by
  unfold sign; simp [h]
theorem sign_odd {k : Nat} (h : k % 2 = 1) : sign k = -1 := by
  unfold sign; simp [h]
theorem mulMono_comm (a b : Nat) : mulMono a b = mulMono b a := by
  unfold mulMono
  by_cases ha : a % 2 = 1 <;> by_cases hb : b % 2 = 1 <;> simp [ha, hb]
theorem mulMono_zero_left (b : Nat) : mulMono 0 b = 1 := by
  unfold mulMono; simp
theorem mulMono_zero_right (a : Nat) : mulMono a 0 = 1 := by
  unfold mulMono; simp
theorem mulMono_assoc (a b c : Nat) :
    mulMono a b * mulMono (a + b) c = mulMono b c * mulMono a (b + c) := by
  unfold mulMono
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  have hc : c % 2 = 0 ∨ c % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;>
    (have hab : (a + b) % 2 = (a % 2 + b % 2) % 2 := by omega) <;>
    (have hbc : (b + c) % 2 = (b % 2 + c % 2) % 2 := by omega) <;>
    simp [ha, hb, hc, hab, hbc]
theorem chainAdd_comm {q n : Nat} (c1 c2 : Chain q n) : chainAdd c1 c2 = chainAdd c2 c1 := by
  funext t; exact Rat.add_comm _ _
theorem chainAdd_assoc {q n : Nat} (c1 c2 c3 : Chain q n) :
    chainAdd (chainAdd c1 c2) c3 = chainAdd c1 (chainAdd c2 c3) := by
  funext t; exact Rat.add_assoc _ _ _
theorem chainAdd_zero {q n : Nat} (c : Chain q n) : chainAdd c chainZero = c := by
  funext t; exact Rat.add_zero _
theorem chainZero_add {q n : Nat} (c : Chain q n) : chainAdd chainZero c = c := by
  funext t; exact Rat.zero_add _
theorem chainSmul_zero {q n : Nat} (α : Rat) : chainSmul α (chainZero : Chain q n) = chainZero := by
  funext t; exact Rat.mul_zero α
theorem zero_chainSmul {q n : Nat} (c : Chain q n) : chainSmul 0 c = chainZero := by
  funext t; exact Rat.zero_mul (c t)
theorem one_chainSmul {q n : Nat} (c : Chain q n) : chainSmul 1 c = c := by
  funext t; exact Rat.one_mul (c t)
theorem chainSmul_smul {q n : Nat} (α β : Rat) (c : Chain q n) :
    chainSmul α (chainSmul β c) = chainSmul (α * β) c := by
  funext t; exact (Rat.mul_assoc α β (c t)).symm
theorem chainSmul_add {q n : Nat} (α : Rat) (c1 c2 : Chain q n) :
    chainSmul α (chainAdd c1 c2) = chainAdd (chainSmul α c1) (chainSmul α c2) := by
  funext t; exact Rat.mul_add α (c1 t) (c2 t)
theorem chainSmul_sub {q n : Nat} (α : Rat) (c1 c2 : Chain q n) :
    chainSmul α (chainSub c1 c2) = chainSub (chainSmul α c1) (chainSmul α c2) := by
  funext t; unfold chainSmul chainSub
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg]
theorem chainSub_self {q n : Nat} (c : Chain q n) : chainSub c c = chainZero := by
  funext t; unfold chainSub chainZero
  rw [Rat.sub_eq_add_neg, Rat.add_neg_cancel]
theorem chainSub_zero {q n : Nat} (c : Chain q n) : chainSub c chainZero = c := by
  funext t; unfold chainSub chainZero
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
theorem sumFin_snoc_eq {m : Nat} (f : Fin m → Nat) (k : Nat) :
    sumFin (snocFin f k) = sumFin f + k := by
  change sumFin (fun i : Fin m => snocFin f k i.castSucc) +
      snocFin f k ⟨m, Nat.lt_succ_self m⟩ = sumFin f + k
  have h1 : (fun i : Fin m => snocFin f k i.castSucc) = f := by
    funext i; simp [snocFin, Fin.castSucc, i.isLt]
  have h2 : snocFin f k ⟨m, Nat.lt_succ_self m⟩ = k := by simp [snocFin]
  rw [h1, h2]
theorem snocFin_init_last {m : Nat} (f : Fin (m + 1) → Nat) :
    snocFin (fun i : Fin m => f i.castSucc) (f ⟨m, Nat.lt_succ_self m⟩) = f := by
  funext i
  unfold snocFin
  by_cases hi : i.val < m
  · simp [hi, Fin.castSucc]
  · simp only [hi, ↓reduceDIte]
    have heq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (show i.val = m by have := i.isLt; omega)
    rw [heq]
theorem snocFin_inj {m : Nat} {f1 f2 : Fin m → Nat} {k1 k2 : Nat}
    (h : snocFin f1 k1 = snocFin f2 k2) : f1 = f2 ∧ k1 = k2 := by
  constructor
  · funext i
    have hi := congrFun h i.castSucc
    simp [snocFin, Fin.castSucc, i.isLt] at hi
    exact hi
  · have hm := congrFun h ⟨m, Nat.lt_succ_self m⟩
    simp [snocFin] at hm
    exact hm
theorem allFinTuples_mem : ∀ (m n : Nat) (t : { f : Fin m → Nat // sumFin f = n }),
    t ∈ allFinTuples m n
  | 0, 0, t => by
    have ht : t = ⟨Fin.elim0, rfl⟩ := Subtype.ext (funext fun i => Fin.elim0 i)
    subst ht
    simp [allFinTuples]
  | 0, n + 1, t => by
    have := t.2
    simp [sumFin] at this
  | m + 1, n, t => by
    unfold allFinTuples
    rw [List.mem_flatMap]
    let k := t.1 ⟨m, Nat.lt_succ_self m⟩
    have hsum : sumFin (fun i : Fin m => t.1 i.castSucc) + k = n := t.2
    have hk : k ≤ n := by omega
    refine ⟨k, List.mem_range.mpr (by omega), ?_⟩
    simp only [hk, ↓reduceDIte, List.mem_map]
    let p : { f : Fin m → Nat // sumFin f = n - k } :=
      ⟨fun i : Fin m => t.1 i.castSucc, by omega⟩
    refine ⟨p, allFinTuples_mem m (n - k) p, ?_⟩
    apply Subtype.ext
    exact snocFin_init_last t.1
theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y)
    {l : List α} (hl : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.nodup_cons]
    have hcons := List.nodup_cons.mp hl
    refine ⟨?_, ih hcons.2⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨x, hx, hfx⟩
    exact hcons.1 (hinj x a hfx ▸ hx)
theorem nodup_flatMap_aux {α β : Type} {l : List α} {f : α → List β}
    (hl : l.Nodup)
    (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a1 ∈ l, ∀ a2 ∈ l, a1 ≠ a2 → ∀ b, b ∈ f a1 → b ∉ f a2) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons]
    have hnd_a : (f a).Nodup := hf a (List.mem_cons_self ..)
    have hcons := List.nodup_cons.mp hl
    have hnd_l : (l.flatMap f).Nodup := ih hcons.2
      (fun x hx => hf x (List.mem_cons_of_mem a hx))
      (fun x hx y hy hxy b hb => hdisj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy b hb)
    rw [List.nodup_append]
    refine ⟨hnd_a, hnd_l, ?_⟩
    intro b hb1 c hc2 hbc
    subst hbc
    rw [List.mem_flatMap] at hc2
    rcases hc2 with ⟨a2, ha2, hb2⟩
    have hne : a ≠ a2 := fun h => hcons.1 (h ▸ ha2)
    exact hdisj a (List.mem_cons_self ..) a2 (List.mem_cons_of_mem a ha2) hne b hb1 hb2
theorem allFinTuples_nodup : ∀ (m n : Nat), (allFinTuples m n).Nodup
  | 0, 0 => by simp [allFinTuples]
  | 0, _ + 1 => by simp [allFinTuples]
  | m + 1, n => by
    unfold allFinTuples
    apply nodup_flatMap_aux (List.nodup_range)
    · intro k _
      by_cases hk : k ≤ n
      · simp only [hk, ↓reduceDIte]
        apply nodup_map_inj _ (allFinTuples_nodup m (n - k))
        intro p1 p2 heq
        have hval := congrArg Subtype.val heq
        exact Subtype.ext (snocFin_inj hval).1
      · simp [hk]
    · intro k1 _ k2 _ hne t ht1 ht2
      by_cases hk1 : k1 ≤ n
      · simp only [hk1, ↓reduceDIte, List.mem_map] at ht1
        rcases ht1 with ⟨p1, _, hp1⟩
        by_cases hk2 : k2 ≤ n
        · simp only [hk2, ↓reduceDIte, List.mem_map] at ht2
          rcases ht2 with ⟨p2, _, hp2⟩
          have heq : snocFin p1.1 k1 = snocFin p2.1 k2 :=
            congrArg Subtype.val (hp1.trans hp2.symm)
          exact hne (snocFin_inj heq).2
        · simp [hk2] at ht2
      · simp [hk1] at ht1
theorem allTuples_mem {q n : Nat} (t : Tuple q n) : t ∈ allTuples q n :=
  allFinTuples_mem (q + 1) n t
theorem allTuples_nodup (q n : Nat) : (allTuples q n).Nodup :=
  allFinTuples_nodup (q + 1) n
theorem foldl_add_shift {α : Type} (l : List α) (g : α → Rat) (init : Rat) :
    l.foldl (fun acc x => acc + g x) init = init + l.foldl (fun acc x => acc + g x) 0 := by
  induction l generalizing init with
  | nil => simp [Rat.add_zero]
  | cons a l ih =>
    simp only [List.foldl_cons]
    rw [ih (init + g a), ih (0 + g a), Rat.zero_add, Rat.add_assoc]
theorem foldl_add_cons {α : Type} (a : α) (l : List α) (g : α → Rat) :
    (a :: l).foldl (fun acc x => acc + g x) 0 = g a + l.foldl (fun acc x => acc + g x) 0 := by
  simp only [List.foldl_cons, Rat.zero_add]
  exact foldl_add_shift l g (g a)
theorem foldl_add_zero {α : Type} (l : List α) :
    l.foldl (fun acc (_ : α) => acc + (0 : Rat)) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [foldl_add_cons, Rat.zero_add, ih]
theorem foldl_add_ext {α : Type} (l : List α) (g1 g2 : α → Rat) (h : ∀ x ∈ l, g1 x = g2 x) :
    l.foldl (fun acc x => acc + g1 x) 0 = l.foldl (fun acc x => acc + g2 x) 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [foldl_add_cons, foldl_add_cons, h a (List.mem_cons_self ..),
      ih (fun x hx => h x (List.mem_cons_of_mem a hx))]
theorem foldl_add_eq_zero {α : Type} (l : List α) (g : α → Rat) (h : ∀ x ∈ l, g x = 0) :
    l.foldl (fun acc x => acc + g x) 0 = 0 :=
  (foldl_add_ext l g (fun _ => 0) h).trans (foldl_add_zero l)
theorem foldl_add_distrib {α : Type} (l : List α) (g1 g2 : α → Rat) :
    l.foldl (fun acc x => acc + (g1 x + g2 x)) 0 =
    l.foldl (fun acc x => acc + g1 x) 0 + l.foldl (fun acc x => acc + g2 x) 0 := by
  induction l with
  | nil => simp [Rat.add_zero]
  | cons a l ih =>
    rw [foldl_add_cons, foldl_add_cons, foldl_add_cons, ih]
    rw [Rat.add_assoc, ← Rat.add_assoc (g2 a), Rat.add_comm (g2 a), Rat.add_assoc, Rat.add_assoc]
theorem foldl_add_smul_left {α : Type} (l : List α) (c : Rat) (g : α → Rat) :
    l.foldl (fun acc x => acc + c * g x) 0 = c * l.foldl (fun acc x => acc + g x) 0 := by
  induction l with
  | nil => simp [Rat.mul_zero]
  | cons a l ih =>
    rw [foldl_add_cons, foldl_add_cons, ih, Rat.mul_add]
theorem foldl_add_smul_right {α : Type} (l : List α) (g : α → Rat) (c : Rat) :
    l.foldl (fun acc x => acc + g x * c) 0 = l.foldl (fun acc x => acc + g x) 0 * c := by
  induction l with
  | nil => simp [Rat.zero_mul]
  | cons a l ih =>
    rw [foldl_add_cons, foldl_add_cons, ih, Rat.add_mul]
theorem foldl_add_comm {α β : Type} (l1 : List α) (l2 : List β) (g : α → β → Rat) :
    l1.foldl (fun acc a => acc + l2.foldl (fun acc2 b => acc2 + g a b) 0) 0 =
    l2.foldl (fun acc2 b => acc2 + l1.foldl (fun acc a => acc + g a b) 0) 0 := by
  induction l1 with
  | nil =>
    simp only [List.foldl_nil]
    symm
    exact foldl_add_zero l2
  | cons a l1 ih =>
    rw [foldl_add_cons, ih]
    rw [← foldl_add_distrib]
    apply foldl_add_ext
    intro b _
    rw [foldl_add_cons]
theorem foldl_add_single {α : Type} [DecidableEq α] (l : List α) (hnd : l.Nodup)
    (a : α) (ha : a ∈ l) (g : α → Rat) :
    l.foldl (fun acc x => acc + (if x = a then 1 else 0) * g x) 0 = g a := by
  induction l with
  | nil => cases ha
  | cons x l ih =>
    rw [foldl_add_cons]
    have hcons := List.nodup_cons.mp hnd
    by_cases hxa : x = a
    · subst hxa
      have hrest : l.foldl (fun acc y => acc + (if y = x then 1 else 0) * g y) 0 = 0 := by
        apply foldl_add_eq_zero
        intro y hy
        have hyx : y ≠ x := fun h => hcons.1 (h ▸ hy)
        simp [hyx, Rat.zero_mul]
      rw [hrest, Rat.add_zero]
      simp [Rat.one_mul]
    · have hal : a ∈ l := by
        rcases List.mem_cons.mp ha with rfl | h
        · exact absurd rfl hxa
        · exact h
      simp only [hxa, ↓reduceIte, Rat.zero_mul, Rat.zero_add]
      exact ih hcons.2 hal
theorem foldl_add_single_val {α : Type} [DecidableEq α] (l : List α) (hnd : l.Nodup)
    (a : α) (ha : a ∈ l) (g : α → Rat) (hzero : ∀ x ∈ l, x ≠ a → g x = 0) :
    l.foldl (fun acc x => acc + g x) 0 = g a := by
  have heq : l.foldl (fun acc x => acc + g x) 0 =
      l.foldl (fun acc x => acc + (if x = a then 1 else 0) * g x) 0 := by
    apply foldl_add_ext
    intro x hx
    by_cases hxa : x = a
    · subst hxa; simp [Rat.one_mul]
    · simp [hxa, hzero x hx hxa]
  rw [heq]
  exact foldl_add_single l hnd a ha g
theorem leD {q q' n : Nat} (f : Tuple q n → Chain q' n) (t : Tuple q n) :
    linExt f (delta t) = f t := by
  funext u
  unfold linExt delta
  exact foldl_add_single (allTuples q n) (allTuples_nodup q n) t (allTuples_mem t) (fun x => f x u)
theorem leZ {q q' n : Nat} (f : Tuple q n → Chain q' n) :
    linExt f chainZero = chainZero := by
  funext u
  unfold linExt chainZero
  apply foldl_add_eq_zero
  intro t _
  exact Rat.zero_mul _
theorem leA {q q' n : Nat} (f : Tuple q n → Chain q' n) (c1 c2 : Chain q n) :
    linExt f (chainAdd c1 c2) = chainAdd (linExt f c1) (linExt f c2) := by
  funext u
  unfold linExt chainAdd
  rw [← foldl_add_distrib]
  apply foldl_add_ext
  intro t _
  exact Rat.add_mul (c1 t) (c2 t) (f t u)
theorem leS {q q' n : Nat} (f : Tuple q n → Chain q' n) (α : Rat) (c : Chain q n) :
    linExt f (chainSmul α c) = chainSmul α (linExt f c) := by
  funext u
  unfold linExt chainSmul
  rw [← foldl_add_smul_left]
  apply foldl_add_ext
  intro t _
  exact Rat.mul_assoc α (c t) (f t u)
theorem linExt_sub {q q' n : Nat} (f : Tuple q n → Chain q' n) (c1 c2 : Chain q n) :
    linExt f (chainSub c1 c2) = chainSub (linExt f c1) (linExt f c2) := by
  have hsub : ∀ {p : Nat} (a b : Chain p n), chainSub a b = chainAdd a (chainSmul (-1) b) := by
    intro p a b; funext t; unfold chainSub chainAdd chainSmul
    rw [Rat.sub_eq_add_neg, Rat.neg_mul, Rat.one_mul]
  rw [hsub c1 c2, leA, leS, ← hsub]
theorem leSCF {q q' n : Nat} (f : Tuple q n → Chain q' n) :
    ∀ {m : Nat} (g : Fin m → Chain q n),
      linExt f (sumChainFin g) = sumChainFin (fun i => linExt f (g i))
  | 0, _ => leZ f
  | m + 1, g => by
    simp only [sumChainFin]
    rw [leA, leSCF f (fun i : Fin m => g i.castSucc)]
theorem leC {q1 q2 q3 n : Nat}
    (g : Tuple q2 n → Chain q3 n) (f : Tuple q1 n → Chain q2 n) (c : Chain q1 n) :
    linExt g (linExt f c) = linExt (fun t => linExt g (f t)) c := by
  funext u
  unfold linExt
  have h1 :
      (allTuples q2 n).foldl
        (fun acc t2 => acc + ((allTuples q1 n).foldl (fun acc1 t1 => acc1 + c t1 * f t1 t2) 0) * g t2 u) 0 =
      (allTuples q2 n).foldl
        (fun acc t2 => acc + (allTuples q1 n).foldl (fun acc1 t1 => acc1 + c t1 * (f t1 t2 * g t2 u)) 0) 0 := by
    apply foldl_add_ext
    intro t2 _
    rw [← foldl_add_smul_right]
    apply foldl_add_ext
    intro t1 _
    exact Rat.mul_assoc (c t1) (f t1 t2) (g t2 u)
  rw [h1, foldl_add_comm]
  apply foldl_add_ext
  intro t1 _
  rw [foldl_add_smul_left]
theorem linExt_delta_id {q n : Nat} (c : Chain q n) : linExt delta c = c := by
  funext u
  unfold linExt delta
  have h1 :
      (allTuples q n).foldl (fun acc t => acc + c t * (if u = t then 1 else 0)) 0 =
      (allTuples q n).foldl (fun acc t => acc + (if t = u then 1 else 0) * c t) 0 := by
    apply foldl_add_ext
    intro t _
    by_cases h : t = u
    · subst h; simp [Rat.mul_one, Rat.one_mul]
    · have h' : u ≠ t := fun heq => h heq.symm
      simp [h, h', Rat.mul_zero, Rat.zero_mul]
  rw [h1]
  exact foldl_add_single (allTuples q n) (allTuples_nodup q n) u (allTuples_mem u) c
theorem linExt_eq_of_basis {q q' n : Nat} {f g : Tuple q n → Chain q' n}
    (h : ∀ t : Tuple q n, f t = g t) : linExt f = linExt g := by
  funext c u
  unfold linExt
  apply foldl_add_ext
  intro t _
  rw [h t]
def pair {q n : Nat} (φ : Tuple q n → Rat) (c : Chain q n) : Rat :=
  (allTuples q n).foldl (fun acc t => acc + c t * φ t) 0
theorem pair_delta {q n : Nat} (φ : Tuple q n → Rat) (t : Tuple q n) :
    pair φ (delta t) = φ t := by
  unfold pair delta
  exact foldl_add_single (allTuples q n) (allTuples_nodup q n) t (allTuples_mem t) φ
theorem pair_zero {q n : Nat} (φ : Tuple q n → Rat) : pair φ chainZero = 0 := by
  unfold pair chainZero
  apply foldl_add_eq_zero
  intro t _
  exact Rat.zero_mul _
theorem pair_add {q n : Nat} (φ : Tuple q n → Rat) (c1 c2 : Chain q n) :
    pair φ (chainAdd c1 c2) = pair φ c1 + pair φ c2 := by
  unfold pair chainAdd
  rw [← foldl_add_distrib]
  apply foldl_add_ext
  intro t _
  exact Rat.add_mul (c1 t) (c2 t) (φ t)
theorem pair_smul {q n : Nat} (φ : Tuple q n → Rat) (α : Rat) (c : Chain q n) :
    pair φ (chainSmul α c) = α * pair φ c := by
  unfold pair chainSmul
  rw [← foldl_add_smul_left]
  apply foldl_add_ext
  intro t _
  exact Rat.mul_assoc α (c t) (φ t)
theorem pair_sub {q n : Nat} (φ : Tuple q n → Rat) (c1 c2 : Chain q n) :
    pair φ (chainSub c1 c2) = pair φ c1 - pair φ c2 := by
  have hsub : chainSub c1 c2 = chainAdd c1 (chainSmul (-1) c2) := by
    funext t; unfold chainSub chainAdd chainSmul
    rw [Rat.sub_eq_add_neg, Rat.neg_mul, Rat.one_mul]
  rw [hsub, pair_add, pair_smul, Rat.neg_mul, Rat.one_mul, ← Rat.sub_eq_add_neg]
def srf : ∀ {m : Nat}, (Fin m → Rat) → Rat
  | 0, _ => 0
  | m + 1, g => srf (fun i : Fin m => g i.castSucc) + g ⟨m, Nat.lt_succ_self m⟩
theorem srfZ : ∀ {m : Nat} (g : Fin m → Rat),
    (∀ i : Fin m, g i = 0) → srf g = 0
  | 0, _, _ => rfl
  | m + 1, g, h => by
    unfold srf
    rw [srfZ _ (fun i => h i.castSucc), h ⟨m, Nat.lt_succ_self m⟩, Rat.add_zero]
theorem srf1 : ∀ {m : Nat} (k : Fin m) (g : Fin m → Rat),
    (∀ i : Fin m, i ≠ k → g i = 0) → srf g = g k
  | 0, k, _, _ => Fin.elim0 k
  | m + 1, k, g, h => by
    unfold srf
    by_cases hk : k.val < m
    · have hlast : g ⟨m, Nat.lt_succ_self m⟩ = 0 := h _ (fun heq => by
        have := congrArg Fin.val heq; simp at this; omega)
      rw [hlast, Rat.add_zero]
      have hprev := srf1 ⟨k.val, hk⟩ (fun i : Fin m => g i.castSucc)
        (fun i hi => h i.castSucc (fun heq => hi (Fin.ext (by
          have := congrArg Fin.val heq; simp [Fin.castSucc] at this; exact this))))
      rw [hprev]
      rfl
    · have heq : k = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (show k.val = m by have := k.isLt; omega)
      subst heq
      have hprev : srf (fun i : Fin m => g i.castSucc) = 0 :=
        srfZ _ (fun i => h i.castSucc (fun heq => by
          have := congrArg Fin.val heq; simp [Fin.castSucc] at this; have := i.isLt; omega))
      rw [hprev, Rat.zero_add]
theorem pair_sumChainFin {q n : Nat} (φ : Tuple q n → Rat) :
    ∀ {m : Nat} (g : Fin m → Chain q n),
      pair φ (sumChainFin g) = srf (fun i => pair φ (g i))
  | 0, _ => pair_zero φ
  | m + 1, g => by
    simp only [sumChainFin, srf, pair_add]
    rw [pair_sumChainFin φ (fun i : Fin m => g i.castSucc)]
theorem pair_linExt {q q' n : Nat} (φ : Tuple q' n → Rat) (f : Tuple q n → Chain q' n)
    (c : Chain q n) :
    pair φ (linExt f c) = pair (fun t => pair φ (f t)) c := by
  unfold pair linExt
  have h1 :
      (allTuples q' n).foldl
        (fun acc u => acc + ((allTuples q n).foldl (fun acc1 t => acc1 + c t * f t u) 0) * φ u) 0 =
      (allTuples q' n).foldl
        (fun acc u => acc + (allTuples q n).foldl (fun acc1 t => acc1 + c t * (f t u * φ u)) 0) 0 := by
    apply foldl_add_ext
    intro u _
    rw [← foldl_add_smul_right]
    apply foldl_add_ext
    intro t _
    exact Rat.mul_assoc (c t) (f t u) (φ u)
  rw [h1, foldl_add_comm]
  apply foldl_add_ext
  intro t _
  rw [foldl_add_smul_left]
theorem pair_cyclicBoundary_zero {q n : Nat} (φ : Tuple q n → Rat)
    (hb : ∀ t : Tuple (q + 1) n, pair φ (bBasis t) = 0)
    (hcyc : ∀ t : Tuple q n, sign q * φ (cycTuple t) = φ t)
    {c : Chain q n} (hc : IsCyclicBoundary q n c) :
    pair φ c = 0 := by
  rcases hc with ⟨v, w, rfl⟩
  rw [pair_add, pair_sub]
  have hbv : pair φ (b v) = 0 := by
    unfold b
    rw [pair_linExt]
    change (allTuples (q + 1) n).foldl (fun acc t => acc + v t * pair φ (bBasis t)) 0 = 0
    apply foldl_add_eq_zero
    intro t _
    rw [hb t, Rat.mul_zero]
  have hcw : pair φ (cycOp w) = pair φ w := by
    unfold cycOp
    rw [pair_linExt]
    change (allTuples q n).foldl (fun acc t => acc + w t * pair φ (chainSmul (sign q) (delta (cycTuple t)))) 0 =
      (allTuples q n).foldl (fun acc t => acc + w t * φ t) 0
    apply foldl_add_ext
    intro t _
    rw [pair_smul, pair_delta, hcyc t]
  rw [hbv, hcw, Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_neg_cancel]
theorem unique_coeff_of_cocycle {q n : Nat} (φ : Tuple q n → Rat)
    (hb : ∀ t : Tuple (q + 1) n, pair φ (bBasis t) = 0)
    (hcyc : ∀ t : Tuple q n, sign q * φ (cycTuple t) = φ t)
    {r c : Chain q n} (hrep : pair φ r ≠ 0)
    {α β : Rat}
    (hα : IsCyclicBoundary q n (chainSub c (chainSmul α r)))
    (hβ : IsCyclicBoundary q n (chainSub c (chainSmul β r))) :
    β = α := by
  have h1 := pair_cyclicBoundary_zero φ hb hcyc hα
  have h2 := pair_cyclicBoundary_zero φ hb hcyc hβ
  rw [pair_sub, pair_smul] at h1 h2
  have hdiff : (α - β) * pair φ r = 0 := by
    have hsub : (pair φ c - β * pair φ r) - (pair φ c - α * pair φ r) = 0 := by
      rw [h1, h2]; exact rat_sub_self 0
    have hrew : (pair φ c - β * pair φ r) - (pair φ c - α * pair φ r) = (α - β) * pair φ r := by
      let x := pair φ c
      let y := pair φ r
      change (x - β * y) - (x - α * y) = (α - β) * y
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
        Rat.neg_add, Rat.neg_neg, Rat.add_mul, Rat.neg_mul]
      rw [Rat.add_comm (-x) (α * y), ← Rat.add_assoc, Rat.add_assoc x,
        Rat.add_comm (-(β * y)) (α * y), ← Rat.add_assoc, Rat.add_assoc (x + α * y),
        Rat.add_comm (-(β * y)) (-x), ← Rat.add_assoc, Rat.add_comm x (α * y),
        Rat.add_assoc (α * y), Rat.add_neg_cancel, Rat.add_zero]
    rw [← hrew]; exact hsub
  have hab : α - β = 0 := by
    by_cases h0 : α - β = 0
    · exact h0
    · exfalso
      have hmul : (α - β) * pair φ r * (pair φ r)⁻¹ = 0 := by rw [hdiff, Rat.zero_mul]
      rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hrep, Rat.mul_one] at hmul
      exact h0 hmul
  have hba : β = β + (α - β) := by rw [hab, Rat.add_zero]
  rw [hba, Rat.sub_eq_add_neg, Rat.add_comm α, ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
theorem sumFin_eq_zero_iff : ∀ {m : Nat} {f : Fin m → Nat},
    sumFin f = 0 → ∀ i : Fin m, f i = 0
  | 0, _, _, i => Fin.elim0 i
  | m + 1, f, h, i => by
    have h1 : sumFin (fun j : Fin m => f j.castSucc) + f ⟨m, Nat.lt_succ_self m⟩ = 0 := h
    have hprev : sumFin (fun j : Fin m => f j.castSucc) = 0 := by omega
    have hlast : f ⟨m, Nat.lt_succ_self m⟩ = 0 := by omega
    by_cases hi : i.val < m
    · exact sumFin_eq_zero_iff hprev ⟨i.val, hi⟩
    · have heq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (show i.val = m by have := i.isLt; omega)
      rw [heq]; exact hlast
theorem tuple_zero_eq {q : Nat} (t : Tuple q 0) : t = zeroTuple q := by
  apply Subtype.ext
  funext i
  exact sumFin_eq_zero_iff t.2 i
theorem chain_zero_eq_smul {q : Nat} (c : Chain q 0) :
    c = chainSmul (c (zeroTuple q)) (delta (zeroTuple q)) := by
  funext t
  rw [tuple_zero_eq t]
  simp [chainSmul, delta, Rat.mul_one]
theorem cycOp_zero_delta (q : Nat) :
    cycOp (delta (zeroTuple q)) = chainSmul (sign q) (delta (zeroTuple q)) := by
  unfold cycOp
  rw [leD, tuple_zero_eq (cycTuple (zeroTuple q))]
theorem sumChainFin_const_zeroTuple (m q : Nat) :
    sumChainFin (fun i : Fin m => chainSmul (sign i.val) (delta (zeroTuple q))) =
    chainSmul (if m % 2 = 0 then 0 else 1) (delta (zeroTuple q)) := by
  induction m with
  | zero =>
    simp [sumChainFin, zero_chainSmul]
  | succ m ih =>
    simp only [sumChainFin]
    change chainAdd (sumChainFin (fun i : Fin m => chainSmul (sign i.val) (delta (zeroTuple q)))) _ = _
    rw [ih]
    funext t
    rw [tuple_zero_eq t]
    unfold chainAdd chainSmul delta sign
    simp only [↓reduceIte, Rat.mul_one]
    by_cases hm : m % 2 = 0
    · have hm1 : (m + 1) % 2 ≠ 0 := by omega
      simp [hm, hm1, Rat.zero_add]
    · have hm1 : (m + 1) % 2 = 0 := by omega
      simp [hm, hm1, Rat.add_neg_cancel]
theorem b_zero_delta (q : Nat) :
    b (delta (zeroTuple (q + 1))) =
    chainSmul (if q % 2 = 0 then 0 else 1) (delta (zeroTuple q)) := by
  unfold b
  rw [leD]
  unfold bBasis
  have h1 : (fun i : Fin (q + 1) =>
      chainSmul (sign i.val * mulMono ((zeroTuple (q + 1)).1 ⟨i.val, by omega⟩)
          ((zeroTuple (q + 1)).1 ⟨i.val + 1, by omega⟩))
        (delta (faceTuple i (zeroTuple (q + 1))))) =
      (fun i : Fin (q + 1) => chainSmul (sign i.val) (delta (zeroTuple q))) := by
    funext i
    rw [tuple_zero_eq (faceTuple i (zeroTuple (q + 1)))]
    simp [zeroTuple, mulMono, Rat.mul_one]
  rw [h1, sumChainFin_const_zeroTuple (q + 1) q,
    tuple_zero_eq (faceLastTuple (zeroTuple (q + 1)))]
  funext t
  rw [tuple_zero_eq t]
  unfold chainAdd chainSmul delta sign zeroTuple mulMono
  simp only [↓reduceIte, Rat.mul_one]
  by_cases hq : q % 2 = 0
  · have hq1 : (q + 1) % 2 ≠ 0 := by omega
    simp [hq, hq1, Rat.add_neg_cancel]
  · have hq1 : (q + 1) % 2 = 0 := by omega
    simp [hq, hq1, Rat.zero_add]
theorem case_n_zero (q : Nat) :
    (IsNonzero q 0 →
      IsCyclicCycle q 0 (repCycle q 0) ∧
      ¬ IsCyclicBoundary q 0 (repCycle q 0) ∧
      ∀ c : Chain q 0, IsCyclicCycle q 0 c →
        ∃ α : Rat,
          IsCyclicBoundary q 0 (chainSub c (chainSmul α (repCycle q 0))) ∧
          ∀ β : Rat,
            IsCyclicBoundary q 0 (chainSub c (chainSmul β (repCycle q 0))) → β = α) ∧
    (¬ IsNonzero q 0 →
      ∀ c : Chain q 0, IsCyclicCycle q 0 c → IsCyclicBoundary q 0 c) := by
  constructor
  · intro hnz
    have hqeven : q % 2 = 0 := by
      rcases hnz with ⟨_, h⟩ | ⟨h, _, _⟩ | ⟨h, _⟩ <;> omega
    have hrep : repCycle q 0 = delta (zeroTuple q) := by
      unfold repCycle; simp [hqeven]
    rw [hrep]
    have hbd_zero : ∀ c : Chain q 0, IsCyclicBoundary q 0 c → c = chainZero := by
      intro c ⟨v, w, hvw⟩
      rw [hvw, chain_zero_eq_smul v, chain_zero_eq_smul w]
      unfold b cycOp
      rw [leS, leS]
      change chainAdd (chainSmul (v (zeroTuple (q + 1))) (b (delta (zeroTuple (q + 1)))))
          (chainSub (chainSmul (w (zeroTuple q)) (delta (zeroTuple q)))
            (chainSmul (w (zeroTuple q)) (cycOp (delta (zeroTuple q))))) = chainZero
      rw [b_zero_delta q, cycOp_zero_delta q, sign_even hqeven, one_chainSmul]
      simp only [hqeven, ↓reduceIte, zero_chainSmul, chainSmul_zero, chainZero_add, chainSub_self]
    refine ⟨?_, ?_, ?_⟩
    · cases q with
      | zero => trivial
      | succ q' =>
        have hq'odd : q' % 2 = 1 := by omega
        have hq'ne : q' % 2 ≠ 0 := by omega
        refine ⟨chainSmul ((1 : Rat) / 2) (delta (zeroTuple q')), ?_⟩
        rw [b_zero_delta q']
        simp only [hq'ne, ↓reduceIte, one_chainSmul]
        unfold cycOp
        rw [leS]
        change delta (zeroTuple q') =
          chainSub (chainSmul ((1 : Rat) / 2) (delta (zeroTuple q')))
            (chainSmul ((1 : Rat) / 2) (cycOp (delta (zeroTuple q'))))
        rw [cycOp_zero_delta q', sign_odd hq'odd]
        funext t
        rw [tuple_zero_eq t]
        unfold chainSub chainSmul delta
        simp only [↓reduceIte, Rat.mul_one]
        rw [Rat.mul_neg, Rat.mul_one, Rat.sub_eq_add_neg, Rat.neg_neg]
        exact rat_half_add_half.symm
    · intro hbd
      have h0 := hbd_zero _ hbd
      have hval := congrFun h0 (zeroTuple q)
      simp [delta, chainZero] at hval
    · intro c _
      refine ⟨c (zeroTuple q), ?_, ?_⟩
      · refine ⟨chainZero, chainZero, ?_⟩
        unfold b cycOp; rw [leZ, leZ, chainSub_self, chainAdd_zero]
        conv => lhs; arg 1; rw [chain_zero_eq_smul c]
        exact chainSub_self _
      · intro β hβ
        have h0 := hbd_zero _ hβ
        have hval := congrFun h0 (zeroTuple q)
        unfold chainSub chainSmul delta chainZero at hval
        simp only [↓reduceIte, Rat.mul_one] at hval
        have heq : β = β + (c (zeroTuple q) - β) := by rw [hval, Rat.add_zero]
        rw [heq, Rat.sub_eq_add_neg, Rat.add_comm (c (zeroTuple q)), ← Rat.add_assoc,
          Rat.add_neg_cancel, Rat.zero_add]
  · intro hnnz c _
    have hqodd : q % 2 = 1 := by
      have : ¬ (q % 2 = 0) := fun h => hnnz (Or.inl ⟨rfl, h⟩)
      omega
    refine ⟨chainZero, chainSmul ((1 : Rat) / 2) c, ?_⟩
    rw [chain_zero_eq_smul c]
    unfold b cycOp
    rw [leZ, chainZero_add, chainSmul_smul, leS]
    change chainSmul (c (zeroTuple q)) (delta (zeroTuple q)) =
      chainSub (chainSmul ((1 : Rat) / 2 * c (zeroTuple q)) (delta (zeroTuple q)))
        (chainSmul ((1 : Rat) / 2 * c (zeroTuple q)) (cycOp (delta (zeroTuple q))))
    rw [cycOp_zero_delta q, sign_odd hqodd]
    funext t
    rw [tuple_zero_eq t]
    unfold chainSub chainSmul delta
    simp only [↓reduceIte, Rat.mul_one]
    rw [Rat.mul_neg, Rat.mul_one, Rat.sub_eq_add_neg, Rat.neg_neg, ← Rat.add_mul]
    have hhalf : (1 : Rat) / 2 + (1 : Rat) / 2 = 1 := rat_half_add_half
    rw [hhalf, Rat.one_mul]
theorem sumFin_repFun_eq (q a : Nat) : sumFin (repFun q a) = a + q := by
  induction q with
  | zero => simp [sumFin, repFun]
  | succ k ih =>
    change sumFin (fun i : Fin (k + 1) => repFun (k + 1) a i.castSucc) +
      repFun (k + 1) a ⟨k + 1, by omega⟩ = a + (k + 1)
    have hcur : repFun (k + 1) a ⟨k + 1, by omega⟩ = 1 := by simp [repFun]
    have hprev : (fun i : Fin (k + 1) => repFun (k + 1) a i.castSucc) = repFun k a := by
      funext i; rfl
    rw [hcur, hprev, ih]
    omega
def repTuple {q n : Nat} (a : Nat) (h : a + q = n) : Tuple q n :=
  ⟨repFun q a, (sumFin_repFun_eq q a).trans h⟩
theorem b_repTuple_zero {q n a : Nat} (h : a + (q + 1) = n)
    (hcond : q % 2 = 0 ∨ a % 2 = 1) :
    b (delta (repTuple a h)) = chainZero := by
  unfold b
  rw [leD]
  unfold bBasis
  have hinner :
      sumChainFin (fun i : Fin (q + 1) =>
        chainSmul (sign i.val * mulMono ((repTuple a h).1 ⟨i.val, by omega⟩)
            ((repTuple a h).1 ⟨i.val + 1, by omega⟩))
          (delta (faceTuple i (repTuple a h)))) =
      chainSmul (mulMono a 1) (delta (faceTuple ⟨0, Nat.zero_lt_succ q⟩ (repTuple a h))) := by
    have haux : ∀ (m : Nat) (hm : m ≤ q + 1),
        sumChainFin (fun i : Fin m =>
          chainSmul (sign i.val * mulMono ((repTuple a h).1 ⟨i.val, by omega⟩)
              ((repTuple a h).1 ⟨i.val + 1, by omega⟩))
            (delta (faceTuple ⟨i.val, by omega⟩ (repTuple a h)))) =
        if m = 0 then chainZero
        else chainSmul (mulMono a 1) (delta (faceTuple ⟨0, Nat.zero_lt_succ q⟩ (repTuple a h))) := by
      intro m
      induction m with
      | zero => intro _; simp [sumChainFin]
      | succ m ih =>
        intro hm
        simp only [sumChainFin]
        have hcast : (fun i : Fin m => chainSmul (sign i.castSucc.val * mulMono ((repTuple a h).1 ⟨i.castSucc.val, by omega⟩) ((repTuple a h).1 ⟨i.castSucc.val + 1, by omega⟩)) (delta (faceTuple ⟨i.castSucc.val, by omega⟩ (repTuple a h)))) = (fun i : Fin m => chainSmul (sign i.val * mulMono ((repTuple a h).1 ⟨i.val, by omega⟩) ((repTuple a h).1 ⟨i.val + 1, by omega⟩)) (delta (faceTuple ⟨i.val, by omega⟩ (repTuple a h)))) := rfl
        rw [hcast, ih (by omega)]
        by_cases hm0 : m = 0
        · subst hm0
          simp only [↓reduceIte, chainZero_add]
          simp [repTuple, repFun, sign_zero, Rat.one_mul]
        · have hne : ¬ (m + 1 = 0) := Nat.succ_ne_zero m
          simp only [hm0, hne, ↓reduceIte]
          have hzero : mulMono ((repTuple a h).1 ⟨m, by omega⟩)
              ((repTuple a h).1 ⟨m + 1, by omega⟩) = 0 := by
            simp [repTuple, repFun, hm0, mulMono]
          rw [hzero, Rat.mul_zero, zero_chainSmul, chainAdd_zero]
    have hfin := haux (q + 1) (Nat.le_refl _)
    simp only [Nat.succ_ne_zero, ↓reduceIte] at hfin
    exact hfin
  rw [hinner]
  have hface_eq : faceTuple ⟨0, Nat.zero_lt_succ q⟩ (repTuple a h) = faceLastTuple (repTuple a h) := by
    apply Subtype.ext
    funext j
    unfold faceTuple faceFun faceLastTuple faceLastFun repTuple repFun
    by_cases hj : j.val = 0
    · simp [hj]; omega
    · simp [hj]
  rw [hface_eq]
  have hlast_mul : mulMono ((repTuple a h).1 ⟨q + 1, by omega⟩) ((repTuple a h).1 ⟨0, by omega⟩) =
      mulMono a 1 := by
    simp [repTuple, repFun, mulMono_comm]
  rw [hlast_mul]
  rcases hcond with hqeven | haodd
  · have hs : sign (q + 1) = -1 := by rw [sign_succ, sign_even hqeven]
    rw [hs]
    funext u
    unfold chainAdd chainSmul chainZero
    rw [Rat.neg_mul, Rat.one_mul, Rat.neg_mul, Rat.add_neg_cancel]
  · have hm : mulMono a 1 = 0 := by unfold mulMono; simp [haodd]
    rw [hm, Rat.mul_zero, zero_chainSmul, chainAdd_zero]
theorem repCycle_isCyclicCycle (q n : Nat) (hnz : IsNonzero q n) :
    IsCyclicCycle q n (repCycle q n) := by
  by_cases h0 : n = 0
  · subst h0
    exact (case_n_zero q).1 hnz |>.1
  · cases q with
    | zero => trivial
    | succ q' =>
      have hodd : n % 2 = 1 ∧ q' + 1 < n := by
        rcases hnz with ⟨h, _⟩ | ⟨_, _, h⟩ | h
        · exact absurd h h0
        · exact absurd h (Nat.succ_ne_zero q')
        · exact h
      have hrep : repCycle (q' + 1) n =
          delta (repTuple (n - (q' + 1)) (by omega)) := by
        unfold repCycle
        simp only [h0, Nat.succ_ne_zero, hodd, and_self, ↓reduceDIte]
        rfl
      rw [hrep]
      refine ⟨chainZero, ?_⟩
      unfold cycOp; rw [leZ, chainSub_self]
      apply b_repTuple_zero
      by_cases hq' : q' % 2 = 0
      · exact Or.inl hq'
      · right; omega
def oddCount : ∀ {m : Nat}, (Fin m → Nat) → Nat
  | 0, _ => 0
  | m + 1, f => oddCount (fun i : Fin m => f i.castSucc) + (if f ⟨m, Nat.lt_succ_self m⟩ % 2 = 1 then 1 else 0)
theorem oddCount_le : ∀ {m : Nat} (f : Fin m → Nat), oddCount f ≤ m
  | 0, _ => Nat.le_refl 0
  | m + 1, f => by
    unfold oddCount
    have := oddCount_le (fun i : Fin m => f i.castSucc)
    split <;> omega
theorem oddCount_eq_len_iff : ∀ {m : Nat} (f : Fin m → Nat),
    oddCount f = m ↔ ∀ i : Fin m, f i % 2 = 1
  | 0, _ => ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | m + 1, f => by
    unfold oddCount
    have hle := oddCount_le (fun i : Fin m => f i.castSucc)
    constructor
    · intro h i
      have hprev : oddCount (fun j : Fin m => f j.castSucc) = m := by
        split at h <;> omega
      have hlast : f ⟨m, Nat.lt_succ_self m⟩ % 2 = 1 := by
        by_contra hne
        simp [hne] at h
        omega
      by_cases hi : i.val < m
      · exact (oddCount_eq_len_iff (fun j : Fin m => f j.castSucc)).mp hprev ⟨i.val, hi⟩
      · have heq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (show i.val = m by have := i.isLt; omega)
        rw [heq]; exact hlast
    · intro hall
      have hprev : oddCount (fun j : Fin m => f j.castSucc) = m :=
        (oddCount_eq_len_iff _).mpr (fun j => hall j.castSucc)
      have hlast : f ⟨m, Nat.lt_succ_self m⟩ % 2 = 1 := hall ⟨m, Nat.lt_succ_self m⟩
      simp [hprev, hlast]
theorem oddCount_cycFun {q : Nat} (f : Fin (q + 1) → Nat) :
    oddCount (cycFun f) = oddCount f := by
  have hcons : ∀ (m : Nat) (c : Nat) (g : Fin m → Nat),
      oddCount (fun j : Fin (m + 1) => if h : j.val = 0 then c else g ⟨j.val - 1, by omega⟩) =
      (if c % 2 = 1 then 1 else 0) + oddCount g := by
    intro m
    induction m with
    | zero => intro c g; simp [oddCount]
    | succ m ih =>
      intro c g
      change oddCount (fun i : Fin (m + 1) =>
          if h : i.castSucc.val = 0 then c else g ⟨i.castSucc.val - 1, by omega⟩) +
        (if (if h : m + 1 = 0 then c else g ⟨m + 1 - 1, by omega⟩) % 2 = 1 then 1 else 0) =
        (if c % 2 = 1 then 1 else 0) +
          (oddCount (fun r : Fin m => g r.castSucc) + (if g ⟨m, by omega⟩ % 2 = 1 then 1 else 0))
      have hne : ¬ (m + 1 = 0) := Nat.succ_ne_zero m
      simp only [hne, ↓reduceDIte, Nat.add_sub_cancel]
      have hprev :
          (fun i : Fin (m + 1) =>
            if h : i.castSucc.val = 0 then c else g ⟨i.castSucc.val - 1, by omega⟩) =
          (fun i : Fin (m + 1) =>
            if h : i.val = 0 then c else (fun r : Fin m => g r.castSucc) ⟨i.val - 1, by omega⟩) := by
        funext i
        by_cases hi : i.val = 0 <;> simp [hi, Fin.castSucc]
      rw [hprev, ih c (fun r : Fin m => g r.castSucc)]
      omega
  have h1 :
      cycFun f =
      (fun j : Fin (q + 1) =>
        if h : j.val = 0 then f ⟨q, by omega⟩
        else (fun r : Fin q => f r.castSucc) ⟨j.val - 1, by omega⟩) := by
    funext j
    unfold cycFun
    by_cases hj : j.val = 0 <;> (simp [hj]; try rfl)
  rw [h1, hcons q (f ⟨q, by omega⟩) (fun r : Fin q => f r.castSucc)]
  change (if f ⟨q, by omega⟩ % 2 = 1 then 1 else 0) + oddCount (fun r : Fin q => f r.castSucc) =
    oddCount (fun r : Fin q => f r.castSucc) + (if f ⟨q, by omega⟩ % 2 = 1 then 1 else 0)
  omega
def cocycleQ0 (n : Nat) : Tuple 0 n → Rat := fun _ => 1
theorem cocycleQ0_b (n : Nat) (t : Tuple 1 n) : pair (cocycleQ0 n) (bBasis t) = 0 := by
  unfold bBasis
  rw [pair_add, pair_sumChainFin]
  simp only [srf, Rat.zero_add, pair_smul, pair_delta, cocycleQ0, Rat.mul_one]
  have hs0 : sign (⟨0, Nat.zero_lt_succ 0⟩ : Fin 1).val = 1 := rfl
  have hs1 : sign 1 = -1 := rfl
  rw [hs0, hs1, Rat.one_mul, Rat.neg_mul, Rat.one_mul,
    mulMono_comm (t.1 ⟨1, by omega⟩) (t.1 ⟨0, by omega⟩), Rat.add_neg_cancel]
theorem cocycleQ0_cyc (n : Nat) (t : Tuple 0 n) :
    sign 0 * cocycleQ0 n (cycTuple t) = cocycleQ0 n t := by
  simp [sign_zero, cocycleQ0]
def cocycleOddEven (q n : Nat) (t : Tuple q n) : Rat :=
  if oddCount t.1 = q + 1 then 1 else 0
theorem cocycleOddEven_cyc {q n : Nat} (hq : q % 2 = 0) (t : Tuple q n) :
    sign q * cocycleOddEven q n (cycTuple t) = cocycleOddEven q n t := by
  unfold cocycleOddEven cycTuple
  rw [sign_even hq, Rat.one_mul, oddCount_cycFun]
def cocycleOddOdd (q n : Nat) (t : Tuple q n) : Rat :=
  if oddCount t.1 = q then
    srf (fun i : Fin (q + 1) =>
      if t.1 i % 2 = 0 then sign i.val * ((t.1 i / 2 : Nat) : Rat) else 0)
  else 0
theorem cocycleOddOdd_cyc {q n : Nat} (hq : q % 2 = 1) (t : Tuple q n) :
    sign q * cocycleOddOdd q n (cycTuple t) = cocycleOddOdd q n t := by
  unfold cocycleOddOdd
  have hc : oddCount (cycTuple t).1 = oddCount t.1 := oddCount_cycFun t.1
  rw [hc]
  by_cases hcnt : oddCount t.1 = q
  · simp only [hcnt, ↓reduceIte]
    have hex : ∃ k : Fin (q + 1), t.1 k % 2 = 0 ∧ ∀ i : Fin (q + 1), i ≠ k → t.1 i % 2 = 1 := by
      have haux : ∀ (m : Nat) (f : Fin m → Nat), oddCount f + 1 = m →
          ∃ k : Fin m, f k % 2 = 0 ∧ ∀ i : Fin m, i ≠ k → f i % 2 = 1 := by
        intro m
        induction m with
        | zero => intro _ h; omega
        | succ m ih =>
          intro f h
          have h1 : oddCount (fun j : Fin m => f j.castSucc) +
              (if f ⟨m, Nat.lt_succ_self m⟩ % 2 = 1 then 1 else 0) + 1 = m + 1 := h
          have hle := oddCount_le (fun j : Fin m => f j.castSucc)
          by_cases hlast : f ⟨m, Nat.lt_succ_self m⟩ % 2 = 1
          · simp only [hlast, ↓reduceIte] at h1
            rcases ih (fun j : Fin m => f j.castSucc) (by omega) with ⟨k, hk0, hk1⟩
            refine ⟨k.castSucc, hk0, fun i hi => ?_⟩
            by_cases him : i.val < m
            · exact hk1 ⟨i.val, him⟩ (fun heq => hi (Fin.ext (by
                have := congrArg Fin.val heq; simp [Fin.castSucc] at this ⊢; exact this)))
            · have heq : i = ⟨m, Nat.lt_succ_self m⟩ :=
                Fin.ext (show i.val = m by have := i.isLt; omega)
              rw [heq]; exact hlast
          · simp only [hlast, ↓reduceIte] at h1
            have hprev : oddCount (fun j : Fin m => f j.castSucc) = m := by omega
            have hall := (oddCount_eq_len_iff _).mp hprev
            refine ⟨⟨m, Nat.lt_succ_self m⟩, by omega, fun i hi => ?_⟩
            have him : i.val < m := by
              have := i.isLt
              by_contra hge
              exact hi (Fin.ext (by simp; omega))
            exact hall ⟨i.val, him⟩
      exact haux (q + 1) t.1 (by omega)
    rcases hex with ⟨k, hk0, hk1⟩
    have hrhs :
        srf (fun i : Fin (q + 1) =>
          if t.1 i % 2 = 0 then sign i.val * ((t.1 i / 2 : Nat) : Rat) else 0) =
        sign k.val * ((t.1 k / 2 : Nat) : Rat) := by
      rw [srf1 k _ (fun i hi => by have := hk1 i hi; simp [show t.1 i % 2 ≠ 0 by omega])]
      simp [hk0]
    rw [hrhs]
    let k' : Fin (q + 1) :=
      if hkq : k.val < q then ⟨k.val + 1, by omega⟩ else ⟨0, Nat.zero_lt_succ q⟩
    have hk'val : (cycTuple t).1 k' = t.1 k := by
      unfold cycTuple cycFun k'
      by_cases hkq : k.val < q
      · simp [hkq]
      · have hkeq : k = ⟨q, by omega⟩ := Fin.ext (show k.val = q by have := k.isLt; omega)
        simp [hkq]; rw [← hkeq]
    have hlhs :
        srf (fun i : Fin (q + 1) =>
          if (cycTuple t).1 i % 2 = 0 then sign i.val * (((cycTuple t).1 i / 2 : Nat) : Rat) else 0) =
        sign k'.val * ((t.1 k / 2 : Nat) : Rat) := by
      rw [srf1 k' _ (fun i hi => ?_)]
      · simp [hk'val, hk0]
      · have hi1 : (cycTuple t).1 i % 2 = 1 := by
          unfold cycTuple cycFun
          by_cases hi0 : i.val = 0
          · simp only [hi0, ↓reduceDIte]
            apply hk1
            intro heq
            apply hi
            apply Fin.ext
            unfold k'
            have : k.val = q := by rw [← heq]
            simp [hi0, this]
          · simp only [hi0, ↓reduceDIte]
            apply hk1
            intro heq
            apply hi
            apply Fin.ext
            unfold k'
            have hkval : k.val = i.val - 1 := congrArg Fin.val heq.symm
            have hkq : k.val < q := by have := i.isLt; omega
            simp [hkq]; omega
        simp [show (cycTuple t).1 i % 2 ≠ 0 by omega]
    rw [hlhs, ← Rat.mul_assoc]
    have hsgn : sign q * sign k'.val = sign k.val := by
      unfold k'
      by_cases hkq : k.val < q
      · simp only [hkq, ↓reduceDIte]
        rw [sign_odd hq, sign_succ, Rat.neg_mul, Rat.one_mul, Rat.neg_neg]
      · have hkeq : k.val = q := by have := k.isLt; omega
        simp only [hkq, ↓reduceDIte]
        rw [hkeq, sign_zero, Rat.mul_one]
    rw [hsgn]
  · simp [hcnt, Rat.mul_zero]
theorem oddCount_faceFun {q : Nat} (i : Fin (q + 1)) (f : Fin (q + 2) → Nat)
    (hm : ¬ (f ⟨i.val, by omega⟩ % 2 = 1 ∧ f ⟨i.val + 1, by omega⟩ % 2 = 1)) :
    oddCount (faceFun i f) = oddCount f := by
  have haux : ∀ (m : Nat) (g : Fin (m + 1) → Nat) (k : Nat) (hk : k < m),
      ¬ (g ⟨k, by omega⟩ % 2 = 1 ∧ g ⟨k + 1, by omega⟩ % 2 = 1) →
      oddCount (fun j : Fin m =>
        if h1 : j.val < k then g ⟨j.val, by omega⟩
        else if h2 : j.val = k then g ⟨k, by omega⟩ + g ⟨k + 1, by omega⟩
        else g ⟨j.val + 1, by omega⟩) = oddCount g := by
    intro m
    induction m with
    | zero => intro _ _ hk _; exact absurd hk (Nat.not_lt_zero _)
    | succ m ih =>
      intro g k hk hnot
      change oddCount (fun j : Fin m =>
          if h1 : j.castSucc.val < k then g ⟨j.castSucc.val, by omega⟩
          else if h2 : j.castSucc.val = k then g ⟨k, by omega⟩ + g ⟨k + 1, by omega⟩
          else g ⟨j.castSucc.val + 1, by omega⟩) +
        (if (if h1 : m < k then g ⟨m, by omega⟩
             else if h2 : m = k then g ⟨k, by omega⟩ + g ⟨k + 1, by omega⟩
             else g ⟨m + 1, by omega⟩) % 2 = 1 then 1 else 0) =
        oddCount (fun j : Fin (m + 1) => g j.castSucc) +
          (if g ⟨m + 1, by omega⟩ % 2 = 1 then 1 else 0)
      by_cases hlast : k = m
      · subst hlast
        have hprev :
            (fun j : Fin k =>
              if h1 : j.castSucc.val < k then g ⟨j.castSucc.val, by omega⟩
              else if h2 : j.castSucc.val = k then g ⟨k, by omega⟩ + g ⟨k + 1, by omega⟩
              else g ⟨j.castSucc.val + 1, by omega⟩) =
            (fun j : Fin k => g j.castSucc.castSucc) := by
          funext j
          have hj : j.val < k := j.isLt
          simp [hj]; rfl
        have hcur :
            (if h1 : k < k then g ⟨k, by omega⟩
             else if h2 : k = k then g ⟨k, by omega⟩ + g ⟨k + 1, by omega⟩
             else g ⟨k + 1, by omega⟩) = g ⟨k, by omega⟩ + g ⟨k + 1, by omega⟩ := by simp
        rw [hprev, hcur]
        change oddCount (fun j : Fin k => g j.castSucc.castSucc) +
            (if (g ⟨k, by omega⟩ + g ⟨k + 1, by omega⟩) % 2 = 1 then 1 else 0) =
          (oddCount (fun j : Fin k => g j.castSucc.castSucc) +
            (if g ⟨k, by omega⟩ % 2 = 1 then 1 else 0)) +
            (if g ⟨k + 1, by omega⟩ % 2 = 1 then 1 else 0)
        by_cases h1 : g ⟨k, by omega⟩ % 2 = 1 <;> by_cases h2 : g ⟨k + 1, by omega⟩ % 2 = 1
        · exact absurd ⟨h1, h2⟩ hnot
        · have hsum : (g ⟨k, by omega⟩ + g ⟨k + 1, by omega⟩) % 2 = 1 := by omega
          simp [h1, h2, hsum]
        · have hsum : (g ⟨k, by omega⟩ + g ⟨k + 1, by omega⟩) % 2 = 1 := by omega
          simp [h1, h2, hsum]
        · have hsum : ¬ ((g ⟨k, by omega⟩ + g ⟨k + 1, by omega⟩) % 2 = 1) := by omega
          simp [h1, h2, hsum]
      · have hkm : k < m := by omega
        have ih' := ih (fun j : Fin (m + 1) => g j.castSucc) k hkm hnot
        have hcur :
            (if h1 : m < k then g ⟨m, by omega⟩
             else if h2 : m = k then g ⟨k, by omega⟩ + g ⟨k + 1, by omega⟩
             else g ⟨m + 1, by omega⟩) = g ⟨m + 1, by omega⟩ := by
          have h1 : ¬ m < k := by omega
          have h2 : m ≠ k := by omega
          simp [h1, h2]
        rw [hcur]
        have hprev :
            (fun j : Fin m =>
              if h1 : j.castSucc.val < k then g ⟨j.castSucc.val, by omega⟩
              else if h2 : j.castSucc.val = k then g ⟨k, by omega⟩ + g ⟨k + 1, by omega⟩
              else g ⟨j.castSucc.val + 1, by omega⟩) =
            (fun j : Fin m =>
              if h1 : j.val < k then (fun r : Fin (m + 1) => g r.castSucc) ⟨j.val, by omega⟩
              else if h2 : j.val = k then
                (fun r : Fin (m + 1) => g r.castSucc) ⟨k, by omega⟩ +
                (fun r : Fin (m + 1) => g r.castSucc) ⟨k + 1, by omega⟩
              else (fun r : Fin (m + 1) => g r.castSucc) ⟨j.val + 1, by omega⟩) := rfl
        rw [hprev, ih']
  exact haux (q + 1) f i.val i.isLt hm
theorem oddCount_faceLastFun {q : Nat} (f : Fin (q + 2) → Nat)
    (hm : ¬ (f ⟨q + 1, by omega⟩ % 2 = 1 ∧ f ⟨0, by omega⟩ % 2 = 1)) :
    oddCount (faceLastFun f) = oddCount f := by
  have h0 : faceLastFun f = faceFun ⟨0, Nat.zero_lt_succ q⟩ (cycFun f) := by
    funext j
    unfold faceLastFun faceFun cycFun
    by_cases hj : j.val = 0
    · simp [hj]
    · simp [hj]
  rw [h0, oddCount_faceFun]
  · exact oddCount_cycFun f
  · simpa [cycFun] using hm
theorem mulMono_eq_zero {a b : Nat} (ha : a % 2 = 1) (hb : b % 2 = 1) : mulMono a b = 0 := by
  unfold mulMono; simp only [ha, hb, and_self, ↓reduceIte]
theorem mulMono_eq_one {a b : Nat} (h : ¬ (a % 2 = 1 ∧ b % 2 = 1)) : mulMono a b = 1 := by
  unfold mulMono; simp only [h, ↓reduceIte]
theorem srfA : ∀ {m : Nat} (g1 g2 : Fin m → Rat),
    srf (fun i => g1 i + g2 i) = srf g1 + srf g2
  | 0, _, _ => by simp [srf, Rat.add_zero]
  | m + 1, g1, g2 => by
    unfold srf
    rw [srfA (fun i : Fin m => g1 i.castSucc) (fun i : Fin m => g2 i.castSucc)]
    rw [Rat.add_assoc, ← Rat.add_assoc (srf (fun i : Fin m => g2 i.castSucc)),
      Rat.add_comm (srf (fun i : Fin m => g2 i.castSucc)), Rat.add_assoc, Rat.add_assoc]
theorem sumRatFin_two {m : Nat} (k1 k2 : Fin m) (hne : k1 ≠ k2) (g : Fin m → Rat)
    (hzero : ∀ i : Fin m, i ≠ k1 → i ≠ k2 → g i = 0) :
    srf g = g k1 + g k2 := by
  have hdecomp : g = fun i => (if i = k1 then g k1 else 0) + (if i = k2 then g k2 else 0) := by
    funext i
    by_cases h1 : i = k1
    · subst h1; simp [hne, Rat.add_zero]
    · by_cases h2 : i = k2
      · subst h2; simp [h1, Rat.zero_add]
      · simp [h1, h2, hzero i h1 h2, Rat.add_zero]
  conv => lhs; rw [hdecomp]
  rw [srfA]
  have hs1 : srf (fun i : Fin m => if i = k1 then g k1 else 0) = g k1 := by
    rw [srf1 k1 _ (fun i hi => by simp [hi])]; simp
  have hs2 : srf (fun i : Fin m => if i = k2 then g k2 else 0) = g k2 := by
    rw [srf1 k2 _ (fun i hi => by simp [hi])]; simp
  rw [hs1, hs2]
theorem sumRatFin_three {m : Nat} (k1 k2 k3 : Fin m)
    (h12 : k1 ≠ k2) (h13 : k1 ≠ k3) (h23 : k2 ≠ k3) (g : Fin m → Rat)
    (hzero : ∀ i : Fin m, i ≠ k1 → i ≠ k2 → i ≠ k3 → g i = 0) :
    srf g = g k1 + g k2 + g k3 := by
  have hdecomp : g = fun i =>
      ((if i = k1 then g k1 else 0) + (if i = k2 then g k2 else 0)) +
      (if i = k3 then g k3 else 0) := by
    funext i
    by_cases h1 : i = k1
    · subst h1; simp [h12, h13, Rat.add_zero]
    · by_cases h2 : i = k2
      · subst h2; simp [h1, h23, Rat.zero_add, Rat.add_zero]
      · by_cases h3 : i = k3
        · subst h3; simp [h1, h2, Rat.zero_add]
        · simp [h1, h2, h3, hzero i h1 h2 h3, Rat.add_zero]
  conv => lhs; rw [hdecomp]
  rw [srfA, srfA]
  have hs1 : srf (fun i : Fin m => if i = k1 then g k1 else 0) = g k1 := by
    rw [srf1 k1 _ (fun i hi => by simp [hi])]; simp
  have hs2 : srf (fun i : Fin m => if i = k2 then g k2 else 0) = g k2 := by
    rw [srf1 k2 _ (fun i hi => by simp [hi])]; simp
  have hs3 : srf (fun i : Fin m => if i = k3 then g k3 else 0) = g k3 := by
    rw [srf1 k3 _ (fun i hi => by simp [hi])]; simp
  rw [hs1, hs2, hs3]
theorem sumRatFin_four {m : Nat} (k1 k2 k3 k4 : Fin m)
    (h12 : k1 ≠ k2) (h13 : k1 ≠ k3) (h14 : k1 ≠ k4)
    (h23 : k2 ≠ k3) (h24 : k2 ≠ k4) (h34 : k3 ≠ k4) (g : Fin m → Rat)
    (hzero : ∀ i : Fin m, i ≠ k1 → i ≠ k2 → i ≠ k3 → i ≠ k4 → g i = 0) :
    srf g = g k1 + g k2 + g k3 + g k4 := by
  have hdecomp : g = fun i =>
      (((if i = k1 then g k1 else 0) + (if i = k2 then g k2 else 0)) +
       (if i = k3 then g k3 else 0)) +
      (if i = k4 then g k4 else 0) := by
    funext i
    by_cases h1 : i = k1
    · subst h1; simp [h12, h13, h14, Rat.add_zero]
    · by_cases h2 : i = k2
      · subst h2; simp [h1, h23, h24, Rat.zero_add, Rat.add_zero]
      · by_cases h3 : i = k3
        · subst h3; simp [h1, h2, h34, Rat.zero_add, Rat.add_zero]
        · by_cases h4 : i = k4
          · subst h4; simp [h1, h2, h3, Rat.zero_add]
          · simp [h1, h2, h3, h4, hzero i h1 h2 h3 h4, Rat.add_zero]
  conv => lhs; rw [hdecomp]
  rw [srfA, srfA, srfA]
  have hs1 : srf (fun i : Fin m => if i = k1 then g k1 else 0) = g k1 := by
    rw [srf1 k1 _ (fun i hi => by simp [hi])]; simp
  have hs2 : srf (fun i : Fin m => if i = k2 then g k2 else 0) = g k2 := by
    rw [srf1 k2 _ (fun i hi => by simp [hi])]; simp
  have hs3 : srf (fun i : Fin m => if i = k3 then g k3 else 0) = g k3 := by
    rw [srf1 k3 _ (fun i hi => by simp [hi])]; simp
  have hs4 : srf (fun i : Fin m => if i = k4 then g k4 else 0) = g k4 := by
    rw [srf1 k4 _ (fun i hi => by simp [hi])]; simp
  rw [hs1, hs2, hs3, hs4]
theorem exists_one_even : ∀ (m : Nat) (f : Fin m → Nat), oddCount f + 1 = m →
    ∃ k : Fin m, f k % 2 = 0 ∧ ∀ j : Fin m, j ≠ k → f j % 2 = 1
  | 0, _, h => by omega
  | m + 1, f, h => by
    have h1 : oddCount (fun j : Fin m => f j.castSucc) +
        (if f ⟨m, Nat.lt_succ_self m⟩ % 2 = 1 then 1 else 0) + 1 = m + 1 := h
    have hle := oddCount_le (fun j : Fin m => f j.castSucc)
    by_cases hlast : f ⟨m, Nat.lt_succ_self m⟩ % 2 = 1
    · simp only [hlast, ↓reduceIte] at h1
      rcases exists_one_even m (fun j : Fin m => f j.castSucc) (by omega) with ⟨k, hk0, hk1⟩
      refine ⟨k.castSucc, hk0, fun j hj => ?_⟩
      by_cases hjm : j.val < m
      · exact hk1 ⟨j.val, hjm⟩ (fun heq => hj (Fin.ext (by
          have := congrArg Fin.val heq; simp [Fin.castSucc] at this ⊢; exact this)))
      · have heq : j = ⟨m, Nat.lt_succ_self m⟩ :=
          Fin.ext (show j.val = m by have := j.isLt; omega)
        rw [heq]; exact hlast
    · simp only [hlast, ↓reduceIte] at h1
      have hprev : oddCount (fun j : Fin m => f j.castSucc) = m := by omega
      have hall := (oddCount_eq_len_iff _).mp hprev
      refine ⟨⟨m, Nat.lt_succ_self m⟩, by omega, fun j hj => ?_⟩
      have hjm : j.val < m := by
        have := j.isLt; by_contra hge; exact hj (Fin.ext (by simp; omega))
      exact hall ⟨j.val, hjm⟩
theorem exists_two_even : ∀ (m : Nat) (f : Fin m → Nat), oddCount f + 2 = m →
    ∃ a b : Fin m, a.val < b.val ∧ f a % 2 = 0 ∧ f b % 2 = 0 ∧
      ∀ j : Fin m, j ≠ a → j ≠ b → f j % 2 = 1
  | 0, _, h => by omega
  | m + 1, f, h => by
    have h1 : oddCount (fun j : Fin m => f j.castSucc) +
        (if f ⟨m, Nat.lt_succ_self m⟩ % 2 = 1 then 1 else 0) + 2 = m + 1 := h
    have hle := oddCount_le (fun j : Fin m => f j.castSucc)
    by_cases hlast : f ⟨m, Nat.lt_succ_self m⟩ % 2 = 1
    · simp only [hlast, ↓reduceIte] at h1
      rcases exists_two_even m (fun j : Fin m => f j.castSucc) (by omega) with ⟨a, b, hab, ha0, hb0, hrest⟩
      refine ⟨a.castSucc, b.castSucc, hab, ha0, hb0, fun j hja hjb => ?_⟩
      by_cases hjm : j.val < m
      · exact hrest ⟨j.val, hjm⟩
          (fun heq => hja (Fin.ext (by have := congrArg Fin.val heq; simp [Fin.castSucc] at this ⊢; exact this)))
          (fun heq => hjb (Fin.ext (by have := congrArg Fin.val heq; simp [Fin.castSucc] at this ⊢; exact this)))
      · have heq : j = ⟨m, Nat.lt_succ_self m⟩ :=
          Fin.ext (show j.val = m by have := j.isLt; omega)
        rw [heq]; exact hlast
    · simp only [hlast, ↓reduceIte] at h1
      rcases exists_one_even m (fun j : Fin m => f j.castSucc) (by omega) with ⟨a, ha0, hrest⟩
      refine ⟨a.castSucc, ⟨m, Nat.lt_succ_self m⟩, a.isLt, ha0, by omega, fun j hja hjb => ?_⟩
      have hjm : j.val < m := by
        have := j.isLt; by_contra hge; exact hjb (Fin.ext (by simp; omega))
      exact hrest ⟨j.val, hjm⟩
        (fun heq => hja (Fin.ext (by have := congrArg Fin.val heq; simp [Fin.castSucc] at this ⊢; exact this)))
theorem cocycleOddEven_b {q n : Nat} (hq : q % 2 = 0) (t : Tuple (q + 1) n) :
    pair (cocycleOddEven q n) (bBasis t) = 0 := by
  unfold bBasis
  rw [pair_add, pair_sumChainFin, pair_smul, pair_delta]
  by_cases hcnt : oddCount t.1 = q + 1
  · rcases exists_one_even (q + 2) t.1 (by omega) with ⟨k, hk0, hk1⟩
    have hterm : ∀ i : Fin (q + 1),
        pair (cocycleOddEven q n)
          (chainSmul (sign i.val * mulMono (t.1 ⟨i.val, by omega⟩) (t.1 ⟨i.val + 1, by omega⟩))
            (delta (faceTuple i t))) =
        if i.val = k.val ∨ i.val + 1 = k.val then sign i.val else 0 := by
      intro i
      rw [pair_smul, pair_delta]
      by_cases hi : i.val = k.val ∨ i.val + 1 = k.val
      · simp only [hi, ↓reduceIte]
        have hnot : ¬ (t.1 ⟨i.val, by omega⟩ % 2 = 1 ∧ t.1 ⟨i.val + 1, by omega⟩ % 2 = 1) := by
          rcases hi with h1 | h2
          · have heq : (⟨i.val, by omega⟩ : Fin (q + 2)) = k := Fin.ext h1
            rw [heq]; omega
          · have heq : (⟨i.val + 1, by omega⟩ : Fin (q + 2)) = k := Fin.ext h2
            rw [heq]; omega
        rw [mulMono_eq_one hnot, Rat.mul_one]
        have hc1 : cocycleOddEven q n (faceTuple i t) = 1 := by
          unfold cocycleOddEven faceTuple
          rw [oddCount_faceFun i t.1 hnot, hcnt]; simp
        rw [hc1, Rat.mul_one]
      · simp only [hi, ↓reduceIte]
        have h1 : t.1 ⟨i.val, by omega⟩ % 2 = 1 :=
          hk1 ⟨i.val, by omega⟩ (fun heq => hi (Or.inl (congrArg Fin.val heq)))
        have h2 : t.1 ⟨i.val + 1, by omega⟩ % 2 = 1 :=
          hk1 ⟨i.val + 1, by omega⟩ (fun heq => hi (Or.inr (congrArg Fin.val heq)))
        rw [mulMono_eq_zero h1 h2, Rat.mul_zero, Rat.zero_mul]
    have hfun_eq :
        (fun i : Fin (q + 1) =>
          pair (cocycleOddEven q n)
            (chainSmul (sign i.val * mulMono (t.1 ⟨i.val, by omega⟩) (t.1 ⟨i.val + 1, by omega⟩))
              (delta (faceTuple i t)))) =
        (fun i : Fin (q + 1) => if i.val = k.val ∨ i.val + 1 = k.val then sign i.val else 0) :=
      funext hterm
    rw [hfun_eq]
    by_cases hk0' : k.val = 0
    · have hsum : srf (fun i : Fin (q + 1) =>
          if i.val = k.val ∨ i.val + 1 = k.val then sign i.val else 0) = 1 := by
        rw [srf1 ⟨0, Nat.zero_lt_succ q⟩ _ (fun i hi => by
          have : i.val ≠ 0 := fun h0 => hi (Fin.ext h0)
          simp [show ¬ (i.val = k.val ∨ i.val + 1 = k.val) by omega])]
        simp [hk0', sign_zero]
      have hnot : ¬ (t.1 ⟨q + 1, by omega⟩ % 2 = 1 ∧ t.1 ⟨0, by omega⟩ % 2 = 1) := by
        have heq : (⟨0, by omega⟩ : Fin (q + 2)) = k := Fin.ext hk0'.symm
        rw [heq]; omega
      have hc1 : cocycleOddEven q n (faceLastTuple t) = 1 := by
        unfold cocycleOddEven faceLastTuple
        rw [oddCount_faceLastFun t.1 hnot, hcnt]; simp
      rw [hsum, mulMono_eq_one hnot, hc1, Rat.mul_one, Rat.mul_one, sign_succ, sign_even hq,
        Rat.add_neg_cancel]
    · by_cases hklast : k.val = q + 1
      · have hsum : srf (fun i : Fin (q + 1) =>
            if i.val = k.val ∨ i.val + 1 = k.val then sign i.val else 0) = 1 := by
          rw [srf1 ⟨q, Nat.lt_succ_self q⟩ _ (fun i hi => by
            have : i.val ≠ q := fun hq' => hi (Fin.ext hq')
            simp [show ¬ (i.val = k.val ∨ i.val + 1 = k.val) by omega])]
          simp [hklast, sign_even hq]
        have hnot : ¬ (t.1 ⟨q + 1, by omega⟩ % 2 = 1 ∧ t.1 ⟨0, by omega⟩ % 2 = 1) := by
          have heq : (⟨q + 1, by omega⟩ : Fin (q + 2)) = k := Fin.ext hklast.symm
          rw [heq]; omega
        have hc1 : cocycleOddEven q n (faceLastTuple t) = 1 := by
          unfold cocycleOddEven faceLastTuple
          rw [oddCount_faceLastFun t.1 hnot, hcnt]; simp
        rw [hsum, mulMono_eq_one hnot, hc1, Rat.mul_one, Rat.mul_one, sign_succ, sign_even hq,
          Rat.add_neg_cancel]
      · have h1 : t.1 ⟨q + 1, by omega⟩ % 2 = 1 :=
          hk1 ⟨q + 1, by omega⟩ (fun heq => hklast (congrArg Fin.val heq).symm)
        have h2 : t.1 ⟨0, by omega⟩ % 2 = 1 :=
          hk1 ⟨0, by omega⟩ (fun heq => hk0' (congrArg Fin.val heq).symm)
        rw [mulMono_eq_zero h1 h2, Rat.mul_zero, Rat.zero_mul, Rat.add_zero]
        have hklt : k.val < q + 1 := by have := k.isLt; omega
        have hkm1 : k.val - 1 < q + 1 := by omega
        rw [sumRatFin_two ⟨k.val - 1, hkm1⟩ ⟨k.val, hklt⟩
          (by intro h; have := congrArg Fin.val h; simp at this; omega)
          _ (fun i h1' h2' => by
            have hn1 : i.val ≠ k.val - 1 := fun h => h1' (Fin.ext h)
            have hn2 : i.val ≠ k.val := fun h => h2' (Fin.ext h)
            simp [show ¬ (i.val = k.val ∨ i.val + 1 = k.val) by omega])]
        simp only [show k.val - 1 + 1 = k.val by omega, or_true, true_or, ↓reduceIte]
        have hk1eq : k.val = (k.val - 1) + 1 := by omega
        conv => lhs; arg 2; rw [hk1eq, sign_succ]
        exact Rat.add_neg_cancel _
  · have hsum0 : srf (fun i : Fin (q + 1) =>
        pair (cocycleOddEven q n)
          (chainSmul (sign i.val * mulMono (t.1 ⟨i.val, by omega⟩) (t.1 ⟨i.val + 1, by omega⟩))
            (delta (faceTuple i t)))) = 0 := by
      apply srfZ
      intro i
      rw [pair_smul, pair_delta]
      by_cases hm : t.1 ⟨i.val, by omega⟩ % 2 = 1 ∧ t.1 ⟨i.val + 1, by omega⟩ % 2 = 1
      · rw [mulMono_eq_zero hm.1 hm.2, Rat.mul_zero, Rat.zero_mul]
      · have hc0 : cocycleOddEven q n (faceTuple i t) = 0 := by
          unfold cocycleOddEven faceTuple
          rw [oddCount_faceFun i t.1 hm]; simp [hcnt]
        rw [hc0, Rat.mul_zero]
    have hlast0 :
        sign (q + 1) * mulMono (t.1 ⟨q + 1, by omega⟩) (t.1 ⟨0, by omega⟩) *
          cocycleOddEven q n (faceLastTuple t) = 0 := by
      by_cases hm : t.1 ⟨q + 1, by omega⟩ % 2 = 1 ∧ t.1 ⟨0, by omega⟩ % 2 = 1
      · rw [mulMono_eq_zero hm.1 hm.2, Rat.mul_zero, Rat.zero_mul]
      · have hc0 : cocycleOddEven q n (faceLastTuple t) = 0 := by
          unfold cocycleOddEven faceLastTuple
          rw [oddCount_faceLastFun t.1 hm]; simp [hcnt]
        rw [hc0, Rat.mul_zero]
    rw [hsum0, hlast0, Rat.add_zero]
theorem cocycleOddOdd_eval_unique {q n : Nat} (t : Tuple q n) (k : Fin (q + 1))
    (hk0 : t.1 k % 2 = 0) (hk1 : ∀ j : Fin (q + 1), j ≠ k → t.1 j % 2 = 1) :
    cocycleOddOdd q n t = sign k.val * ((t.1 k / 2 : Nat) : Rat) := by
  have hcnt : oddCount t.1 = q := by
    have haux : ∀ (m : Nat) (f : Fin m → Nat) (r : Fin m),
        f r % 2 = 0 → (∀ j : Fin m, j ≠ r → f j % 2 = 1) → oddCount f + 1 = m := by
      intro m
      induction m with
      | zero => intro _ r; exact Fin.elim0 r
      | succ m ih =>
        intro f r hr0 hr1
        unfold oddCount
        by_cases hrm : r.val < m
        · have hlast : f ⟨m, Nat.lt_succ_self m⟩ % 2 = 1 :=
            hr1 _ (fun heq => by have := congrArg Fin.val heq; simp at this; omega)
          have hprev := ih (fun j : Fin m => f j.castSucc) ⟨r.val, hrm⟩ hr0
            (fun j hj => hr1 j.castSucc (fun heq => hj (Fin.ext (by
              have := congrArg Fin.val heq; simp [Fin.castSucc] at this; exact this))))
          simp [hlast]; omega
        · have heq : r = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (show r.val = m by have := r.isLt; omega)
          subst heq
          have hall : ∀ j : Fin m, f j.castSucc % 2 = 1 := fun j =>
            hr1 j.castSucc (fun h => by have := congrArg Fin.val h; simp [Fin.castSucc] at this; have := j.isLt; omega)
          have hprev := (oddCount_eq_len_iff (fun j : Fin m => f j.castSucc)).mpr hall
          simp [show f ⟨m, Nat.lt_succ_self m⟩ % 2 ≠ 1 by omega, hprev]
    have := haux (q + 1) t.1 k hk0 hk1
    omega
  unfold cocycleOddOdd
  simp only [hcnt, ↓reduceIte]
  rw [srf1 k _ (fun i hi => by have := hk1 i hi; simp [show t.1 i % 2 ≠ 0 by omega])]
  simp [hk0]
theorem cocycleOddOdd_face_merge_odd {q n : Nat} (t : Tuple (q + 1) n)
    (a b : Fin (q + 2)) (_ha0 : t.1 a % 2 = 0) (hb0 : t.1 b % 2 = 0)
    (hrest : ∀ j : Fin (q + 2), j ≠ a → j ≠ b → t.1 j % 2 = 1)
    (i : Fin (q + 1)) (k : Fin (q + 1))
    (hnot : ¬ (t.1 ⟨i.val, by omega⟩ % 2 = 1 ∧ t.1 ⟨i.val + 1, by omega⟩ % 2 = 1))
    (hmerge : (t.1 ⟨i.val, by omega⟩ + t.1 ⟨i.val + 1, by omega⟩) % 2 = 1)
    (hk_val : (faceTuple i t).1 k = t.1 b)
    (hk_src : ∀ j : Fin (q + 1), j ≠ k → j.val ≠ i.val →
      (if j.val < i.val then (⟨j.val, by omega⟩ : Fin (q + 2)) else ⟨j.val + 1, by omega⟩) ≠ a ∧
      (if j.val < i.val then (⟨j.val, by omega⟩ : Fin (q + 2)) else ⟨j.val + 1, by omega⟩) ≠ b) :
    pair (cocycleOddOdd q n)
      (chainSmul (sign i.val * mulMono (t.1 ⟨i.val, by omega⟩) (t.1 ⟨i.val + 1, by omega⟩))
        (delta (faceTuple i t))) =
    sign i.val * sign k.val * ((t.1 b / 2 : Nat) : Rat) := by
  rw [pair_smul, pair_delta, mulMono_eq_one hnot, Rat.mul_one, Rat.mul_assoc]
  congr 1
  rw [cocycleOddOdd_eval_unique (faceTuple i t) k (by rw [hk_val]; exact hb0) (fun j hj => ?_), hk_val]
  unfold faceTuple faceFun
  by_cases h1 : j.val < i.val
  · simp only [h1, ↓reduceDIte]
    have hsrc := hk_src j hj (by omega)
    simp only [h1, ↓reduceIte] at hsrc
    exact hrest _ hsrc.1 hsrc.2
  · by_cases h2 : j.val = i.val
    · simp only [h1, ↓reduceDIte]
      simp only [h2, ↓reduceDIte]
      exact hmerge
    · simp only [h1, h2, ↓reduceDIte]
      have hsrc := hk_src j hj h2
      simp only [h1, ↓reduceIte] at hsrc
      exact hrest _ hsrc.1 hsrc.2
theorem cocycleOddOdd_b {q n : Nat} (hq : q % 2 = 1) (t : Tuple (q + 1) n) :
    pair (cocycleOddOdd q n) (bBasis t) = 0 := by
  unfold bBasis
  rw [pair_add, pair_sumChainFin, pair_smul, pair_delta]
  by_cases hcnt : oddCount t.1 = q
  · rcases exists_two_even (q + 2) t.1 (by omega) with ⟨a, b, hab, ha0, hb0, hrest⟩
    let da : Rat := ((t.1 a / 2 : Nat) : Rat)
    let db : Rat := ((t.1 b / 2 : Nat) : Rat)
    let term : Fin (q + 1) → Rat := fun i =>
      pair (cocycleOddOdd q n)
        (chainSmul (sign i.val * mulMono (t.1 ⟨i.val, by omega⟩) (t.1 ⟨i.val + 1, by omega⟩))
          (delta (faceTuple i t)))
    change srf term +
      sign (q + 1) * mulMono (t.1 ⟨q + 1, by omega⟩) (t.1 ⟨0, by omega⟩) *
        cocycleOddOdd q n (faceLastTuple t) = 0
    have hsign_q1 : sign (q + 1) = 1 := by rw [sign_succ, sign_odd hq, Rat.neg_neg]
    have hsign_q : sign q = -1 := sign_odd hq
    have hterm_eval : ∀ i : Fin (q + 1),
        term i =
          (if i.val = b.val ∨ i.val + 1 = b.val then
            sign i.val * sign (if a.val < i.val then a.val else if a.val = i.val then a.val else a.val - 1) * da
          else 0) +
          (if i.val = a.val ∨ i.val + 1 = a.val then
            sign i.val * sign (if b.val < i.val then b.val else if b.val = i.val then b.val else b.val - 1) * db
          else 0) := by
      intro i
      by_cases hia : i.val = a.val ∨ i.val + 1 = a.val
      · by_cases hib : i.val = b.val ∨ i.val + 1 = b.val
        ·
          have hia_eq : i.val = a.val := by omega
          have hib_eq : b.val = a.val + 1 := by omega
          simp only [hia, hib, ↓reduceIte]
          have hnot : ¬ (t.1 ⟨i.val, by omega⟩ % 2 = 1 ∧ t.1 ⟨i.val + 1, by omega⟩ % 2 = 1) := by
            have : (⟨i.val, by omega⟩ : Fin (q + 2)) = a := Fin.ext hia_eq
            rw [this]; omega
          have hfval : (faceTuple i t).1 i = t.1 a + t.1 b := by
            unfold faceTuple faceFun
            simp only [Nat.lt_irrefl, ↓reduceDIte]
            have h1 : (⟨i.val, by omega⟩ : Fin (q + 2)) = a := Fin.ext hia_eq
            have h2 : (⟨i.val + 1, by omega⟩ : Fin (q + 2)) = b := Fin.ext (by dsimp; try omega)
            rw [h1, h2]
          unfold term
          rw [pair_smul, pair_delta, mulMono_eq_one hnot, Rat.mul_one]
          rw [cocycleOddOdd_eval_unique (faceTuple i t) i (by rw [hfval]; omega) (fun j hj => by
            unfold faceTuple faceFun
            by_cases h1 : j.val < i.val
            · simp only [h1, ↓reduceDIte]
              exact hrest _ (fun heq => by have := congrArg Fin.val heq; simp at this; omega)
                (fun heq => by have := congrArg Fin.val heq; simp at this; omega)
            · have h2 : j.val ≠ i.val := fun h => hj (Fin.ext h)
              simp only [h1, h2, ↓reduceDIte]
              exact hrest _ (fun heq => by have := congrArg Fin.val heq; simp at this; omega)
                (fun heq => by have := congrArg Fin.val heq; simp at this; omega))]
          rw [hfval, ← Rat.mul_assoc, sign_mul_self, Rat.one_mul]
          have hdiv : (t.1 a + t.1 b) / 2 = t.1 a / 2 + t.1 b / 2 := by omega
          rw [hdiv, Rat.natCast_add]
          have hc1 : (if a.val < i.val then a.val else if a.val = i.val then a.val else a.val - 1) = i.val := by split_ifs <;> omega
          have hc2 : (if b.val < i.val then b.val else if b.val = i.val then b.val else b.val - 1) = i.val := by split_ifs <;> omega
          rw [hc1, hc2, sign_mul_self, Rat.one_mul, Rat.one_mul]
        ·
          simp only [hia, hib, ↓reduceIte, Rat.zero_add]
          have hnot : ¬ (t.1 ⟨i.val, by omega⟩ % 2 = 1 ∧ t.1 ⟨i.val + 1, by omega⟩ % 2 = 1) := by
            rcases hia with h1 | h2
            · have : (⟨i.val, by omega⟩ : Fin (q + 2)) = a := Fin.ext h1; rw [this]; omega
            · have : (⟨i.val + 1, by omega⟩ : Fin (q + 2)) = a := Fin.ext h2; rw [this]; omega
          have hmerge : (t.1 ⟨i.val, by omega⟩ + t.1 ⟨i.val + 1, by omega⟩) % 2 = 1 := by
            rcases hia with h1 | h2
            · have ha' : (⟨i.val, by omega⟩ : Fin (q + 2)) = a := Fin.ext h1
              have ho : t.1 ⟨i.val + 1, by omega⟩ % 2 = 1 :=
                hrest _ (fun heq => by have := congrArg Fin.val heq; simp at this; omega)
                  (fun heq => by have := congrArg Fin.val heq; simp at this; omega)
              rw [ha']; omega
            · have ha' : (⟨i.val + 1, by omega⟩ : Fin (q + 2)) = a := Fin.ext h2
              have ho : t.1 ⟨i.val, by omega⟩ % 2 = 1 :=
                hrest _ (fun heq => by have := congrArg Fin.val heq; simp at this; omega)
                  (fun heq => by have := congrArg Fin.val heq; simp at this; omega)
              rw [ha']; omega
          have hbi : i.val < b.val := by omega
          have hbm1 : b.val - 1 < q + 1 := by have := b.isLt; omega
          have hcond : (if b.val < i.val then b.val else if b.val = i.val then b.val else b.val - 1) = b.val - 1 := by split_ifs <;> omega
          rw [hcond]
          exact cocycleOddOdd_face_merge_odd t a b ha0 hb0 hrest i ⟨b.val - 1, hbm1⟩ hnot hmerge
            (by unfold faceTuple faceFun
                have h1 : ¬ (b.val - 1 < i.val) := by omega
                have h2 : ¬ (b.val - 1 = i.val) := by omega
                simp only [h1, h2, ↓reduceDIte]
                exact congrArg t.1 (Fin.ext (by simp; omega)))
            (fun j hj hji => by
              have hjne : j.val ≠ b.val - 1 := fun h => hj (Fin.ext h)
              by_cases h1 : j.val < i.val
              · simp only [h1, ↓reduceIte]
                exact ⟨fun heq => by have := congrArg Fin.val heq; simp at this; omega,
                  fun heq => by have := congrArg Fin.val heq; simp at this; omega⟩
              · simp only [h1, ↓reduceIte]
                exact ⟨fun heq => by have := congrArg Fin.val heq; simp at this; omega,
                  fun heq => by have := congrArg Fin.val heq; simp at this; omega⟩)
      · by_cases hib : i.val = b.val ∨ i.val + 1 = b.val
        ·
          simp only [hia, hib, ↓reduceIte, Rat.add_zero]
          have hnot : ¬ (t.1 ⟨i.val, by omega⟩ % 2 = 1 ∧ t.1 ⟨i.val + 1, by omega⟩ % 2 = 1) := by
            rcases hib with h1 | h2
            · have : (⟨i.val, by omega⟩ : Fin (q + 2)) = b := Fin.ext h1; rw [this]; omega
            · have : (⟨i.val + 1, by omega⟩ : Fin (q + 2)) = b := Fin.ext h2; rw [this]; omega
          have hmerge : (t.1 ⟨i.val, by omega⟩ + t.1 ⟨i.val + 1, by omega⟩) % 2 = 1 := by
            rcases hib with h1 | h2
            · have hb' : (⟨i.val, by omega⟩ : Fin (q + 2)) = b := Fin.ext h1
              have ho : t.1 ⟨i.val + 1, by omega⟩ % 2 = 1 :=
                hrest _ (fun heq => by have := congrArg Fin.val heq; simp at this; omega)
                  (fun heq => by have := congrArg Fin.val heq; simp at this; omega)
              rw [hb']; omega
            · have hb' : (⟨i.val + 1, by omega⟩ : Fin (q + 2)) = b := Fin.ext h2
              have ho : t.1 ⟨i.val, by omega⟩ % 2 = 1 :=
                hrest _ (fun heq => by have := congrArg Fin.val heq; simp at this; omega)
                  (fun heq => by have := congrArg Fin.val heq; simp at this; omega)
              rw [hb']; omega
          have hai : a.val < i.val := by omega
          have ha_lt : a.val < q + 1 := by have := i.isLt; omega
          have hcond : (if a.val < i.val then a.val else if a.val = i.val then a.val else a.val - 1) = a.val := by split_ifs <;> omega
          rw [hcond]
          exact cocycleOddOdd_face_merge_odd t b a hb0 ha0 (fun j h1 h2 => hrest j h2 h1) i ⟨a.val, ha_lt⟩ hnot hmerge
            (by unfold faceTuple faceFun; simp only [hai, ↓reduceDIte])
            (fun j hj hji => by
              have hjne : j.val ≠ a.val := fun h => hj (Fin.ext h)
              by_cases h1 : j.val < i.val
              · simp only [h1, ↓reduceIte]
                exact ⟨fun heq => by have := congrArg Fin.val heq; simp at this; omega,
                  fun heq => hjne (congrArg Fin.val heq)⟩
              · simp only [h1, ↓reduceIte]
                exact ⟨fun heq => by have := congrArg Fin.val heq; simp at this; omega,
                  fun heq => by have := congrArg Fin.val heq; simp at this; omega⟩)
        ·
          simp only [hia, hib, ↓reduceIte, Rat.add_zero]
          unfold term
          rw [pair_smul, pair_delta]
          have ho1 : t.1 ⟨i.val, by omega⟩ % 2 = 1 :=
            hrest _ (fun heq => hia (Or.inl (congrArg Fin.val heq)))
              (fun heq => hib (Or.inl (congrArg Fin.val heq)))
          have ho2 : t.1 ⟨i.val + 1, by omega⟩ % 2 = 1 :=
            hrest _ (fun heq => hia (Or.inr (congrArg Fin.val heq)))
              (fun heq => hib (Or.inr (congrArg Fin.val heq)))
          rw [mulMono_eq_zero ho1 ho2, Rat.mul_zero, Rat.zero_mul]
    have hlast_eval :
        sign (q + 1) * mulMono (t.1 ⟨q + 1, by omega⟩) (t.1 ⟨0, by omega⟩) *
          cocycleOddOdd q n (faceLastTuple t) =
        (if b.val = q + 1 then sign a.val * da else 0) +
        (if a.val = 0 then sign b.val * db else 0) := by
      rw [hsign_q1, Rat.one_mul]
      by_cases ha0' : a.val = 0
      · by_cases hblast : b.val = q + 1
        · simp only [ha0', hblast, ↓reduceIte]
          have hnot : ¬ (t.1 ⟨q + 1, by omega⟩ % 2 = 1 ∧ t.1 ⟨0, by omega⟩ % 2 = 1) := by
            have : (⟨0, by omega⟩ : Fin (q + 2)) = a := Fin.ext ha0'.symm; rw [this]; omega
          rw [mulMono_eq_one hnot, Rat.one_mul]
          have hfval : (faceLastTuple t).1 ⟨0, Nat.zero_lt_succ q⟩ = t.1 b + t.1 a := by
            unfold faceLastTuple faceLastFun; simp only [↓reduceDIte]
            have h1 : (⟨q + 1, by omega⟩ : Fin (q + 2)) = b := Fin.ext hblast.symm
            have h2 : (⟨0, by omega⟩ : Fin (q + 2)) = a := Fin.ext ha0'.symm
            rw [h1, h2]
          rw [cocycleOddOdd_eval_unique (faceLastTuple t) ⟨0, Nat.zero_lt_succ q⟩ (by rw [hfval]; omega) (fun j hj => by
            unfold faceLastTuple faceLastFun
            have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
            simp only [hj0, ↓reduceDIte]
            exact hrest _ (fun heq => by have : j.val = a.val := congrArg Fin.val heq; omega)
              (fun heq => by have : j.val = b.val := congrArg Fin.val heq; have := j.isLt; omega))]
          rw [hfval, sign_zero, Rat.one_mul, hsign_q1, Rat.one_mul, Rat.one_mul]
          have hdiv : (t.1 b + t.1 a) / 2 = t.1 b / 2 + t.1 a / 2 := by omega
          rw [hdiv, Rat.natCast_add, Rat.add_comm]
        · simp only [ha0', hblast, ↓reduceIte, Rat.zero_add]
          have hnot : ¬ (t.1 ⟨q + 1, by omega⟩ % 2 = 1 ∧ t.1 ⟨0, by omega⟩ % 2 = 1) := by
            have : (⟨0, by omega⟩ : Fin (q + 2)) = a := Fin.ext ha0'.symm; rw [this]; omega
          rw [mulMono_eq_one hnot, Rat.one_mul]
          have hblt : b.val < q + 1 := by have := b.isLt; omega
          have hfval : (faceLastTuple t).1 ⟨b.val, hblt⟩ = t.1 b := by
            unfold faceLastTuple faceLastFun
            simp only [show b.val ≠ 0 by omega, ↓reduceDIte]
          rw [cocycleOddOdd_eval_unique (faceLastTuple t) ⟨b.val, hblt⟩ (by rw [hfval]; exact hb0) (fun j hj => by
            unfold faceLastTuple faceLastFun
            by_cases hj0 : j.val = 0
            · simp only [hj0, ↓reduceDIte]
              have ha' : (⟨0, by omega⟩ : Fin (q + 2)) = a := Fin.ext ha0'.symm
              have ho : t.1 ⟨q + 1, by omega⟩ % 2 = 1 :=
                hrest _ (fun heq => by have := congrArg Fin.val heq; simp at this; omega)
                  (fun heq => hblast (congrArg Fin.val heq).symm)
              rw [ha']; omega
            · simp only [hj0, ↓reduceDIte]
              exact hrest _ (fun heq => by have := congrArg Fin.val heq; simp at this; omega)
                (fun heq => hj (Fin.ext (by have := congrArg Fin.val heq; exact this))))]
          rw [hfval]
      · by_cases hblast : b.val = q + 1
        · simp only [ha0', hblast, ↓reduceIte, Rat.add_zero]
          have hnot : ¬ (t.1 ⟨q + 1, by omega⟩ % 2 = 1 ∧ t.1 ⟨0, by omega⟩ % 2 = 1) := by
            have : (⟨q + 1, by omega⟩ : Fin (q + 2)) = b := Fin.ext hblast.symm; rw [this]; omega
          rw [mulMono_eq_one hnot, Rat.one_mul]
          have halt : a.val < q + 1 := by have := b.isLt; omega
          have hfval : (faceLastTuple t).1 ⟨a.val, halt⟩ = t.1 a := by
            unfold faceLastTuple faceLastFun
            simp only [ha0', ↓reduceDIte]
          rw [cocycleOddOdd_eval_unique (faceLastTuple t) ⟨a.val, halt⟩ (by rw [hfval]; exact ha0) (fun j hj => by
            unfold faceLastTuple faceLastFun
            by_cases hj0 : j.val = 0
            · simp only [hj0, ↓reduceDIte]
              have hb' : (⟨q + 1, by omega⟩ : Fin (q + 2)) = b := Fin.ext hblast.symm
              have ho : t.1 ⟨0, by omega⟩ % 2 = 1 :=
                hrest _ (fun heq => ha0' (congrArg Fin.val heq).symm)
                  (fun heq => by have := congrArg Fin.val heq; simp at this; omega)
              rw [hb']; omega
            · simp only [hj0, ↓reduceDIte]
              exact hrest _ (fun heq => hj (Fin.ext (by have := congrArg Fin.val heq; exact this)))
                (fun heq => by have : j.val = b.val := congrArg Fin.val heq; have := j.isLt; omega))]
          rw [hfval]
        · simp only [ha0', hblast, ↓reduceIte, Rat.add_zero]
          have ho1 : t.1 ⟨q + 1, by omega⟩ % 2 = 1 :=
            hrest _ (fun heq => by have := congrArg Fin.val heq; simp at this; omega)
              (fun heq => hblast (congrArg Fin.val heq).symm)
          have ho2 : t.1 ⟨0, by omega⟩ % 2 = 1 :=
            hrest _ (fun heq => ha0' (congrArg Fin.val heq).symm)
              (fun heq => by have := congrArg Fin.val heq; simp at this; omega)
          rw [mulMono_eq_zero ho1 ho2, Rat.zero_mul]
    rw [show term = fun i =>
          (if i.val = b.val ∨ i.val + 1 = b.val then
            sign i.val * sign (if a.val < i.val then a.val else if a.val = i.val then a.val else a.val - 1) * da
          else 0) +
          (if i.val = a.val ∨ i.val + 1 = a.val then
            sign i.val * sign (if b.val < i.val then b.val else if b.val = i.val then b.val else b.val - 1) * db
          else 0) from funext hterm_eval]
    rw [srfA, hlast_eval]
    have hda_zero :
        srf (fun i : Fin (q + 1) =>
          if i.val = b.val ∨ i.val + 1 = b.val then
            sign i.val * sign (if a.val < i.val then a.val else if a.val = i.val then a.val else a.val - 1) * da
          else 0) +
        (if b.val = q + 1 then sign a.val * da else 0) = 0 := by
      have hbm1 : b.val - 1 < q + 1 := by have := b.isLt; omega
      by_cases hblast : b.val = q + 1
      · simp only [hblast, ↓reduceIte]
        rw [srf1 ⟨q, Nat.lt_succ_self q⟩ _ (fun i hi => by
          have : i.val ≠ q := fun h => hi (Fin.ext h)
          have := i.isLt
          simp only [show ¬ (i.val = q + 1 ∨ i.val + 1 = q + 1) by omega, ↓reduceIte])]
        have hcond : (if a.val < q then a.val else if a.val = q then a.val else a.val - 1) = a.val := by split_ifs <;> omega
        simp only [or_true, ↓reduceIte, hcond, hsign_q, Rat.neg_mul, Rat.one_mul]
        rw [Rat.add_comm, Rat.add_neg_cancel]
      · simp only [hblast, ↓reduceIte, Rat.add_zero]
        have hblt : b.val < q + 1 := by have := b.isLt; omega
        rw [sumRatFin_two ⟨b.val - 1, hbm1⟩ ⟨b.val, hblt⟩
          (by intro h; have := congrArg Fin.val h; simp at this; omega)
          _ (fun i h1 h2 => by
            have hn1 : i.val ≠ b.val - 1 := fun h => h1 (Fin.ext h)
            have hn2 : i.val ≠ b.val := fun h => h2 (Fin.ext h)
            simp [show ¬ (i.val = b.val ∨ i.val + 1 = b.val) by omega])]
        have hc1 : (if a.val < b.val - 1 then a.val else if a.val = b.val - 1 then a.val else a.val - 1) = a.val := by split_ifs <;> omega
        have hc2 : (if a.val < b.val then a.val else if a.val = b.val then a.val else a.val - 1) = a.val := by split_ifs <;> omega
        simp only [show b.val - 1 + 1 = b.val by omega, or_true, true_or, ↓reduceIte, hc1, hc2]
        have hsb : b.val = (b.val - 1) + 1 := by omega
        conv => lhs; arg 2; arg 1; arg 1; rw [hsb, sign_succ]
        rw [Rat.neg_mul, Rat.neg_mul, Rat.add_neg_cancel]
    have hdb_zero :
        srf (fun i : Fin (q + 1) =>
          if i.val = a.val ∨ i.val + 1 = a.val then
            sign i.val * sign (if b.val < i.val then b.val else if b.val = i.val then b.val else b.val - 1) * db
          else 0) +
        (if a.val = 0 then sign b.val * db else 0) = 0 := by
      have halt : a.val < q + 1 := by have := b.isLt; omega
      by_cases ha0' : a.val = 0
      · simp only [ha0', ↓reduceIte]
        rw [srf1 ⟨0, Nat.zero_lt_succ q⟩ _ (fun i hi => by
          have : i.val ≠ 0 := fun h => hi (Fin.ext h)
          simp only [show ¬ (i.val = 0 ∨ i.val + 1 = 0) by omega, ↓reduceIte])]
        have hcond : (if b.val < 0 then b.val else if b.val = 0 then b.val else b.val - 1) = b.val - 1 := by split_ifs <;> omega
        simp only [true_or, ↓reduceIte, hcond, sign_zero, Rat.one_mul]
        have hsb : b.val = (b.val - 1) + 1 := by omega
        conv => lhs; arg 2; arg 1; rw [hsb, sign_succ]
        rw [Rat.neg_mul, Rat.add_neg_cancel]
      · simp only [ha0', ↓reduceIte, Rat.add_zero]
        have ham1 : a.val - 1 < q + 1 := by omega
        rw [sumRatFin_two ⟨a.val - 1, ham1⟩ ⟨a.val, halt⟩
          (by intro h; have := congrArg Fin.val h; simp at this; omega)
          _ (fun i h1 h2 => by
            have hn1 : i.val ≠ a.val - 1 := fun h => h1 (Fin.ext h)
            have hn2 : i.val ≠ a.val := fun h => h2 (Fin.ext h)
            simp [show ¬ (i.val = a.val ∨ i.val + 1 = a.val) by omega])]
        have hc1 : (if b.val < a.val - 1 then b.val else if b.val = a.val - 1 then b.val else b.val - 1) = b.val - 1 := by split_ifs <;> omega
        have hc2 : (if b.val < a.val then b.val else if b.val = a.val then b.val else b.val - 1) = b.val - 1 := by split_ifs <;> omega
        simp only [show a.val - 1 + 1 = a.val by omega, or_true, true_or, ↓reduceIte, hc1, hc2]
        have hsa : a.val = (a.val - 1) + 1 := by omega
        conv => lhs; arg 2; arg 1; arg 1; rw [hsa, sign_succ]
        rw [Rat.neg_mul, Rat.neg_mul, Rat.add_neg_cancel]
    have hrearr : ∀ x1 x2 y1 y2 : Rat, (x1 + x2) + (y1 + y2) = (x1 + y1) + (x2 + y2) := fun x1 x2 y1 y2 => by
      rw [Rat.add_assoc, ← Rat.add_assoc x2 y1 y2, Rat.add_comm x2 y1, Rat.add_assoc y1 x2 y2, ← Rat.add_assoc]
    rw [hrearr, hda_zero, hdb_zero, Rat.add_zero]
  · have hsum0 : srf (fun i : Fin (q + 1) =>
        pair (cocycleOddOdd q n)
          (chainSmul (sign i.val * mulMono (t.1 ⟨i.val, by omega⟩) (t.1 ⟨i.val + 1, by omega⟩))
            (delta (faceTuple i t)))) = 0 := by
      apply srfZ
      intro i
      rw [pair_smul, pair_delta]
      by_cases hm : t.1 ⟨i.val, by omega⟩ % 2 = 1 ∧ t.1 ⟨i.val + 1, by omega⟩ % 2 = 1
      · rw [mulMono_eq_zero hm.1 hm.2, Rat.mul_zero, Rat.zero_mul]
      · have hc0 : cocycleOddOdd q n (faceTuple i t) = 0 := by
          unfold cocycleOddOdd faceTuple
          rw [oddCount_faceFun i t.1 hm]; simp [hcnt]
        rw [hc0, Rat.mul_zero]
    have hlast0 :
        sign (q + 1) * mulMono (t.1 ⟨q + 1, by omega⟩) (t.1 ⟨0, by omega⟩) *
          cocycleOddOdd q n (faceLastTuple t) = 0 := by
      by_cases hm : t.1 ⟨q + 1, by omega⟩ % 2 = 1 ∧ t.1 ⟨0, by omega⟩ % 2 = 1
      · rw [mulMono_eq_zero hm.1 hm.2, Rat.mul_zero, Rat.zero_mul]
      · have hc0 : cocycleOddOdd q n (faceLastTuple t) = 0 := by
          unfold cocycleOddOdd faceLastTuple
          rw [oddCount_faceLastFun t.1 hm]; simp [hcnt]
        rw [hc0, Rat.mul_zero]
    rw [hsum0, hlast0, Rat.add_zero]
theorem nonvanishing_and_unique (q n : Nat) (hnz : IsNonzero q n) :
    ¬ IsCyclicBoundary q n (repCycle q n) ∧
    ∀ c : Chain q n, ∀ α β : Rat,
      IsCyclicBoundary q n (chainSub c (chainSmul α (repCycle q n))) →
      IsCyclicBoundary q n (chainSub c (chainSmul β (repCycle q n))) →
      β = α := by
  by_cases h0 : n = 0
  · subst h0
    have h := (case_n_zero q).1 hnz
    refine ⟨h.2.1, fun c α β hα hβ => ?_⟩
    have hqeven : q % 2 = 0 := by
      rcases hnz with ⟨_, hq⟩ | ⟨h', _, _⟩ | ⟨h', _⟩ <;> omega
    have hrep : repCycle q 0 = delta (zeroTuple q) := by unfold repCycle; simp [hqeven]
    have hbd0 : ∀ x : Chain q 0, IsCyclicBoundary q 0 x → x = chainZero := by
      intro x ⟨v, w, hvw⟩
      rw [hvw, chain_zero_eq_smul v, chain_zero_eq_smul w]
      unfold b cycOp
      rw [leS, leS]
      change chainAdd (chainSmul (v (zeroTuple (q + 1))) (b (delta (zeroTuple (q + 1)))))
          (chainSub (chainSmul (w (zeroTuple q)) (delta (zeroTuple q)))
            (chainSmul (w (zeroTuple q)) (cycOp (delta (zeroTuple q))))) = chainZero
      rw [b_zero_delta q, cycOp_zero_delta q, sign_even hqeven, one_chainSmul]
      simp only [hqeven, ↓reduceIte, zero_chainSmul, chainSmul_zero, chainZero_add, chainSub_self]
    have ha0 := congrFun (hbd0 _ hα) (zeroTuple q)
    have hb0 := congrFun (hbd0 _ hβ) (zeroTuple q)
    rw [hrep] at ha0 hb0
    unfold chainSub chainSmul delta chainZero at ha0 hb0
    simp only [↓reduceIte, Rat.mul_one] at ha0 hb0
    have hca : α = c (zeroTuple q) := by
      have := congrArg (fun x => α + x) ha0
      rw [Rat.add_zero, Rat.sub_eq_add_neg, Rat.add_comm (c (zeroTuple q)), ← Rat.add_assoc,
        Rat.add_neg_cancel, Rat.zero_add] at this
      exact this.symm
    have hcb : β = c (zeroTuple q) := by
      have := congrArg (fun x => β + x) hb0
      rw [Rat.add_zero, Rat.sub_eq_add_neg, Rat.add_comm (c (zeroTuple q)), ← Rat.add_assoc,
        Rat.add_neg_cancel, Rat.zero_add] at this
      exact this.symm
    rw [hcb, hca]
  · by_cases hq0 : q = 0
    · subst hq0
      have hrep : repCycle 0 n = delta (repTuple n (by omega)) := by
        unfold repCycle; simp only [h0, ↓reduceDIte]; rfl
      have hne : pair (cocycleQ0 n) (repCycle 0 n) ≠ 0 := by
        rw [hrep, pair_delta]; unfold cocycleQ0; intro h; cases h
      refine ⟨fun hbd => hne (pair_cyclicBoundary_zero (cocycleQ0 n) (cocycleQ0_b n) (cocycleQ0_cyc n) hbd),
        fun c α β hα hβ => unique_coeff_of_cocycle (cocycleQ0 n) (cocycleQ0_b n) (cocycleQ0_cyc n) hne hα hβ⟩
    · have hodd : n % 2 = 1 ∧ q < n := by
        rcases hnz with ⟨h, _⟩ | ⟨_, _, h⟩ | h
        · exact absurd h h0
        · exact absurd h hq0
        · exact h
      have hrep : repCycle q n = delta (repTuple (n - q) (by omega)) := by
        unfold repCycle; simp only [h0, hq0, hodd, and_self, ↓reduceDIte]; rfl
      by_cases hqe : q % 2 = 0
      · have hne : pair (cocycleOddEven q n) (repCycle q n) ≠ 0 := by
          rw [hrep, pair_delta]
          have hall : oddCount (repTuple (n - q) (by omega : n - q + q = n)).1 = q + 1 := by
            rw [oddCount_eq_len_iff]
            intro i
            unfold repTuple repFun
            by_cases hi : i.val = 0
            · simp [hi]; omega
            · simp [hi]
          unfold cocycleOddEven
          simp only [hall, ↓reduceIte]
          intro h; cases h
        refine ⟨fun hbd => hne (pair_cyclicBoundary_zero (cocycleOddEven q n) (cocycleOddEven_b hqe) (cocycleOddEven_cyc hqe) hbd),
          fun c α β hα hβ => unique_coeff_of_cocycle (cocycleOddEven q n) (cocycleOddEven_b hqe) (cocycleOddEven_cyc hqe) hne hα hβ⟩
      · have hqo : q % 2 = 1 := by omega
        have hne : pair (cocycleOddOdd q n) (repCycle q n) ≠ 0 := by
          rw [hrep, pair_delta]
          have hev := cocycleOddOdd_eval_unique (repTuple (n - q) (by omega : n - q + q = n))
            ⟨0, Nat.zero_lt_succ q⟩
            (by unfold repTuple repFun; simp; omega)
            (fun j hj => by
              unfold repTuple repFun
              have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
              simp [hj0])
          rw [hev, sign_zero, Rat.one_mul]
          unfold repTuple repFun
          simp only [↓reduceIte]
          have hpos : (n - q) / 2 ≠ 0 := by omega
          intro h
          exact hpos (Rat.natCast_inj.mp h)
        refine ⟨fun hbd => hne (pair_cyclicBoundary_zero (cocycleOddOdd q n) (cocycleOddOdd_b hqo) (cocycleOddOdd_cyc hqo) hbd),
          fun c α β hα hβ => unique_coeff_of_cocycle (cocycleOddOdd q n) (cocycleOddOdd_b hqo) (cocycleOddOdd_cyc hqo) hne hα hβ⟩
theorem linExt_add_fn {q q' n : Nat} (f g : Tuple q n → Chain q' n) (c : Chain q n) :
    chainAdd (linExt f c) (linExt g c) = linExt (fun t => chainAdd (f t) (g t)) c := by
  funext u; unfold chainAdd linExt
  rw [← foldl_add_distrib]
  apply foldl_add_ext; intro t _
  exact (Rat.mul_add (c t) (f t u) (g t u)).symm
theorem linExt_sub_fn {q q' n : Nat} (f g : Tuple q n → Chain q' n) (c : Chain q n) :
    chainSub (linExt f c) (linExt g c) = linExt (fun t => chainSub (f t) (g t)) c := by
  funext u; unfold chainSub linExt
  have hneg : - (allTuples q n).foldl (fun acc t => acc + c t * g t u) 0 =
      (-1 : Rat) * (allTuples q n).foldl (fun acc t => acc + c t * g t u) 0 := by
    rw [Rat.neg_mul, Rat.one_mul]
  rw [Rat.sub_eq_add_neg, hneg, ← foldl_add_smul_left, ← foldl_add_distrib]
  apply foldl_add_ext; intro t _
  rw [Rat.neg_mul, Rat.one_mul, ← Rat.mul_neg, ← Rat.mul_add, ← Rat.sub_eq_add_neg]
theorem sumFin_zero_fn : ∀ (m : Nat), sumFin (fun _ : Fin m => 0) = 0
  | 0 => rfl
  | m + 1 => by unfold sumFin; rw [sumFin_zero_fn m]; rfl
theorem scfA : ∀ {m q n : Nat} (g : Fin m → Chain q n) (u : Tuple q n),
    sumChainFin g u = srf (fun i => g i u)
  | 0, _, _, _, _ => rfl
  | m + 1, _, _, g, u => by
    unfold sumChainFin srf chainAdd
    rw [scfA (fun i : Fin m => g i.castSucc) u]
theorem srfE {m : Nat} {g1 g2 : Fin m → Rat} (h : ∀ i, g1 i = g2 i) :
    srf g1 = srf g2 := by
  have : g1 = g2 := funext h
  rw [this]
theorem srfS {m : Nat} (α : Rat) (g : Fin m → Rat) :
    srf (fun i => α * g i) = α * srf g := by
  induction m with
  | zero => simp [srf, Rat.mul_zero]
  | succ m ih =>
    unfold srf
    rw [ih (fun i : Fin m => g i.castSucc), Rat.mul_add]
theorem sumRatFin_comm : ∀ {m1 m2 : Nat} (g : Fin m1 → Fin m2 → Rat),
    srf (fun i => srf (fun j => g i j)) =
    srf (fun j => srf (fun i => g i j))
  | 0, m2, g => by
    simp only [srf]
    symm
    exact srfZ _ (fun _ => rfl)
  | m1 + 1, m2, g => by
    simp only [srf]
    rw [sumRatFin_comm (fun (i : Fin m1) j => g i.castSucc j), ← srfA]
theorem sumRatFin_reindex {m1 m2 : Nat} (f : Fin m1 → Fin m2) (g : Fin m2 → Fin m1)
    (hfg : ∀ j, f (g j) = j) (hgf : ∀ i, g (f i) = i) (h : Fin m2 → Rat) :
    srf (fun i => h (f i)) = srf h := by
  have h1 : srf (fun i => h (f i)) =
      srf (fun i => srf (fun j => if f i = j then h j else 0)) := by
    apply srfE
    intro i
    rw [srf1 (f i) _ (fun j hj => by simp [hj.symm])]
    simp
  rw [h1, sumRatFin_comm]
  apply srfE
  intro j
  rw [srf1 (g j) _ (fun i hi => by
    have hne : f i ≠ j := fun heq => hi (by rw [← hgf i, heq])
    simp [hne])]
  simp [hfg j]
theorem sumRatFin_reindex2 {m1 m2 n1 n2 : Nat}
    (to : Fin m1 → Fin m2 → Fin n1 × Fin n2)
    (inv : Fin n1 → Fin n2 → Fin m1 × Fin m2)
    (hto : ∀ j1 j2, to (inv j1 j2).1 (inv j1 j2).2 = (j1, j2))
    (hinv : ∀ i1 i2, inv (to i1 i2).1 (to i1 i2).2 = (i1, i2))
    (h : Fin n1 → Fin n2 → Rat) :
    srf (fun i1 => srf (fun i2 => h (to i1 i2).1 (to i1 i2).2)) =
    srf (fun j1 => srf (fun j2 => h j1 j2)) := by
  have h1 :
      srf (fun i1 => srf (fun i2 => h (to i1 i2).1 (to i1 i2).2)) =
      srf (fun i1 => srf (fun i2 =>
        srf (fun j1 => srf (fun j2 =>
          if to i1 i2 = (j1, j2) then h j1 j2 else 0)))) := by
    apply srfE; intro i1
    apply srfE; intro i2
    rw [srf1 (to i1 i2).1 _ (fun j1 hj1 => by
      apply srfZ; intro j2
      have hne : to i1 i2 ≠ (j1, j2) := fun heq => hj1 (congrArg Prod.fst heq).symm
      simp [hne])]
    rw [srf1 (to i1 i2).2 _ (fun j2 hj2 => by
      have hne : to i1 i2 ≠ ((to i1 i2).1, j2) := fun heq => hj2 (congrArg Prod.snd heq).symm
      simp [hne])]
    simp
  rw [h1]
  have hswap1 :
      srf (fun i1 => srf (fun i2 =>
        srf (fun j1 => srf (fun j2 =>
          if to i1 i2 = (j1, j2) then h j1 j2 else 0)))) =
      srf (fun j1 => srf (fun i1 => srf (fun i2 =>
        srf (fun j2 => if to i1 i2 = (j1, j2) then h j1 j2 else 0)))) := by
    have ha :
        srf (fun i1 => srf (fun i2 =>
          srf (fun j1 => srf (fun j2 =>
            if to i1 i2 = (j1, j2) then h j1 j2 else 0)))) =
        srf (fun i1 => srf (fun j1 =>
          srf (fun i2 => srf (fun j2 =>
            if to i1 i2 = (j1, j2) then h j1 j2 else 0)))) :=
      srfE (fun i1 => sumRatFin_comm _)
    rw [ha, sumRatFin_comm]
  rw [hswap1]
  apply srfE; intro j1
  have hswap2 :
      srf (fun i1 => srf (fun i2 =>
        srf (fun j2 => if to i1 i2 = (j1, j2) then h j1 j2 else 0))) =
      srf (fun j2 => srf (fun i1 => srf (fun i2 =>
        if to i1 i2 = (j1, j2) then h j1 j2 else 0))) := by
    have ha :
        srf (fun i1 => srf (fun i2 =>
          srf (fun j2 => if to i1 i2 = (j1, j2) then h j1 j2 else 0))) =
        srf (fun i1 => srf (fun j2 =>
          srf (fun i2 => if to i1 i2 = (j1, j2) then h j1 j2 else 0))) :=
      srfE (fun i1 => sumRatFin_comm _)
    rw [ha, sumRatFin_comm]
  rw [hswap2]
  apply srfE; intro j2
  rw [srf1 (inv j1 j2).1 _ (fun i1 hi1 => by
    apply srfZ; intro i2
    have hne : to i1 i2 ≠ (j1, j2) := fun heq => by
      have := hinv i1 i2
      rw [heq] at this
      exact hi1 (congrArg Prod.fst this).symm
    simp [hne])]
  rw [srf1 (inv j1 j2).2 _ (fun i2 hi2 => by
    have hne : to (inv j1 j2).1 i2 ≠ (j1, j2) := fun heq => by
      have := hinv (inv j1 j2).1 i2
      rw [heq] at this
      exact hi2 (congrArg Prod.snd this).symm
    simp [hne])]
  simp [hto j1 j2]
theorem srfSF : ∀ {m : Nat} (g : Fin (m + 1) → Rat),
    srf g = g ⟨0, Nat.zero_lt_succ m⟩ + srf (fun i : Fin m => g ⟨i.val + 1, by omega⟩)
  | 0, g => by
    simp [srf, Rat.zero_add, Rat.add_zero]
  | m + 1, g => by
    unfold srf
    rw [srfSF (fun i : Fin (m + 1) => g i.castSucc), Rat.add_assoc]
    rfl
theorem sumChainFin_ext {m q n : Nat} {g1 g2 : Fin m → Chain q n} (h : ∀ i, g1 i = g2 i) :
    sumChainFin g1 = sumChainFin g2 := by
  have : g1 = g2 := funext h
  rw [this]
theorem sumChainFin_add {m q n : Nat} (g1 g2 : Fin m → Chain q n) :
    sumChainFin (fun i => chainAdd (g1 i) (g2 i)) = chainAdd (sumChainFin g1) (sumChainFin g2) := by
  funext u
  rw [scfA, chainAdd, scfA, scfA, ← srfA]
  rfl
theorem sumChainFin_smul {m q n : Nat} (α : Rat) (g : Fin m → Chain q n) :
    sumChainFin (fun i => chainSmul α (g i)) = chainSmul α (sumChainFin g) := by
  funext u
  rw [scfA, chainSmul, scfA, ← srfS]
  rfl
theorem sumChainFin_zero {m q n : Nat} (g : Fin m → Chain q n) (h : ∀ i, g i = chainZero) :
    sumChainFin g = chainZero := by
  funext u
  rw [scfA]
  exact srfZ _ (fun i => by rw [h i]; rfl)
theorem sumChainFin_succ_first {m q n : Nat} (g : Fin (m + 1) → Chain q n) :
    sumChainFin g =
      chainAdd (g ⟨0, Nat.zero_lt_succ m⟩) (sumChainFin (fun i : Fin m => g ⟨i.val + 1, by omega⟩)) := by
  funext u
  rw [scfA, chainAdd, scfA]
  exact srfSF (fun i => g i u)
theorem sumChainFin_reindex {m1 m2 q n : Nat} (f : Fin m1 → Fin m2) (g : Fin m2 → Fin m1)
    (hfg : ∀ j, f (g j) = j) (hgf : ∀ i, g (f i) = i) (h : Fin m2 → Chain q n) :
    sumChainFin (fun i => h (f i)) = sumChainFin h := by
  funext u
  rw [scfA, scfA]
  exact sumRatFin_reindex f g hfg hgf (fun j => h j u)
theorem sumChainFin_reindex2 {m1 m2 n1 n2 q n : Nat}
    (to : Fin m1 → Fin m2 → Fin n1 × Fin n2)
    (inv : Fin n1 → Fin n2 → Fin m1 × Fin m2)
    (hto : ∀ j1 j2, to (inv j1 j2).1 (inv j1 j2).2 = (j1, j2))
    (hinv : ∀ i1 i2, inv (to i1 i2).1 (to i1 i2).2 = (i1, i2))
    (h : Fin n1 → Fin n2 → Chain q n) :
    sumChainFin (fun i1 => sumChainFin (fun i2 => h (to i1 i2).1 (to i1 i2).2)) =
    sumChainFin (fun j1 => sumChainFin (fun j2 => h j1 j2)) := by
  funext u
  rw [scfA, scfA]
  have hL : (fun i1 => sumChainFin (fun i2 => h (to i1 i2).1 (to i1 i2).2) u) =
      fun i1 => srf (fun i2 => h (to i1 i2).1 (to i1 i2).2 u) :=
    funext fun i1 => scfA _ u
  have hR : (fun j1 => sumChainFin (fun j2 => h j1 j2) u) =
      fun j1 => srf (fun j2 => h j1 j2 u) :=
    funext fun j1 => scfA _ u
  rw [hL, hR]
  exact sumRatFin_reindex2 to inv hto hinv (fun j1 j2 => h j1 j2 u)
theorem sumFin_ext {m : Nat} {f g : Fin m → Nat} (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := by
  have : f = g := funext h
  rw [this]
theorem sumFin_succ_first : ∀ {m : Nat} (f : Fin (m + 1) → Nat),
    sumFin f = f ⟨0, Nat.zero_lt_succ m⟩ + sumFin (fun i : Fin m => f ⟨i.val + 1, by omega⟩)
  | 0, f => by simp [sumFin]
  | m + 1, f => by
    unfold sumFin
    rw [sumFin_succ_first (fun i : Fin (m + 1) => f i.castSucc)]
    have h2 : (fun i : Fin m => f (⟨i.val + 1, by omega⟩ : Fin (m + 1)).castSucc) =
        fun i : Fin m => (fun j : Fin (m + 1) => f ⟨j.val + 1, by omega⟩) i.castSucc := rfl
    rw [h2]
    exact Nat.add_assoc _ _ _
theorem sumFin_rot : ∀ {q : Nat} (s : Nat) (f : Fin (q + 1) → Nat),
    sumFin (fun j : Fin (q + 1) => f ⟨(j.val + s) % (q + 1), Nat.mod_lt _ (Nat.zero_lt_succ q)⟩) = sumFin f := by
  intro q s f
  induction s with
  | zero =>
    apply sumFin_ext; intro j
    apply congrArg f; apply Fin.ext; dsimp; exact Nat.mod_eq_of_lt j.isLt
  | succ s ih =>
    have hstep : ∀ g : Fin (q + 1) → Nat,
        sumFin (fun j : Fin (q + 1) => g ⟨(j.val + 1) % (q + 1), Nat.mod_lt _ (Nat.zero_lt_succ q)⟩) = sumFin g := by
      intro g
      have hL : sumFin (fun j : Fin (q + 1) => g ⟨(j.val + 1) % (q + 1), Nat.mod_lt _ (Nat.zero_lt_succ q)⟩) =
          sumFin (fun i : Fin q => g ⟨i.val + 1, by omega⟩) + g ⟨0, Nat.zero_lt_succ q⟩ := by
        have h1 : (fun i : Fin q => g ⟨(i.castSucc.val + 1) % (q + 1), Nat.mod_lt _ (Nat.zero_lt_succ q)⟩) =
            fun i : Fin q => g ⟨i.val + 1, by omega⟩ := by
          funext i; apply congrArg g; apply Fin.ext
          change (i.val + 1) % (q + 1) = i.val + 1
          exact Nat.mod_eq_of_lt (by have := i.isLt; omega)
        have h2 : g ⟨(q + 1) % (q + 1), Nat.mod_lt _ (Nat.zero_lt_succ q)⟩ = g ⟨0, Nat.zero_lt_succ q⟩ :=
          congrArg g (Fin.ext (Nat.mod_self (q + 1)))
        change sumFin (fun i : Fin q => g ⟨(i.castSucc.val + 1) % (q + 1), Nat.mod_lt _ (Nat.zero_lt_succ q)⟩) +
            g ⟨(q + 1) % (q + 1), Nat.mod_lt _ (Nat.zero_lt_succ q)⟩ =
            sumFin (fun i : Fin q => g ⟨i.val + 1, by omega⟩) + g ⟨0, Nat.zero_lt_succ q⟩
        rw [h1, h2]
      rw [hL, sumFin_succ_first g]
      omega
    let g : Fin (q + 1) → Nat := fun k => f ⟨(k.val + s) % (q + 1), Nat.mod_lt _ (Nat.zero_lt_succ q)⟩
    have hcomp :
        (fun j : Fin (q + 1) => f ⟨(j.val + (s + 1)) % (q + 1), Nat.mod_lt _ (Nat.zero_lt_succ q)⟩) =
        fun j : Fin (q + 1) => g ⟨(j.val + 1) % (q + 1), Nat.mod_lt _ (Nat.zero_lt_succ q)⟩ := by
      funext j; apply congrArg f; apply Fin.ext
      change (j.val + (s + 1)) % (q + 1) = ((j.val + 1) % (q + 1) + s) % (q + 1)
      rw [Nat.mod_add_mod]; congr 1; omega
    rw [hcomp, hstep g]; exact ih
def rT {q n : Nat} (s : Nat) (t : Tuple q n) : Tuple q n :=
  ⟨fun j => t.1 ⟨(j.val + s) % (q + 1), Nat.mod_lt _ (Nat.zero_lt_succ q)⟩,
   (sumFin_rot s t.1).trans t.2⟩
theorem rotTuple_zero {q n : Nat} (t : Tuple q n) : rT 0 t = t := by
  apply Subtype.ext; funext j; unfold rT
  apply congrArg t.1; apply Fin.ext; exact Nat.mod_eq_of_lt j.isLt
theorem rotTuple_add {q n : Nat} (s1 s2 : Nat) (t : Tuple q n) :
    rT s1 (rT s2 t) = rT (s1 + s2) t := by
  apply Subtype.ext; funext j; unfold rT
  apply congrArg t.1; apply Fin.ext
  change ((j.val + s1) % (q + 1) + s2) % (q + 1) = (j.val + (s1 + s2)) % (q + 1)
  rw [Nat.mod_add_mod]; congr 1; omega
theorem rotTuple_mod {q n : Nat} (s : Nat) (t : Tuple q n) :
    rT (s % (q + 1)) t = rT s t := by
  apply Subtype.ext; funext j; unfold rT
  apply congrArg t.1; apply Fin.ext
  change (j.val + s % (q + 1)) % (q + 1) = (j.val + s) % (q + 1)
  rw [Nat.add_mod_mod]
theorem cycTuple_eq_rotTuple {q n : Nat} (t : Tuple q n) :
    cycTuple t = rT q t := by
  apply Subtype.ext; funext j
  unfold cycTuple cycFun rT
  by_cases hj : j.val = 0
  · simp only [hj, ↓reduceDIte]
    apply congrArg t.1; apply Fin.ext; dsimp
    rw [Nat.zero_add, Nat.mod_eq_of_lt (Nat.lt_succ_self q)]
  · simp only [hj, ↓reduceDIte]
    apply congrArg t.1; apply Fin.ext; dsimp
    have hlt := j.isLt
    have heq : j.val + q = (q + 1) + (j.val - 1) := by omega
    rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
def s1T {q n : Nat} (t : Tuple q n) : Tuple (q + 1) n :=
  ⟨fun i => if h : i.val = 0 then 0 else t.1 ⟨i.val - 1, by omega⟩, by
    rw [sumFin_succ_first]
    simp only [↓reduceDIte, Nat.zero_add]
    have heq : (fun i : Fin (q + 1) =>
        if h : i.val + 1 = 0 then 0 else t.1 ⟨i.val + 1 - 1, by omega⟩) = t.1 := by
      funext i
      simp only [Nat.add_one_ne_zero, ↓reduceDIte]
      rfl
    rw [heq]; exact t.2⟩
def bpB {q n : Nat} (t : Tuple (q + 1) n) : Chain q n :=
  sumChainFin (fun i : Fin (q + 1) =>
    chainSmul (sign i.val * mulMono (t.1 ⟨i.val, by omega⟩) (t.1 ⟨i.val + 1, by omega⟩))
      (delta (faceTuple i t)))
def bp {q n : Nat} : Chain (q + 1) n → Chain q n := linExt bpB
def sM1 {q n : Nat} : Chain q n → Chain (q + 1) n := linExt (fun t => delta (s1T t))
def normBasis {q n : Nat} (t : Tuple q n) : Chain q n :=
  sumChainFin (fun k : Fin (q + 1) =>
    chainSmul (sign (k.val * q)) (delta (rT k.val t)))
def normOp {q n : Nat} : Chain q n → Chain q n := linExt normBasis
def BOp {q n : Nat} (c : Chain q n) : Chain (q + 1) n :=
  let x := sM1 (normOp c)
  chainSub x (cycOp x)
def eDBasis {q n : Nat} (t : Tuple (q + 1) n) : Chain q n :=
  chainSmul (sign (q + 2) * (t.1 ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ : Rat) *
      mulMono (t.1 ⟨q + 1, Nat.lt_succ_self (q + 1)⟩) (t.1 ⟨0, Nat.zero_lt_succ (q + 1)⟩))
    (delta (faceLastTuple t))
def eD {q n : Nat} : Chain (q + 1) n → Chain q n := linExt eDBasis
def tailSum {q n : Nat} (t : Tuple q n) (i : Nat) : Nat :=
  sumFin (fun j : Fin (q + 1) => if i ≤ j.val then t.1 j else 0)
theorem tailSum_zero {q n : Nat} (t : Tuple q n) : tailSum t 0 = n := by
  unfold tailSum
  have heq : (fun j : Fin (q + 1) => if 0 ≤ j.val then t.1 j else 0) = t.1 := by
    funext j; simp
  rw [heq]; exact t.2
theorem tailSum_succ {q n : Nat} (t : Tuple q n) (i : Nat) (hi : i < q + 1) :
    tailSum t i = t.1 ⟨i, hi⟩ + tailSum t (i + 1) := by
  unfold tailSum
  have haux : ∀ (m : Nat) (f : Fin m → Nat) (k : Nat) (hk : k < m),
      sumFin (fun j : Fin m => if k ≤ j.val then f j else 0) =
      f ⟨k, hk⟩ + sumFin (fun j : Fin m => if k + 1 ≤ j.val then f j else 0) := by
    intro m
    induction m with
    | zero => intro _ _ hk; omega
    | succ m ih =>
      intro f k hk
      unfold sumFin
      by_cases hkm : k < m
      · have h1 := ih (fun j : Fin m => f j.castSucc) k hkm
        have hkm1 : k ≤ m := by omega
        have hkm2 : k + 1 ≤ m := by omega
        simp only [hkm1, hkm2, ↓reduceIte]
        change sumFin (fun j : Fin m => if k ≤ j.val then f j.castSucc else 0) + f ⟨m, Nat.lt_succ_self m⟩ =
          f ⟨k, hk⟩ + (sumFin (fun j : Fin m => if k + 1 ≤ j.val then f j.castSucc else 0) + f ⟨m, Nat.lt_succ_self m⟩)
        rw [h1]
        exact Nat.add_assoc _ _ _
      · have heq : k = m := by omega
        subst heq
        have hL0 : sumFin (fun j : Fin k => if k ≤ j.castSucc.val then f j.castSucc else 0) = 0 := by
          have : (fun j : Fin k => if k ≤ j.castSucc.val then f j.castSucc else 0) = fun _ => 0 := by
            funext j; simp only [Fin.castSucc]; simp [show ¬ (k ≤ j.val) by omega]
          rw [this]
          exact sumFin_zero_fn k
        have hR0 : sumFin (fun j : Fin k => if k + 1 ≤ j.castSucc.val then f j.castSucc else 0) = 0 := by
          have : (fun j : Fin k => if k + 1 ≤ j.castSucc.val then f j.castSucc else 0) = fun _ => 0 := by
            funext j; simp only [Fin.castSucc]; simp [show ¬ (k + 1 ≤ j.val) by omega]
          rw [this]
          exact sumFin_zero_fn k
        rw [hL0, hR0]
        simp [show ¬ (k + 1 ≤ k) by omega]
  exact haux (q + 1) t.1 i hi
theorem tailSum_gt {q n : Nat} (t : Tuple q n) (i : Nat) (hi : q + 1 ≤ i) :
    tailSum t i = 0 := by
  unfold tailSum
  have : (fun j : Fin (q + 1) => if i ≤ j.val then t.1 j else 0) = fun _ => 0 := by
    funext j; have := j.isLt; simp [show ¬ (i ≤ j.val) by omega]
  rw [this]
  exact sumFin_zero_fn (q + 1)
def WBasis {q n : Nat} (t : Tuple q n) : Chain q n :=
  sumChainFin (fun k : Fin (q + 1) =>
    if k.val = 0 then chainZero
    else chainSmul (- sign (k.val * q) * (tailSum t k.val : Rat))
      (delta (rT k.val t)))
def WOp {q n : Nat} : Chain q n → Chain q n := linExt WBasis
def EPrime {q n : Nat} (c : Chain q n) : Chain (q + 1) n := sM1 (WOp c)
def ED {q n : Nat} (c : Chain q n) : Chain (q + 1) n :=
  let x := EPrime c
  chainSub x (cycOp x)
theorem bPrime_sM1_zero {n : Nat} (c : Chain 0 n) : bp (sM1 c) = c := by
  unfold bp sM1
  rw [leC]
  have h : (fun t : Tuple 0 n => linExt bpB (delta (s1T t))) = delta := by
    funext t
    rw [leD]
    unfold bpB; change chainAdd chainZero _ = _; rw [chainZero_add]
    have hmul : mulMono ((s1T t).1 ⟨0, by omega⟩) ((s1T t).1 ⟨1, by omega⟩) = 1 := by
      unfold s1T; simp [mulMono_zero_left]
    have hface : faceTuple ⟨0, Nat.zero_lt_succ 0⟩ (s1T t) = t := by
      apply Subtype.ext; funext j
      have hj : j.val = 0 := by omega
      unfold faceTuple faceFun s1T
      simp only [hj, Nat.lt_irrefl, ↓reduceDIte, Nat.zero_add]
      apply congrArg t.1; apply Fin.ext; exact hj.symm
    have h0' : (⟨0, Nat.zero_lt_succ 0⟩ : Fin 1) = 0 := rfl
    have h0'' : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
    have h1'' : (⟨1, by omega⟩ : Fin 2) = 1 := rfl
    dsimp; rw [← h0', ← h0'', ← h1'', sign_zero, hmul, Rat.one_mul, hface, one_chainSmul]
  rw [h, linExt_delta_id]
theorem bPrime_sM1_succ {q n : Nat} (c : Chain (q + 1) n) :
    bp (sM1 c) = chainSub c (sM1 (bp c)) := by
  have h1 : bp (sM1 c) = linExt (fun t => bp (delta (s1T t))) c := by
    unfold bp sM1; exact leC _ _ c
  have h2 : chainSub c (sM1 (bp c)) =
      linExt (fun t => chainSub (delta t) (sM1 (bpB t))) c := by
    have hcomp : sM1 (bp c) = linExt (fun t => sM1 (bpB t)) c := by
      unfold sM1 bp; exact leC _ _ c
    rw [hcomp]
    conv => lhs; arg 1; rw [← linExt_delta_id c]
    exact linExt_sub_fn _ _ c
  rw [h1, h2]
  apply congrFun (linExt_eq_of_basis _) c
  intro t
  unfold bp
  rw [leD]
  conv => lhs; unfold bpB
  rw [sumChainFin_succ_first]
  have h0 :
      chainSmul (sign 0 * mulMono ((s1T t).1 ⟨0, by omega⟩) ((s1T t).1 ⟨1, by omega⟩))
        (delta (faceTuple ⟨0, Nat.zero_lt_succ (q + 1)⟩ (s1T t))) = delta t := by
    have hmul : mulMono ((s1T t).1 ⟨0, by omega⟩) ((s1T t).1 ⟨1, by omega⟩) = 1 := by
      unfold s1T; simp [mulMono_zero_left]
    have hface : faceTuple ⟨0, Nat.zero_lt_succ (q + 1)⟩ (s1T t) = t := by
      apply Subtype.ext; funext j
      unfold faceTuple faceFun s1T
      by_cases hj : j.val = 0
      · simp only [hj, Nat.lt_irrefl, ↓reduceDIte, Nat.zero_add]
        apply congrArg t.1; apply Fin.ext; exact hj.symm
      · simp only [show ¬ (j.val < 0) by omega, hj, ↓reduceDIte]
        rfl
    rw [sign_zero, hmul, Rat.one_mul, hface, one_chainSmul]
  rw [h0]
  have hrest :
      sumChainFin (fun i : Fin (q + 1) =>
        chainSmul (sign (i.val + 1) *
            mulMono ((s1T t).1 ⟨i.val + 1, by omega⟩) ((s1T t).1 ⟨i.val + 1 + 1, by omega⟩))
          (delta (faceTuple ⟨i.val + 1, by omega⟩ (s1T t)))) =
      chainSmul (-1) (sM1 (bpB t)) := by
    unfold sM1 bpB
    rw [leSCF, ← sumChainFin_smul]
    apply sumChainFin_ext; intro i
    rw [leS, leD, chainSmul_smul]
    have hface : faceTuple ⟨i.val + 1, by omega⟩ (s1T t) = s1T (faceTuple i t) := by
      apply Subtype.ext; funext j
      unfold faceTuple faceFun s1T
      by_cases hj0 : j.val = 0
      · simp only [hj0, Nat.zero_lt_succ, ↓reduceDIte]
      · simp only [hj0, ↓reduceDIte]
        by_cases hji : j.val < i.val + 1
        · have hji' : j.val - 1 < i.val := by omega
          simp only [hji, hji', ↓reduceDIte]
        · by_cases hje : j.val = i.val + 1
          · have hji' : ¬ (j.val - 1 < i.val) := by omega
            have hje' : j.val - 1 = i.val := by omega
            simp only [hji, hji', ↓reduceDIte]; simp only [hje, ↓reduceDIte]
            simp only [Nat.add_one_ne_zero, Nat.add_sub_cancel, ↓reduceDIte]
          · have hji' : ¬ (j.val - 1 < i.val) := by omega
            have hje' : j.val - 1 ≠ i.val := by omega
            simp only [hji, hje, hji', hje', ↓reduceDIte, Nat.add_one_ne_zero]
            apply congrArg t.1; apply Fin.ext; dsimp; omega
    have hmul :
        mulMono ((s1T t).1 ⟨i.val + 1, by omega⟩) ((s1T t).1 ⟨i.val + 1 + 1, by omega⟩) =
        mulMono (t.1 ⟨i.val, by omega⟩) (t.1 ⟨i.val + 1, by omega⟩) := by
      unfold s1T; simp only [Nat.add_one_ne_zero, ↓reduceDIte]; rfl
    rw [hface, hmul, sign_succ, Rat.neg_mul, Rat.neg_mul, Rat.one_mul]
  rw [hrest]
  funext u; unfold chainAdd chainSub chainSmul
  rw [Rat.sub_eq_add_neg, Rat.neg_mul, Rat.one_mul]
theorem b_sM1_zero {n : Nat} (c : Chain 0 n) : b (sM1 c) = chainSub c (cycOp c) := by
  have h1 : b (sM1 c) = linExt (fun t => b (delta (s1T t))) c := by
    unfold b sM1; exact leC _ _ c
  have h2 : chainSub c (cycOp c) = linExt (fun t => chainSub (delta t) (cycOp (delta t))) c := by
    have hc : cycOp c = linExt (fun t => cycOp (delta t)) c := by
      unfold cycOp; exact congrFun (linExt_eq_of_basis (fun t => (leD (fun u => chainSmul (sign 0) (delta (cycTuple u))) t).symm)) c
    rw [hc]
    conv => lhs; arg 1; rw [← linExt_delta_id c]
    exact linExt_sub_fn _ _ c
  rw [h1, h2]
  apply congrFun (linExt_eq_of_basis _) c
  intro t
  unfold b cycOp; rw [leD, leD]
  unfold bBasis; change chainAdd (chainAdd chainZero _) _ = _; rw [chainZero_add]
  have h0 :
      chainSmul (sign 0 * mulMono ((s1T t).1 ⟨0, by omega⟩) ((s1T t).1 ⟨1, by omega⟩))
        (delta (faceTuple ⟨0, Nat.zero_lt_succ 0⟩ (s1T t))) = delta t := by
    have hmul : mulMono ((s1T t).1 ⟨0, by omega⟩) ((s1T t).1 ⟨1, by omega⟩) = 1 := by
      unfold s1T; simp [mulMono_zero_left]
    have hface : faceTuple ⟨0, Nat.zero_lt_succ 0⟩ (s1T t) = t := by
      apply Subtype.ext; funext j; have hj : j.val = 0 := by omega
      unfold faceTuple faceFun s1T; simp only [hj, Nat.lt_irrefl, ↓reduceDIte, Nat.zero_add]
      apply congrArg t.1; apply Fin.ext; exact hj.symm
    rw [sign_zero, hmul, Rat.one_mul, hface, one_chainSmul]
  have hlast :
      chainSmul (sign 1 * mulMono ((s1T t).1 ⟨1, by omega⟩) ((s1T t).1 ⟨0, by omega⟩))
        (delta (faceLastTuple (s1T t))) =
      chainSmul (- sign 0) (delta (cycTuple t)) := by
    have hmul : mulMono ((s1T t).1 ⟨1, by omega⟩) ((s1T t).1 ⟨0, by omega⟩) = 1 := by
      unfold s1T; simp [mulMono_zero_right]
    have hface : faceLastTuple (s1T t) = cycTuple t := by
      apply Subtype.ext; funext j; have hj : j.val = 0 := by omega
      unfold faceLastTuple faceLastFun s1T cycTuple cycFun
      simp only [hj, ↓reduceDIte, Nat.add_zero]
      rfl
    rw [hmul, Rat.mul_one, sign_succ, hface]
  have h0' : (⟨0, Nat.zero_lt_succ 0⟩ : Fin 1) = 0 := rfl
  have h0'' : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
  have h1'' : (⟨1, by omega⟩ : Fin 2) = 1 := rfl
  dsimp; rw [← h0', ← h0'', ← h1'', h0, hlast]
  funext u; unfold chainAdd chainSub chainSmul
  rw [Rat.sub_eq_add_neg, Rat.neg_mul]
theorem b_sM1_succ {q n : Nat} (c : Chain (q + 1) n) :
    b (sM1 c) = chainSub (chainSub c (cycOp c)) (sM1 (bp c)) := by
  have hb : b (sM1 c) = chainAdd (bp (sM1 c))
      (linExt (fun t => chainSmul (sign (q + 2) *
        mulMono ((s1T t).1 ⟨q + 2, by omega⟩) ((s1T t).1 ⟨0, by omega⟩))
        (delta (faceLastTuple (s1T t)))) c) := by
    unfold b bp sM1
    rw [leC, leC]
    funext u; unfold chainAdd linExt
    rw [← foldl_add_distrib]
    apply foldl_add_ext; intro t _
    have hdl1 : linExt bBasis (delta (s1T t)) u = bBasis (s1T t) u := congrFun (leD _ _) u
    have hdl2 : linExt bpB (delta (s1T t)) u = bpB (s1T t) u := congrFun (leD _ _) u
    change c t * linExt bBasis (delta (s1T t)) u = c t * linExt bpB (delta (s1T t)) u + c t * _
    rw [hdl1, hdl2]
    unfold bBasis bpB chainAdd
    exact Rat.mul_add _ _ _
  have hlast :
      linExt (fun t => chainSmul (sign (q + 2) *
        mulMono ((s1T t).1 ⟨q + 2, by omega⟩) ((s1T t).1 ⟨0, by omega⟩))
        (delta (faceLastTuple (s1T t)))) c =
      chainSmul (-1) (cycOp c) := by
    unfold cycOp
    have heq :
        linExt (fun t : Tuple (q + 1) n => chainSmul (sign (q + 2) *
          mulMono ((s1T t).1 ⟨q + 2, Nat.lt_succ_self (q + 2)⟩) ((s1T t).1 ⟨0, Nat.zero_lt_succ (q + 2)⟩))
          (delta (faceLastTuple (s1T t)))) =
        linExt (fun t => chainSmul (-1) (chainSmul (sign (q + 1)) (delta (cycTuple t)))) := by
      apply linExt_eq_of_basis; intro t
      have hmul : mulMono ((s1T t).1 ⟨q + 2, by omega⟩) ((s1T t).1 ⟨0, by omega⟩) = 1 := by
        unfold s1T; simp [mulMono_zero_right]
      have hface : faceLastTuple (s1T t) = cycTuple t := by
        apply Subtype.ext; funext j
        unfold faceLastTuple faceLastFun s1T cycTuple cycFun
        by_cases hj : j.val = 0
        · simp only [hj, ↓reduceDIte, Nat.add_zero]; rfl
        · simp only [hj, ↓reduceDIte]
      rw [hmul, Rat.mul_one, hface, chainSmul_smul, sign_succ, Rat.neg_mul, Rat.one_mul]
    rw [heq]
    funext u; unfold linExt chainSmul
    rw [← foldl_add_smul_left]
    apply foldl_add_ext; intro t _
    rw [← Rat.mul_assoc, Rat.mul_comm (c t), Rat.mul_assoc]
  rw [hb, bPrime_sM1_succ, hlast]
  funext u; unfold chainAdd chainSub chainSmul
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_mul, Rat.one_mul]
  rw [Rat.add_assoc, Rat.add_comm (- (sM1 (bp c) u)), ← Rat.add_assoc]
theorem b_cycOp_basis {q n : Nat} (t : Tuple (q + 1) n) :
    b (cycOp (delta t)) =
      chainAdd
        (chainSmul (sign (q + 1) * mulMono (t.1 ⟨q + 1, by omega⟩) (t.1 ⟨0, by omega⟩))
          (delta (faceLastTuple t)))
        (cycOp (bp (delta t))) := by
  unfold cycOp b bp
  rw [leD, leD, leS, leD]
  unfold bBasis bpB
  rw [leSCF, chainSmul_add, sumChainFin_succ_first, chainSmul_add]
  have hfirst :
      chainSmul (sign (q + 1))
        (chainSmul (sign 0 * mulMono ((cycTuple t).1 ⟨0, by omega⟩) ((cycTuple t).1 ⟨1, by omega⟩))
          (delta (faceTuple ⟨0, Nat.zero_lt_succ q⟩ (cycTuple t)))) =
      chainSmul (sign (q + 1) * mulMono (t.1 ⟨q + 1, by omega⟩) (t.1 ⟨0, by omega⟩))
        (delta (faceLastTuple t)) := by
    rw [chainSmul_smul, sign_zero, Rat.one_mul]
    have hmul : mulMono ((cycTuple t).1 ⟨0, by omega⟩) ((cycTuple t).1 ⟨1, by omega⟩) =
        mulMono (t.1 ⟨q + 1, by omega⟩) (t.1 ⟨0, by omega⟩) := by
      unfold cycTuple cycFun; simp
    have hface : faceTuple ⟨0, Nat.zero_lt_succ q⟩ (cycTuple t) = faceLastTuple t := by
      apply Subtype.ext; funext j
      unfold faceTuple faceFun faceLastTuple faceLastFun cycTuple cycFun
      by_cases hj : j.val = 0
      · simp only [hj, Nat.lt_irrefl, ↓reduceDIte]; rfl
      · simp only [show ¬ (j.val < 0) by omega, hj, ↓reduceDIte]
        rfl
    rw [hmul, hface]
  rw [hfirst, chainAdd_assoc]
  congr 1
  rw [← sumChainFin_smul]
  change chainAdd (sumChainFin (fun i : Fin q => chainSmul (sign (q + 1)) (chainSmul (sign (i.val + 1) * mulMono ((cycTuple t).1 ⟨i.val + 1, by omega⟩) ((cycTuple t).1 ⟨i.val + 1 + 1, by omega⟩)) (delta (faceTuple ⟨i.val + 1, by omega⟩ (cycTuple t)))))) (chainSmul (sign (q + 1)) (chainSmul (sign (q + 1) * mulMono ((cycTuple t).1 ⟨q + 1, by omega⟩) ((cycTuple t).1 ⟨0, by omega⟩)) (delta (faceLastTuple (cycTuple t))))) = chainAdd (sumChainFin (fun i : Fin q => linExt (fun u => chainSmul (sign q) (delta (cycTuple u))) (chainSmul (sign i.val * mulMono (t.1 ⟨i.val, by omega⟩) (t.1 ⟨i.val + 1, by omega⟩)) (delta (faceTuple i.castSucc t))))) (linExt (fun u => chainSmul (sign q) (delta (cycTuple u))) (chainSmul (sign q * mulMono (t.1 ⟨q, by omega⟩) (t.1 ⟨q + 1, by omega⟩)) (delta (faceTuple ⟨q, Nat.lt_succ_self q⟩ t))))
  congr 1
  · apply sumChainFin_ext; intro i
    rw [leS, leD, chainSmul_smul, chainSmul_smul]
    have hsign : sign (q + 1) * (sign (i.val + 1) * mulMono ((cycTuple t).1 ⟨i.val + 1, by omega⟩)
          ((cycTuple t).1 ⟨i.val + 1 + 1, by omega⟩)) =
        (sign i.val * mulMono (t.1 ⟨i.val, by omega⟩) (t.1 ⟨i.val + 1, by omega⟩)) * sign q := by
      have hmul : mulMono ((cycTuple t).1 ⟨i.val + 1, by omega⟩) ((cycTuple t).1 ⟨i.val + 1 + 1, by omega⟩) =
          mulMono (t.1 ⟨i.val, by omega⟩) (t.1 ⟨i.val + 1, by omega⟩) := by
        unfold cycTuple cycFun; simp
      rw [hmul, sign_succ q, sign_succ i.val, Rat.neg_mul, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
      rw [Rat.mul_comm (sign q), Rat.mul_assoc]
    have hface : faceTuple ⟨i.val + 1, by omega⟩ (cycTuple t) = cycTuple (faceTuple i.castSucc t) := by
      apply Subtype.ext; funext j
      unfold faceTuple faceFun cycTuple cycFun
      by_cases hj0 : j.val = 0
      · simp only [hj0, Nat.zero_lt_succ, ↓reduceDIte]
        have hlt : ¬ (q < i.val) := by have := i.isLt; omega
        have hne : q ≠ i.val := by have := i.isLt; omega
        simp only [Fin.castSucc, Fin.val_castAdd, hlt, hne, ↓reduceDIte]
      · simp only [hj0, ↓reduceDIte]
        by_cases hji : j.val < i.val + 1
        · have hji' : j.val - 1 < i.val := by omega
          simp only [Fin.castSucc, Fin.val_castAdd, hji, hji', ↓reduceDIte]
        · by_cases hje : j.val = i.val + 1
          · have hji' : ¬ (j.val - 1 < i.val) := by omega
            have hje' : j.val - 1 = i.val := by omega
            simp only [Fin.castSucc, Fin.val_castAdd, hji, hji', ↓reduceDIte]; simp only [hje, ↓reduceDIte]
            simp only [Nat.add_one_ne_zero, Nat.add_sub_cancel, ↓reduceDIte]
          · have hji' : ¬ (j.val - 1 < i.val) := by omega
            have hje' : j.val - 1 ≠ i.val := by omega
            simp only [Fin.castSucc, Fin.val_castAdd, hji, ↓reduceDIte]; simp only [hje, ↓reduceDIte]
            simp only [hji', ↓reduceDIte]; simp only [hje', ↓reduceDIte, Nat.add_one_ne_zero]
            apply congrArg t.1; apply Fin.ext; dsimp; omega
    rw [hsign, hface]
  · rw [leS, leD, chainSmul_smul, chainSmul_smul]
    have hmul : mulMono ((cycTuple t).1 ⟨q + 1, by omega⟩) ((cycTuple t).1 ⟨0, by omega⟩) =
        mulMono (t.1 ⟨q, by omega⟩) (t.1 ⟨q + 1, by omega⟩) := by
      unfold cycTuple cycFun; simp
    have hsign : sign (q + 1) * (sign (q + 1) * mulMono (t.1 ⟨q, by omega⟩) (t.1 ⟨q + 1, by omega⟩)) =
        (sign q * mulMono (t.1 ⟨q, by omega⟩) (t.1 ⟨q + 1, by omega⟩)) * sign q := by
      rw [← Rat.mul_assoc, sign_mul_self, Rat.one_mul, Rat.mul_comm (sign q * _),
        ← Rat.mul_assoc, sign_mul_self, Rat.one_mul]
    have hface : faceLastTuple (cycTuple t) = cycTuple (faceTuple ⟨q, Nat.lt_succ_self q⟩ t) := by
      apply Subtype.ext; funext j
      unfold faceLastTuple faceLastFun faceTuple faceFun cycTuple cycFun
      by_cases hj0 : j.val = 0
      · simp only [hj0, Nat.lt_irrefl, ↓reduceDIte]; rfl
      · simp only [hj0, ↓reduceDIte]
        have hjlt : j.val - 1 < q := by omega
        simp only [hjlt, ↓reduceDIte]
    rw [hmul, hsign, hface]
theorem b_oneMinusT {q n : Nat} (c : Chain (q + 1) n) :
    b (chainSub c (cycOp c)) = chainSub (bp c) (cycOp (bp c)) := by
  have hL : b (chainSub c (cycOp c)) = linExt (fun t => chainSub (b (delta t)) (b (cycOp (delta t)))) c := by
    unfold b; rw [linExt_sub]
    have h1 : linExt bBasis c = linExt (fun t => linExt bBasis (delta t)) c :=
      congrFun (linExt_eq_of_basis (fun t => (leD _ t).symm)) c
    have h2 : linExt bBasis (cycOp c) = linExt (fun t => linExt bBasis (cycOp (delta t))) c := by
      unfold cycOp; rw [leC]; exact congrFun (linExt_eq_of_basis (fun t => by rw [leD])) c
    rw [h2]
    conv => lhs; arg 1; rw [h1]
    exact linExt_sub_fn _ _ c
  have hR : chainSub (bp c) (cycOp (bp c)) =
      linExt (fun t => chainSub (bp (delta t)) (cycOp (bp (delta t)))) c := by
    have h1 : bp c = linExt (fun t => bp (delta t)) c := by
      unfold bp; exact congrFun (linExt_eq_of_basis (fun t => (leD _ t).symm)) c
    have h2 : cycOp (bp c) = linExt (fun t => cycOp (bp (delta t))) c := by
      unfold cycOp bp; rw [leC]; exact congrFun (linExt_eq_of_basis (fun t => by rw [leD])) c
    rw [h2]
    conv => lhs; arg 1; rw [h1]
    exact linExt_sub_fn _ _ c
  rw [hL, hR]
  apply congrFun (linExt_eq_of_basis _) c
  intro t
  rw [b_cycOp_basis t]
  have hb : b (delta t) = chainAdd (bp (delta t))
      (chainSmul (sign (q + 1) * mulMono (t.1 ⟨q + 1, by omega⟩) (t.1 ⟨0, by omega⟩))
        (delta (faceLastTuple t))) := by
    unfold b bp; rw [leD, leD]; rfl
  rw [hb]
  funext u; unfold chainSub chainAdd
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add,
    Rat.add_assoc, ← Rat.add_assoc (chainSmul _ _ u), Rat.add_neg_cancel, Rat.zero_add]
theorem cycOp_normOp {q n : Nat} (c : Chain q n) : cycOp (normOp c) = normOp c := by
  unfold cycOp normOp
  rw [leC]
  apply congrFun (linExt_eq_of_basis _) c
  intro t
  unfold normBasis
  rw [leSCF]
  have hterm : (fun k : Fin (q + 1) =>
      linExt (fun t => chainSmul (sign q) (delta (cycTuple t)))
        (chainSmul (sign (k.val * q)) (delta (rT k.val t)))) =
      fun k : Fin (q + 1) =>
        chainSmul (sign (((k.val + q) % (q + 1)) * q))
          (delta (rT ((k.val + q) % (q + 1)) t)) := by
    funext k
    rw [leS, leD, chainSmul_smul, cycTuple_eq_rotTuple, rotTuple_add]
    rw [← rotTuple_mod (q + k.val) t, Nat.add_comm q k.val]
    have hsign : sign (k.val * q) * sign q = sign (((k.val + q) % (q + 1)) * q) := by
      rw [← sign_add]
      unfold sign
      have hpar : (k.val * q + q) % 2 = (((k.val + q) % (q + 1)) * q) % 2 := by
        by_cases hk : k.val = 0
        · rw [hk, Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt (Nat.lt_succ_self q)]
          have hqq : (q * q) % 2 = q % 2 := by
            have hq : q % 2 = 0 ∨ q % 2 = 1 := by omega
            rcases hq with hq | hq <;> simp [Nat.mul_mod, hq]
          exact hqq.symm
        · have hmod : (k.val + q) % (q + 1) = k.val - 1 := by
            have hlt := k.isLt
            have heq : k.val + q = (q + 1) + (k.val - 1) := by omega
            rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hmod]
          have hdiff : k.val * q + q = (k.val - 1) * q + 2 * q := by
            have hk1 : k.val = (k.val - 1) + 1 := by omega
            conv => lhs; rw [hk1, Nat.add_mul, Nat.one_mul]
            omega
          rw [hdiff]; omega
      simp [hpar]
    rw [hsign]
  rw [hterm]
  exact sumChainFin_reindex
    (fun k : Fin (q + 1) => ⟨(k.val + q) % (q + 1), Nat.mod_lt _ (Nat.zero_lt_succ q)⟩)
    (fun j : Fin (q + 1) => ⟨(j.val + 1) % (q + 1), Nat.mod_lt _ (Nat.zero_lt_succ q)⟩)
    (fun j => Fin.ext (by
      dsimp; rw [Nat.mod_add_mod]
      have hlt := j.isLt
      have heq : j.val + 1 + q = (q + 1) + j.val := by omega
      rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]))
    (fun k => Fin.ext (by
      dsimp; rw [Nat.mod_add_mod]
      have hlt := k.isLt
      have heq : k.val + q + 1 = (q + 1) + k.val := by omega
      rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]))
    (fun j : Fin (q + 1) => chainSmul (sign (j.val * q)) (delta (rT j.val t)))
theorem normOp_cycOp {q n : Nat} (c : Chain q n) : normOp (cycOp c) = normOp c := by
  unfold normOp cycOp
  rw [leC]
  apply congrFun (linExt_eq_of_basis _) c
  intro t
  rw [leS, leD]
  unfold normBasis
  rw [← sumChainFin_smul]
  have hterm : (fun k : Fin (q + 1) =>
      chainSmul (sign q) (chainSmul (sign (k.val * q)) (delta (rT k.val (cycTuple t))))) =
      fun k : Fin (q + 1) =>
        chainSmul (sign (((k.val + q) % (q + 1)) * q))
          (delta (rT ((k.val + q) % (q + 1)) t)) := by
    funext k
    rw [chainSmul_smul, cycTuple_eq_rotTuple, rotTuple_add, ← rotTuple_mod]
    have hsign : sign q * sign (k.val * q) = sign (((k.val + q) % (q + 1)) * q) := by
      rw [Rat.mul_comm, ← sign_add]
      unfold sign
      have hpar : (k.val * q + q) % 2 = (((k.val + q) % (q + 1)) * q) % 2 := by
        by_cases hk : k.val = 0
        · rw [hk, Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt (Nat.lt_succ_self q)]
          have hqq : (q * q) % 2 = q % 2 := by
            have hq : q % 2 = 0 ∨ q % 2 = 1 := by omega
            rcases hq with hq | hq <;> simp [Nat.mul_mod, hq]
          exact hqq.symm
        · have hmod : (k.val + q) % (q + 1) = k.val - 1 := by
            have hlt := k.isLt
            have heq : k.val + q = (q + 1) + (k.val - 1) := by omega
            rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hmod]
          have hdiff : k.val * q + q = (k.val - 1) * q + 2 * q := by
            have hk1 : k.val = (k.val - 1) + 1 := by omega
            conv => lhs; rw [hk1, Nat.add_mul, Nat.one_mul]
            omega
          rw [hdiff]; omega
      simp [hpar]
    rw [hsign]
  rw [hterm]
  exact sumChainFin_reindex
    (fun k : Fin (q + 1) => ⟨(k.val + q) % (q + 1), Nat.mod_lt _ (Nat.zero_lt_succ q)⟩)
    (fun j : Fin (q + 1) => ⟨(j.val + 1) % (q + 1), Nat.mod_lt _ (Nat.zero_lt_succ q)⟩)
    (fun j => Fin.ext (by
      dsimp; rw [Nat.mod_add_mod]
      have hlt := j.isLt
      have heq : j.val + 1 + q = (q + 1) + j.val := by omega
      rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]))
    (fun k => Fin.ext (by
      dsimp; rw [Nat.mod_add_mod]
      have hlt := k.isLt
      have heq : k.val + q + 1 = (q + 1) + k.val := by omega
      rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]))
    (fun j : Fin (q + 1) => chainSmul (sign (j.val * q)) (delta (rT j.val t)))
theorem normOp_oneMinusT {q n : Nat} (u : Chain q n) :
    normOp (chainSub u (cycOp u)) = chainZero := by
  unfold normOp; rw [linExt_sub]
  change chainSub (normOp u) (normOp (cycOp u)) = chainZero
  rw [normOp_cycOp, chainSub_self]
def genFaceTuple {q n : Nat} (r : Fin (q + 2)) (t : Tuple (q + 1) n) : Tuple q n :=
  if h : r.val < q + 1 then faceTuple ⟨r.val, h⟩ t else faceLastTuple t
theorem bBasis_eq_sum_genFace {q n : Nat} (t : Tuple (q + 1) n) :
    bBasis t = sumChainFin (fun r : Fin (q + 2) =>
      chainSmul (sign r.val * mulMono (t.1 r) (t.1 ⟨(r.val + 1) % (q + 2), Nat.mod_lt _ (Nat.zero_lt_succ (q + 1))⟩))
        (delta (genFaceTuple r t))) := by
  unfold bBasis
  change chainAdd (sumChainFin _) _ = chainAdd (sumChainFin _) _
  congr 1
  · apply sumChainFin_ext; intro i
    have hi : i.castSucc.val < q + 1 := i.isLt
    have hmod : (i.castSucc.val + 1) % (q + 2) = i.val + 1 :=
      Nat.mod_eq_of_lt (by simp [Fin.castSucc])
    unfold genFaceTuple
    simp only [hi, ↓reduceDIte]
    have h1 : (⟨(i.castSucc.val + 1) % (q + 2), Nat.mod_lt _ (Nat.zero_lt_succ (q + 1))⟩ : Fin (q + 2)) =
        ⟨i.val + 1, by omega⟩ := Fin.ext hmod
    rw [h1]
    have hcs : i.castSucc.val = i.val := rfl
    have hcs2 : (⟨i.castSucc.val, hi⟩ : Fin (q + 1)) = i := Fin.ext rfl
    rw [hcs2]; rfl
  · have hlast : ¬ (q + 1 < q + 1) := Nat.lt_irrefl _
    have hmod : (q + 1 + 1) % (q + 2) = 0 := Nat.mod_self (q + 2)
    unfold genFaceTuple
    simp only [hlast, ↓reduceDIte]
    have h1 : (⟨(q + 1 + 1) % (q + 2), Nat.mod_lt _ (Nat.zero_lt_succ (q + 1))⟩ : Fin (q + 2)) =
        ⟨0, Nat.zero_lt_succ (q + 1)⟩ := Fin.ext hmod
    rw [h1]
def kiToRM {q : Nat} (k : Fin (q + 2)) (i : Fin (q + 1)) : Fin (q + 2) × Fin (q + 1) :=
  (⟨(k.val + i.val) % (q + 2), Nat.mod_lt _ (Nat.zero_lt_succ (q + 1))⟩,
   if h1 : k.val + i.val < q + 1 then ⟨k.val, by omega⟩
   else if h2 : k.val + i.val = q + 1 then ⟨k.val % (q + 1), Nat.mod_lt _ (Nat.zero_lt_succ q)⟩
   else ⟨k.val - 1, by omega⟩)
def rmToKI {q : Nat} (r : Fin (q + 2)) (m : Fin (q + 1)) : Fin (q + 2) × Fin (q + 1) :=
  if h1 : r.val = q + 1 then
    if hm0 : m.val = 0 then (⟨q + 1, by omega⟩, ⟨0, by omega⟩)
    else (⟨m.val, by have := m.isLt; omega⟩, ⟨q + 1 - m.val, by have := m.isLt; omega⟩)
  else if h2 : m.val ≤ r.val then
    (⟨m.val, by omega⟩, ⟨r.val - m.val, by omega⟩)
  else
    (⟨m.val + 1, by omega⟩, ⟨q + 2 + r.val - (m.val + 1), by omega⟩)
theorem kiToRM_rmToKI {q : Nat} (r : Fin (q + 2)) (m : Fin (q + 1)) :
    kiToRM (rmToKI r m).1 (rmToKI r m).2 = (r, m) := by
  unfold kiToRM rmToKI
  by_cases h1 : r.val = q + 1
  · simp only [h1, ↓reduceDIte]
    by_cases hm0 : m.val = 0
    · simp only [hm0, ↓reduceDIte]
      apply Prod.ext
      · apply Fin.ext; dsimp; rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega), h1]
      · simp only [Nat.add_zero, Nat.lt_irrefl, ↓reduceDIte]
        apply Fin.ext; dsimp; rw [Nat.mod_self, hm0]
    · simp only [hm0, ↓reduceDIte]
      have hsum : m.val + (q + 1 - m.val) = q + 1 := by have := m.isLt; omega
      apply Prod.ext
      · apply Fin.ext; dsimp; rw [hsum, Nat.mod_eq_of_lt (by omega), h1]
      · simp only [hsum, Nat.lt_irrefl, ↓reduceDIte]
        apply Fin.ext; dsimp; exact Nat.mod_eq_of_lt m.isLt
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : m.val ≤ r.val
    · simp only [h2, ↓reduceDIte]
      have hsum : m.val + (r.val - m.val) = r.val := by omega
      have hlt : r.val < q + 1 := by have := r.isLt; omega
      apply Prod.ext
      · apply Fin.ext; dsimp; rw [hsum, Nat.mod_eq_of_lt (by omega)]
      · simp only [hsum, hlt, ↓reduceDIte]
    · simp only [h2, ↓reduceDIte]
      have hsum : (m.val + 1) + (q + 2 + r.val - (m.val + 1)) = (q + 2) + r.val := by omega
      have hnlt : ¬ ((q + 2) + r.val < q + 1) := by omega
      have hneq : (q + 2) + r.val ≠ q + 1 := by omega
      apply Prod.ext
      · apply Fin.ext; dsimp; rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt r.isLt]
      · simp only [hsum, hnlt, hneq, ↓reduceDIte]; rfl
theorem rmToKI_kiToRM {q : Nat} (k : Fin (q + 2)) (i : Fin (q + 1)) :
    rmToKI (kiToRM k i).1 (kiToRM k i).2 = (k, i) := by
  unfold rmToKI kiToRM
  by_cases h1 : k.val + i.val < q + 1
  · simp only [h1, ↓reduceDIte]
    have hmod : (k.val + i.val) % (q + 2) = k.val + i.val := Nat.mod_eq_of_lt (by omega)
    have hneq : (k.val + i.val) % (q + 2) ≠ q + 1 := by omega
    have hle : k.val ≤ (k.val + i.val) % (q + 2) := by omega
    simp only [hneq, hle, ↓reduceDIte]
    apply Prod.ext
    · rfl
    · apply Fin.ext; dsimp; omega
  · by_cases h2 : k.val + i.val = q + 1
    · simp only [h1, ↓reduceDIte]
      have h2' : k.val + i.val = q + 1 := h2
      simp only [h2', ↓reduceDIte]
      simp only [Nat.mod_eq_of_lt (Nat.lt_succ_self (q + 1)), ↓reduceDIte]
      by_cases hk : k.val = q + 1
      · have hkm : k.val % (q + 1) = 0 := by rw [hk]; exact Nat.mod_self (q + 1)
        simp only [hkm, ↓reduceDIte]
        apply Prod.ext
        · apply Fin.ext; dsimp; omega
        · apply Fin.ext; dsimp; omega
      · have hkm : k.val % (q + 1) = k.val := Nat.mod_eq_of_lt (by have := k.isLt; omega)
        have hkm0 : k.val % (q + 1) ≠ 0 := by have := i.isLt; omega
        simp only [hkm0, ↓reduceDIte]
        apply Prod.ext
        · apply Fin.ext; dsimp; exact hkm
        · apply Fin.ext; dsimp; rw [hkm]; omega
    · simp only [h1, ↓reduceDIte]; simp only [h2, ↓reduceDIte]
      have hmod : (k.val + i.val) % (q + 2) = k.val + i.val - (q + 2) := by
        have heq : k.val + i.val = (q + 2) + (k.val + i.val - (q + 2)) := by omega
        conv => lhs; rw [heq, Nat.add_mod_left]
        exact Nat.mod_eq_of_lt (by have := k.isLt; have := i.isLt; omega)
      have hneq : (k.val + i.val) % (q + 2) ≠ q + 1 := by have := k.isLt; have := i.isLt; omega
      have hnle : ¬ (k.val - 1 ≤ (k.val + i.val) % (q + 2)) := by have := k.isLt; have := i.isLt; omega
      simp only [hneq, hnle, ↓reduceDIte]
      apply Prod.ext
      · apply Fin.ext; dsimp; omega
      · apply Fin.ext; dsimp; rw [hmod]; omega
theorem faceTuple_rotTuple {q n : Nat} (k : Fin (q + 2)) (i : Fin (q + 1)) (t : Tuple (q + 1) n) :
    faceTuple i (rT k.val t) = rT (kiToRM k i).2.val (genFaceTuple (kiToRM k i).1 t) := by
  apply Subtype.ext; funext j
  by_cases hki : k.val + i.val < q + 1
  · have hrm1 : (kiToRM k i).1 = ⟨k.val + i.val, by omega⟩ := by
      unfold kiToRM; apply Fin.ext; dsimp; exact Nat.mod_eq_of_lt (by omega)
    have hrm2 : (kiToRM k i).2.val = k.val := by unfold kiToRM; simp [hki]
    rw [hrm1, hrm2]
    unfold genFaceTuple; simp only [hki, ↓reduceDIte]
    unfold rT faceTuple faceFun; dsimp
    by_cases hji : j.val < i.val
    · have hjk_mod : (j.val + k.val) % (q + 1) = j.val + k.val := Nat.mod_eq_of_lt (by omega)
      have hjk_lt : (j.val + k.val) % (q + 1) < k.val + i.val := by omega
      simp only [hji]; simp only [hjk_lt]
      apply congrArg t.1; apply Fin.ext; dsimp; rw [hjk_mod, Nat.mod_eq_of_lt (by omega)]
    · by_cases hje : j.val = i.val
      · have hjk_mod : (j.val + k.val) % (q + 1) = k.val + i.val := by
          rw [hje, Nat.add_comm]; exact Nat.mod_eq_of_lt (by omega)
        have hjk_nlt : ¬ ((j.val + k.val) % (q + 1) < k.val + i.val) := by omega
        simp only [hji, hjk_mod, Nat.lt_irrefl, ↓reduceIte, ↓reduceDIte]; simp only [hje, ↓reduceDIte]
        congr 1
        · apply congrArg t.1; apply Fin.ext; dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega
        · apply congrArg t.1; apply Fin.ext; dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega
      · by_cases hjk : j.val + k.val < q + 1
        · have hjk_mod : (j.val + k.val) % (q + 1) = j.val + k.val := Nat.mod_eq_of_lt hjk
          have hjk_nlt : ¬ ((j.val + k.val) % (q + 1) < k.val + i.val) := by omega
          have hjk_ne : (j.val + k.val) % (q + 1) ≠ k.val + i.val := by omega
          simp only [hji]; simp only [hje, ↓reduceDIte]
          simp only [hjk_nlt]; simp only [hjk_ne, ↓reduceDIte]
          apply congrArg t.1; apply Fin.ext; dsimp; rw [hjk_mod, Nat.mod_eq_of_lt (by omega)]; omega
        · have hjk_mod : (j.val + k.val) % (q + 1) = j.val + k.val - (q + 1) := by
            have heq : j.val + k.val = (q + 1) + (j.val + k.val - (q + 1)) := by omega
            conv => lhs; rw [heq, Nat.add_mod_left]
            exact Nat.mod_eq_of_lt (by have := j.isLt; omega)
          have hjk_lt : (j.val + k.val) % (q + 1) < k.val + i.val := by have := j.isLt; omega
          simp only [hji]; simp only [hje, ↓reduceDIte]; simp only [hjk_lt]
          apply congrArg t.1; apply Fin.ext; dsimp
          have heq : j.val + 1 + k.val = (q + 2) + (j.val + k.val - (q + 1)) := by omega
          rw [hjk_mod]; conv => lhs; rw [heq, Nat.add_mod_left]
          exact Nat.mod_eq_of_lt (by have := j.isLt; omega)
  · by_cases hki_eq : k.val + i.val = q + 1
    · have hrm1 : (kiToRM k i).1 = ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ := by
        unfold kiToRM; apply Fin.ext; dsimp; rw [hki_eq]; exact Nat.mod_eq_of_lt (by omega)
      have hrm2 : (kiToRM k i).2.val = k.val % (q + 1) := by
        unfold kiToRM; dsimp; simp only [hki, ↓reduceDIte]; simp only [hki_eq, ↓reduceIte]
      rw [hrm1, hrm2]
      unfold genFaceTuple; simp only [Nat.lt_irrefl, ↓reduceDIte]
      unfold rT faceTuple faceFun faceLastTuple faceLastFun; dsimp
      have hmod_add : (j.val + k.val % (q + 1)) % (q + 1) = (j.val + k.val) % (q + 1) := Nat.add_mod_mod _ _ _
      by_cases hji : j.val < i.val
      · have hjk_mod : (j.val + k.val % (q + 1)) % (q + 1) = j.val + k.val := by
          rw [hmod_add]; exact Nat.mod_eq_of_lt (by omega)
        have hjk_ne0 : (j.val + k.val % (q + 1)) % (q + 1) ≠ 0 := by omega
        simp only [hji]; simp only [hjk_ne0]
        apply congrArg t.1; apply Fin.ext; dsimp; rw [hjk_mod, Nat.mod_eq_of_lt (by omega)]
      · by_cases hje : j.val = i.val
        · have hjk_mod : (j.val + k.val % (q + 1)) % (q + 1) = 0 := by
            rw [hmod_add, hje, Nat.add_comm, hki_eq, Nat.mod_self]
          simp only [hji, hjk_mod, ↓reduceIte]; simp only [hje, ↓reduceDIte]
          congr 1
          · apply congrArg t.1; apply Fin.ext; dsimp; rw [Nat.add_comm, hki_eq, Nat.mod_eq_of_lt (by omega)]
          · apply congrArg t.1; apply Fin.ext; dsimp
            have heq : i.val + 1 + k.val = q + 2 := by omega
            rw [heq, Nat.mod_self]
        · have hjk_mod : (j.val + k.val % (q + 1)) % (q + 1) = j.val + k.val - (q + 1) := by
            rw [hmod_add]
            have heq : j.val + k.val = (q + 1) + (j.val + k.val - (q + 1)) := by omega
            conv => lhs; rw [heq, Nat.add_mod_left]
            exact Nat.mod_eq_of_lt (by have := j.isLt; omega)
          have hjk_ne0 : (j.val + k.val % (q + 1)) % (q + 1) ≠ 0 := by omega
          simp only [hji]; simp only [hje, ↓reduceDIte]; simp only [hjk_ne0]
          apply congrArg t.1; apply Fin.ext; dsimp
          have heq : j.val + 1 + k.val = (q + 2) + (j.val + k.val - (q + 1)) := by omega
          rw [hjk_mod]; conv => lhs; rw [heq, Nat.add_mod_left]
          exact Nat.mod_eq_of_lt (by have := j.isLt; omega)
    · have hr_lt : k.val + i.val - (q + 2) < q + 1 := by have := k.isLt; have := i.isLt; omega
      have hrm1 : (kiToRM k i).1 = ⟨k.val + i.val - (q + 2), by omega⟩ := by
        unfold kiToRM; apply Fin.ext; dsimp
        have heq : k.val + i.val = (q + 2) + (k.val + i.val - (q + 2)) := by omega
        conv => lhs; rw [heq, Nat.add_mod_left]
        exact Nat.mod_eq_of_lt (by omega)
      have hrm2 : (kiToRM k i).2.val = k.val - 1 := by
        unfold kiToRM; dsimp; simp only [hki, ↓reduceDIte]; simp only [hki_eq, ↓reduceIte]
      rw [hrm1, hrm2]
      unfold genFaceTuple; simp only [hr_lt, ↓reduceDIte]
      unfold rT faceTuple faceFun; dsimp
      by_cases hji : j.val < i.val
      · by_cases hjk : j.val + (k.val - 1) < q + 1
        · have hjk_mod : (j.val + (k.val - 1)) % (q + 1) = j.val + (k.val - 1) := Nat.mod_eq_of_lt hjk
          have hjk_nlt : ¬ ((j.val + (k.val - 1)) % (q + 1) < k.val + i.val - (q + 2)) := by
            have := i.isLt; omega
          have hjk_ne : (j.val + (k.val - 1)) % (q + 1) ≠ k.val + i.val - (q + 2) := by
            have := i.isLt; omega
          simp only [hji]; simp only [hjk_nlt]; simp only [hjk_ne, ↓reduceDIte]
          apply congrArg t.1; apply Fin.ext; dsimp
          rw [hjk_mod, Nat.mod_eq_of_lt (by have := k.isLt; omega)]; omega
        · have hjk_mod : (j.val + (k.val - 1)) % (q + 1) = j.val + k.val - (q + 2) := by
            have heq : j.val + (k.val - 1) = (q + 1) + (j.val + k.val - (q + 2)) := by omega
            conv => lhs; rw [heq, Nat.add_mod_left]
            exact Nat.mod_eq_of_lt (by have := j.isLt; have := k.isLt; omega)
          have hjk_lt : (j.val + (k.val - 1)) % (q + 1) < k.val + i.val - (q + 2) := by omega
          simp only [hji]; simp only [hjk_lt]
          apply congrArg t.1; apply Fin.ext; dsimp
          have heq : j.val + k.val = (q + 2) + (j.val + k.val - (q + 2)) := by omega
          rw [hjk_mod]; conv => lhs; rw [heq, Nat.add_mod_left]
          exact Nat.mod_eq_of_lt (by have := j.isLt; have := k.isLt; omega)
      · by_cases hje : j.val = i.val
        · have hjk_mod : (j.val + (k.val - 1)) % (q + 1) = k.val + i.val - (q + 2) := by
            have heq : j.val + (k.val - 1) = (q + 1) + (k.val + i.val - (q + 2)) := by omega
            conv => lhs; rw [heq, Nat.add_mod_left]
            exact Nat.mod_eq_of_lt (by have := k.isLt; have := i.isLt; omega)
          have hjk_nlt : ¬ ((j.val + (k.val - 1)) % (q + 1) < k.val + i.val - (q + 2)) := by omega
          simp only [hji, hjk_mod, Nat.lt_irrefl, ↓reduceIte, ↓reduceDIte]; simp only [hje, ↓reduceDIte]
          congr 1
          · apply congrArg t.1; apply Fin.ext; dsimp
            have heq : i.val + k.val = (q + 2) + (k.val + i.val - (q + 2)) := by omega
            conv => lhs; rw [heq, Nat.add_mod_left]
            exact Nat.mod_eq_of_lt (by have := k.isLt; have := i.isLt; omega)
          · apply congrArg t.1; apply Fin.ext; dsimp
            have heq : i.val + 1 + k.val = (q + 2) + (k.val + i.val - (q + 2) + 1) := by omega
            conv => lhs; rw [heq, Nat.add_mod_left]
            exact Nat.mod_eq_of_lt (by have := k.isLt; have := i.isLt; omega)
        · have hjk_mod : (j.val + (k.val - 1)) % (q + 1) = j.val + k.val - (q + 2) := by
            have heq : j.val + (k.val - 1) = (q + 1) + (j.val + k.val - (q + 2)) := by omega
            conv => lhs; rw [heq, Nat.add_mod_left]
            exact Nat.mod_eq_of_lt (by have := j.isLt; have := k.isLt; omega)
          have hjk_nlt : ¬ ((j.val + (k.val - 1)) % (q + 1) < k.val + i.val - (q + 2)) := by omega
          have hjk_ne : (j.val + (k.val - 1)) % (q + 1) ≠ k.val + i.val - (q + 2) := by omega
          simp only [hji]; simp only [hje, ↓reduceDIte]
          simp only [hjk_nlt]; simp only [hjk_ne, ↓reduceDIte]
          apply congrArg t.1; apply Fin.ext; dsimp
          have heq : j.val + 1 + k.val = (q + 2) + (j.val + k.val - (q + 2) + 1) := by omega
          rw [hjk_mod]; conv => lhs; rw [heq, Nat.add_mod_left]
          exact Nat.mod_eq_of_lt (by have := j.isLt; have := k.isLt; omega)
theorem sign_kiToRM {q : Nat} (k : Fin (q + 2)) (i : Fin (q + 1)) :
    sign (k.val * (q + 1)) * sign i.val =
    sign (kiToRM k i).1.val * sign ((kiToRM k i).2.val * q) := by
  rw [← sign_add, ← sign_add]
  unfold sign kiToRM
  have hpar : (k.val * (q + 1) + i.val) % 2 =
      ((k.val + i.val) % (q + 2) +
       (if h1 : k.val + i.val < q + 1 then k.val
        else if h2 : k.val + i.val = q + 1 then k.val % (q + 1)
        else k.val - 1) * q) % 2 := by
    by_cases h1 : k.val + i.val < q + 1
    · simp only [h1, ↓reduceDIte]
      rw [Nat.mod_eq_of_lt (by omega : k.val + i.val < q + 2)]
      have : k.val * (q + 1) + i.val = k.val + i.val + k.val * q := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [this]
    · by_cases h2 : k.val + i.val = q + 1
      · simp only [h1, ↓reduceDIte]; simp only [h2, ↓reduceDIte]
        rw [Nat.mod_eq_of_lt (by omega : q + 1 < q + 2)]
        by_cases hk : k.val = q + 1
        · have hi : i.val = 0 := by omega
          rw [hk, hi, Nat.mod_self, Nat.zero_mul, Nat.add_zero, Nat.add_zero]
          have hsq : ((q + 1) * (q + 1)) % 2 = (q + 1) % 2 := by
            have hq : (q + 1) % 2 = 0 ∨ (q + 1) % 2 = 1 := by omega
            rcases hq with hq | hq <;> (rw [Nat.mul_mod, hq])
          exact hsq
        · rw [Nat.mod_eq_of_lt (by have := k.isLt; omega : k.val < q + 1)]
          have : k.val * (q + 1) + i.val = q + 1 + k.val * q := by
            rw [Nat.mul_add, Nat.mul_one]; omega
          rw [this]
      · simp only [h1, ↓reduceDIte]; simp only [h2, ↓reduceDIte]
        have hmod : (k.val + i.val) % (q + 2) = k.val + i.val - (q + 2) := by
          have heq : k.val + i.val = (q + 2) + (k.val + i.val - (q + 2)) := by omega
          conv => lhs; rw [heq, Nat.add_mod_left]
          exact Nat.mod_eq_of_lt (by have := k.isLt; have := i.isLt; omega)
        rw [hmod]
        have hk1 : k.val = (k.val - 1) + 1 := by omega
        have heq : k.val * (q + 1) + i.val = (k.val + i.val - (q + 2) + (k.val - 1) * q) + 2 * (q + 1) := by
          have hmul1 : k.val * (q + 1) = (k.val - 1) * q + (k.val - 1) + (q + 1) := by
            conv => lhs; arg 1; rw [hk1]
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
          omega
        rw [heq]; omega
  by_cases h1 : k.val + i.val < q + 1
  · simp only [h1, ↓reduceDIte] at hpar ⊢; simp [hpar]
  · by_cases h2 : k.val + i.val = q + 1
    · simp only [h1, ↓reduceDIte] at hpar ⊢; simp only [h2, ↓reduceDIte] at hpar ⊢; simp [hpar]
    · simp only [h1, ↓reduceDIte] at hpar ⊢; simp only [h2, ↓reduceDIte] at hpar ⊢; simp [hpar]
theorem bPrime_normOp {q n : Nat} (c : Chain (q + 1) n) :
    bp (normOp c) = normOp (b c) := by
  unfold bp normOp b
  rw [leC, leC]
  apply congrFun (linExt_eq_of_basis _) c
  intro t
  unfold normBasis
  rw [leSCF, bBasis_eq_sum_genFace, leSCF]
  have hL :
      sumChainFin (fun k : Fin (q + 2) =>
        linExt bpB (chainSmul (sign (k.val * (q + 1))) (delta (rT k.val t)))) =
      sumChainFin (fun k : Fin (q + 2) => sumChainFin (fun i : Fin (q + 1) =>
        let rm := kiToRM k i
        chainSmul (sign rm.1.val * mulMono (t.1 rm.1)
            (t.1 ⟨(rm.1.val + 1) % (q + 2), Nat.mod_lt _ (Nat.zero_lt_succ (q + 1))⟩) *
            sign (rm.2.val * q))
          (delta (rT rm.2.val (genFaceTuple rm.1 t))))) := by
    apply sumChainFin_ext; intro k
    rw [leS, leD]
    unfold bpB
    rw [← sumChainFin_smul]
    apply sumChainFin_ext; intro i
    rw [chainSmul_smul, faceTuple_rotTuple k i t]
    have hmul :
        mulMono ((rT k.val t).1 ⟨i.val, by omega⟩) ((rT k.val t).1 ⟨i.val + 1, by omega⟩) =
        mulMono (t.1 (kiToRM k i).1)
          (t.1 ⟨((kiToRM k i).1.val + 1) % (q + 2), Nat.mod_lt _ (Nat.zero_lt_succ (q + 1))⟩) := by
      unfold rT kiToRM
      congr 1
      · apply congrArg t.1; apply Fin.ext; dsimp; rw [Nat.add_comm]
      · apply congrArg t.1; apply Fin.ext; dsimp
        rw [Nat.mod_add_mod]; congr 1; omega
    rw [hmul, ← Rat.mul_assoc, sign_kiToRM k i]
    rw [Rat.mul_assoc (sign (kiToRM k i).1.val), Rat.mul_comm (sign ((kiToRM k i).2.val * q)),
      ← Rat.mul_assoc]
  have hR :
      sumChainFin (fun r : Fin (q + 2) =>
        linExt normBasis (chainSmul (sign r.val * mulMono (t.1 r)
          (t.1 ⟨(r.val + 1) % (q + 2), Nat.mod_lt _ (Nat.zero_lt_succ (q + 1))⟩))
          (delta (genFaceTuple r t)))) =
      sumChainFin (fun r : Fin (q + 2) => sumChainFin (fun m : Fin (q + 1) =>
        chainSmul (sign r.val * mulMono (t.1 r)
            (t.1 ⟨(r.val + 1) % (q + 2), Nat.mod_lt _ (Nat.zero_lt_succ (q + 1))⟩) *
            sign (m.val * q))
          (delta (rT m.val (genFaceTuple r t))))) := by
    apply sumChainFin_ext; intro r
    rw [leS, leD]
    unfold normBasis
    rw [← sumChainFin_smul]
    apply sumChainFin_ext; intro m
    rw [chainSmul_smul]
  have hgoal : sumChainFin (fun k : Fin (q + 2) => linExt bpB (chainSmul (sign (k.val * (q + 1))) (delta (rT k.val t)))) =
      sumChainFin (fun r : Fin (q + 2) => linExt normBasis (chainSmul (sign r.val * mulMono (t.1 r) (t.1 ⟨(r.val + 1) % (q + 2), Nat.mod_lt _ (Nat.zero_lt_succ (q + 1))⟩)) (delta (genFaceTuple r t)))) := by
    rw [hL, hR]
    exact sumChainFin_reindex2 kiToRM rmToKI kiToRM_rmToKI rmToKI_kiToRM (fun r m =>
      chainSmul (sign r.val * mulMono (t.1 r) (t.1 ⟨(r.val + 1) % (q + 2), Nat.mod_lt _ (Nat.zero_lt_succ (q + 1))⟩) * sign (m.val * q))
        (delta (rT m.val (genFaceTuple r t))))
  exact hgoal
theorem b_BOp_zero {n : Nat} (c : Chain 0 n) : b (BOp c) = chainZero := by
  unfold BOp
  rw [b_oneMinusT, bPrime_sM1_zero, cycOp_normOp, chainSub_self]
theorem b_BOp_succ {q n : Nat} (c : Chain (q + 1) n) :
    b (BOp c) = chainSmul (-1) (BOp (b c)) := by
  unfold BOp
  rw [b_oneMinusT, bPrime_sM1_succ, bPrime_normOp]
  unfold cycOp; rw [linExt_sub]
  change chainSub (chainSub (normOp c) (sM1 (normOp (b c))))
      (chainSub (cycOp (normOp c)) (cycOp (sM1 (normOp (b c))))) =
    chainSmul (-1) (chainSub (sM1 (normOp (b c))) (cycOp (sM1 (normOp (b c)))))
  rw [cycOp_normOp]
  funext u; unfold chainSub chainSmul; dsimp
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
    Rat.neg_add, Rat.neg_neg, Rat.neg_mul, Rat.one_mul, Rat.neg_add, Rat.neg_neg]
  rw [Rat.add_assoc, ← Rat.add_assoc (- (sM1 (normOp (b c)) u)),
    Rat.add_comm (- (sM1 (normOp (b c)) u)), Rat.add_assoc, ← Rat.add_assoc (normOp c u),
    Rat.add_neg_cancel, Rat.zero_add]
theorem b_eD_add_eD_b {q n : Nat} (c : Chain (q + 2) n) :
    chainAdd (b (eD c)) (eD (b c)) = chainZero := by
  have h1 : chainAdd (b (eD c)) (eD (b c)) =
      linExt (fun t => chainAdd (b (eDBasis t)) (eD (bBasis t))) c := by
    unfold b eD
    rw [leC, leC]
    funext u; unfold chainAdd linExt
    rw [← foldl_add_distrib]
    apply foldl_add_ext; intro t _
    rw [Rat.mul_add]
  rw [h1]
  have h0 : linExt (fun t : Tuple (q + 2) n => chainAdd (b (eDBasis t)) (eD (bBasis t))) =
      linExt (fun _ => chainZero) := by
    apply linExt_eq_of_basis; intro t
    unfold eDBasis bBasis
    unfold b eD
    rw [leS, leD, leA, leSCF, leS, leD]
    unfold bBasis
    rw [chainSmul_add, ← sumChainFin_smul, sumChainFin_succ_first]
    rw [sumChainFin_succ_first]
    let A := t.1 ⟨q + 2, Nat.lt_succ_self (q + 2)⟩
    let B := t.1 ⟨q + 1, by omega⟩
    let C := t.1 ⟨0, Nat.zero_lt_succ (q + 2)⟩
    have hface0 :
        chainAdd
          (chainSmul (sign (q + 3) * (A : Rat) * mulMono A C)
            (chainSmul (sign 0 * mulMono ((faceLastTuple t).1 ⟨0, by omega⟩) ((faceLastTuple t).1 ⟨1, by omega⟩))
              (delta (faceTuple ⟨0, Nat.zero_lt_succ q⟩ (faceLastTuple t)))))
          (linExt eDBasis (chainSmul (sign 0 * mulMono C (t.1 ⟨1, by omega⟩))
            (delta (faceTuple ⟨0, Nat.zero_lt_succ (q + 1)⟩ t)))) = chainZero := by
      rw [leS, leD]
      unfold eDBasis
      rw [chainSmul_smul, chainSmul_smul]
      have hf : faceTuple ⟨0, Nat.zero_lt_succ q⟩ (faceLastTuple t) =
          faceLastTuple (faceTuple ⟨0, Nat.zero_lt_succ (q + 1)⟩ t) := by
        apply Subtype.ext; funext j
        unfold faceTuple faceFun faceLastTuple faceLastFun
        by_cases hj : j.val = 0
        · simp only [hj, Nat.lt_irrefl, ↓reduceDIte]
          change (t.1 ⟨q + 2, _⟩ + t.1 ⟨0, _⟩) + t.1 ⟨1, _⟩ = t.1 ⟨q + 2, _⟩ + (t.1 ⟨0, _⟩ + t.1 ⟨1, _⟩)
          exact Nat.add_assoc _ _ _
        · simp only [show ¬ (j.val < 0) by omega, hj, ↓reduceDIte]
          rfl
      have hlastA : (faceTuple ⟨0, Nat.zero_lt_succ (q + 1)⟩ t).1 ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ = A := by
        unfold faceTuple faceFun; simp only [show ¬ (q + 1 < 0) by omega, Nat.add_one_ne_zero, ↓reduceDIte]; rfl
      have h0_ft : (faceTuple ⟨0, Nat.zero_lt_succ (q + 1)⟩ t).1 ⟨0, Nat.zero_lt_succ (q + 1)⟩ = C + t.1 ⟨1, by omega⟩ := by
        unfold faceTuple faceFun; simp only [Nat.lt_irrefl, ↓reduceDIte]; rfl
      have h0_fl : (faceLastTuple t).1 ⟨0, by omega⟩ = A + C := by
        unfold faceLastTuple faceLastFun; simp only [↓reduceDIte]; rfl
      have h1_fl : (faceLastTuple t).1 ⟨1, by omega⟩ = t.1 ⟨1, by omega⟩ := by
        unfold faceLastTuple faceLastFun; simp only [Nat.one_ne_zero, ↓reduceDIte]
      rw [hf, hlastA, h0_ft, h0_fl, h1_fl, sign_zero, Rat.one_mul, Rat.one_mul]
      have hmul : mulMono A C * mulMono (A + C) (t.1 ⟨1, by omega⟩) =
          mulMono C (t.1 ⟨1, by omega⟩) * mulMono A (C + t.1 ⟨1, by omega⟩) :=
        mulMono_assoc A C (t.1 ⟨1, by omega⟩)
      have hcoef :
          sign (q + 3) * (A : Rat) * mulMono A C * mulMono (A + C) (t.1 ⟨1, by omega⟩) +
          mulMono C (t.1 ⟨1, by omega⟩) * (sign (q + 2) * (A : Rat) * mulMono A (C + t.1 ⟨1, by omega⟩)) = 0 := by
        rw [Rat.mul_assoc (sign (q + 3) * (A : Rat)), hmul]
        rw [sign_succ (q + 2), Rat.neg_mul, Rat.neg_mul]
        have hre :
            mulMono C (t.1 ⟨1, by omega⟩) * (sign (q + 2) * (A : Rat) * mulMono A (C + t.1 ⟨1, by omega⟩)) =
            sign (q + 2) * (A : Rat) * (mulMono C (t.1 ⟨1, by omega⟩) * mulMono A (C + t.1 ⟨1, by omega⟩)) := by
          rw [Rat.mul_comm (mulMono C _), Rat.mul_assoc, Rat.mul_comm (mulMono A _)]
        rw [hre, Rat.add_comm, Rat.add_neg_cancel]
      funext u; unfold chainAdd chainSmul chainZero
      rw [← Rat.add_mul, hcoef, Rat.zero_mul]
    have hmid :
        chainAdd
          (sumChainFin (fun i : Fin q =>
            chainSmul (sign (q + 3) * (A : Rat) * mulMono A C)
              (chainSmul (sign (i.val + 1) *
                  mulMono ((faceLastTuple t).1 ⟨i.val + 1, by omega⟩) ((faceLastTuple t).1 ⟨i.val + 1 + 1, by omega⟩))
                (delta (faceTuple ⟨i.val + 1, by omega⟩ (faceLastTuple t))))))
          (sumChainFin (fun i : Fin q =>
            linExt eDBasis (chainSmul (sign (i.val + 1) *
                mulMono (t.1 ⟨i.val + 1, by omega⟩) (t.1 ⟨i.val + 1 + 1, by omega⟩))
              (delta (faceTuple ⟨i.val + 1, by omega⟩ t))))) = chainZero := by
      rw [← sumChainFin_add]
      apply sumChainFin_zero; intro i
      rw [leS, leD]
      unfold eDBasis
      rw [chainSmul_smul, chainSmul_smul]
      have hf : faceTuple ⟨i.val + 1, by omega⟩ (faceLastTuple t) =
          faceLastTuple (faceTuple ⟨i.val + 1, by omega⟩ t) := by
        apply Subtype.ext; funext j
        unfold faceTuple faceFun faceLastTuple faceLastFun
        by_cases hj0 : j.val = 0
        · simp only [hj0, Nat.zero_lt_succ, ↓reduceDIte]
          have h1 : ¬ (q + 1 < i.val + 1) := by omega
          have h2 : q + 1 ≠ i.val + 1 := by omega
          simp only [h1, h2, ↓reduceDIte]
        · simp only [hj0, ↓reduceDIte]
          by_cases hji : j.val < i.val + 1
          · simp only [hji, ↓reduceDIte]
          · by_cases hje : j.val = i.val + 1
            · simp only [hje, ↓reduceDIte, Nat.add_one_ne_zero]
            · simp only [hji, hje, ↓reduceDIte, Nat.add_one_ne_zero]
      have hlastA : (faceTuple ⟨i.val + 1, by omega⟩ t).1 ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ = A := by
        unfold faceTuple faceFun
        have h1 : ¬ (q + 1 < i.val + 1) := by omega
        have h2 : q + 1 ≠ i.val + 1 := by omega
        simp only [h1, h2, ↓reduceDIte]; rfl
      have h0C : (faceTuple ⟨i.val + 1, by omega⟩ t).1 ⟨0, Nat.zero_lt_succ (q + 1)⟩ = C := by
        unfold faceTuple faceFun; simp only [Nat.zero_lt_succ, ↓reduceDIte]; rfl
      have hm1 : (faceLastTuple t).1 ⟨i.val + 1, by omega⟩ = t.1 ⟨i.val + 1, by omega⟩ := by
        unfold faceLastTuple faceLastFun; simp only [Nat.add_one_ne_zero, ↓reduceDIte]
      have hm2 : (faceLastTuple t).1 ⟨i.val + 1 + 1, by omega⟩ = t.1 ⟨i.val + 1 + 1, by omega⟩ := by
        unfold faceLastTuple faceLastFun; simp only [Nat.add_one_ne_zero, ↓reduceDIte]
      rw [hf, hlastA, h0C, hm1, hm2]
      have hcoef :
          sign (q + 3) * (A : Rat) * mulMono A C *
            (sign (i.val + 1) * mulMono (t.1 ⟨i.val + 1, by omega⟩) (t.1 ⟨i.val + 1 + 1, by omega⟩)) +
          sign (i.val + 1) * mulMono (t.1 ⟨i.val + 1, by omega⟩) (t.1 ⟨i.val + 1 + 1, by omega⟩) *
            (sign (q + 2) * (A : Rat) * mulMono A C) = 0 := by
        rw [sign_succ (q + 2), Rat.neg_mul, Rat.neg_mul, Rat.neg_mul]
        rw [Rat.mul_comm (sign (i.val + 1) * _), Rat.add_comm, Rat.add_neg_cancel]
      funext u; unfold chainAdd chainSmul chainZero
      rw [← Rat.add_mul, hcoef, Rat.zero_mul]
    have hlast3 :
        chainAdd
          (chainAdd
            (chainSmul (sign (q + 3) * (A : Rat) * mulMono A C)
              (chainSmul (sign (q + 1) * mulMono ((faceLastTuple t).1 ⟨q + 1, by omega⟩) ((faceLastTuple t).1 ⟨0, by omega⟩))
                (delta (faceLastTuple (faceLastTuple t)))))
            (linExt eDBasis (chainSmul (sign (q + 2) * mulMono A C) (delta (faceLastTuple t)))))
          (linExt eDBasis (chainSmul (sign (q + 1) * mulMono B A)
            (delta (faceTuple ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ t)))) = chainZero := by
      rw [leS, leD, leS, leD]
      unfold eDBasis
      rw [chainSmul_smul, chainSmul_smul, chainSmul_smul]
      have hf : faceLastTuple (faceTuple ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ t) =
          faceLastTuple (faceLastTuple t) := by
        apply Subtype.ext; funext j
        unfold faceLastTuple faceLastFun faceTuple faceFun
        by_cases hj : j.val = 0
        · simp only [hj, ↓reduceDIte, Nat.lt_irrefl, Nat.zero_lt_succ]
          change (t.1 ⟨q + 1, _⟩ + t.1 ⟨q + 2, _⟩) + t.1 ⟨0, _⟩ = t.1 ⟨q + 1, _⟩ + (t.1 ⟨q + 2, _⟩ + t.1 ⟨0, _⟩)
          exact Nat.add_assoc _ _ _
        · have hjlt : j.val < q + 1 := by omega
          simp only [hj, hjlt, ↓reduceDIte]
      have hfl_last : (faceLastTuple t).1 ⟨q + 1, by omega⟩ = B := by
        unfold faceLastTuple faceLastFun; simp only [Nat.add_one_ne_zero, ↓reduceDIte]; rfl
      have hfl_0 : (faceLastTuple t).1 ⟨0, by omega⟩ = A + C := by
        unfold faceLastTuple faceLastFun; simp only [↓reduceDIte]; rfl
      have hft_last : (faceTuple ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ t).1 ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ = B + A := by
        unfold faceTuple faceFun; simp only [Nat.lt_irrefl, ↓reduceDIte]; rfl
      have hft_0 : (faceTuple ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ t).1 ⟨0, Nat.zero_lt_succ (q + 1)⟩ = C := by
        unfold faceTuple faceFun; simp only [Nat.zero_lt_succ, ↓reduceDIte]; rfl
      rw [hf, hfl_last, hfl_0, hft_last, hft_0]
      have hmul : mulMono B A * mulMono (B + A) C = mulMono A C * mulMono B (A + C) :=
        mulMono_assoc B A C
      have hs1 : sign (q + 3) * sign (q + 1) = 1 := by
        rw [sign_succ (q + 2), sign_succ (q + 1), Rat.neg_neg, sign_mul_self]
      have hs2 : sign (q + 2) * sign (q + 2) = 1 := sign_mul_self (q + 2)
      have hs3 : sign (q + 1) * sign (q + 2) = -1 := by
        rw [sign_succ (q + 1), Rat.mul_neg, sign_mul_self]
      have hcoef :
          sign (q + 3) * (A : Rat) * mulMono A C * (sign (q + 1) * mulMono B (A + C)) +
          sign (q + 2) * mulMono A C * (sign (q + 2) * (B : Rat) * mulMono B (A + C)) +
          sign (q + 1) * mulMono B A * (sign (q + 2) * ((B + A : Nat) : Rat) * mulMono (B + A) C) = 0 := by
        have ht1 : sign (q + 3) * (A : Rat) * mulMono A C * (sign (q + 1) * mulMono B (A + C)) =
            (A : Rat) * (mulMono A C * mulMono B (A + C)) := by
          rw [Rat.mul_assoc (sign (q + 3)), Rat.mul_assoc (sign (q + 3)),
            Rat.mul_comm ((A : Rat) * _), Rat.mul_assoc (sign (q + 1)),
            ← Rat.mul_assoc (sign (q + 3)), hs1, Rat.one_mul,
            Rat.mul_comm (mulMono B _), Rat.mul_assoc (A : Rat)]
        have ht2 : sign (q + 2) * mulMono A C * (sign (q + 2) * (B : Rat) * mulMono B (A + C)) =
            (B : Rat) * (mulMono A C * mulMono B (A + C)) := by
          rw [Rat.mul_assoc (sign (q + 2)), Rat.mul_comm (mulMono A C),
            ← Rat.mul_assoc (sign (q + 2)), ← Rat.mul_assoc (sign (q + 2)), ← Rat.mul_assoc (sign (q + 2)),
            hs2, Rat.one_mul, Rat.mul_assoc (B : Rat), Rat.mul_comm (mulMono B _)]
        have ht3 : sign (q + 1) * mulMono B A * (sign (q + 2) * ((B + A : Nat) : Rat) * mulMono (B + A) C) =
            - (((B : Rat) + (A : Rat)) * (mulMono A C * mulMono B (A + C))) := by
          rw [Rat.natCast_add, ← hmul]
          rw [Rat.mul_assoc (sign (q + 1)), Rat.mul_comm (mulMono B A),
            ← Rat.mul_assoc (sign (q + 1)), ← Rat.mul_assoc (sign (q + 1)), ← Rat.mul_assoc (sign (q + 1)),
            hs3, Rat.neg_mul, Rat.one_mul, Rat.neg_mul, Rat.neg_mul,
            Rat.mul_assoc ((B : Rat) + (A : Rat)), Rat.mul_comm (mulMono (B + A) C)]
        rw [ht1, ht2, ht3, ← Rat.add_mul, Rat.add_comm (A : Rat) (B : Rat), Rat.add_neg_cancel]
      funext u; unfold chainAdd chainSmul chainZero
      rw [← Rat.add_mul, ← Rat.add_mul, hcoef, Rat.zero_mul]
    have hsplit :
        sumChainFin (fun i : Fin (q + 1) =>
          linExt eDBasis (chainSmul (sign (i.val + 1) *
              mulMono (t.1 ⟨i.val + 1, by omega⟩) (t.1 ⟨i.val + 1 + 1, by omega⟩))
            (delta (faceTuple ⟨i.val + 1, by omega⟩ t)))) =
        chainAdd
          (sumChainFin (fun i : Fin q =>
            linExt eDBasis (chainSmul (sign (i.val + 1) *
                mulMono (t.1 ⟨i.val + 1, by omega⟩) (t.1 ⟨i.val + 1 + 1, by omega⟩))
              (delta (faceTuple ⟨i.val + 1, by omega⟩ t)))))
          (linExt eDBasis (chainSmul (sign (q + 1) * mulMono B A)
            (delta (faceTuple ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ t)))) := rfl
    rw [hsplit]
    have hrearr : ∀ x0 xm xl y0 ym yq yl : Chain q n,
        chainAdd (chainAdd (chainAdd x0 xm) xl) (chainAdd (chainAdd y0 (chainAdd ym yq)) yl) =
        chainAdd (chainAdd (chainAdd x0 y0) (chainAdd xm ym)) (chainAdd (chainAdd xl yl) yq) := by
      intro x0 xm xl y0 ym yq yl
      funext u; unfold chainAdd
      have ha1 : x0 u + xm u + xl u + (y0 u + (ym u + yq u) + yl u) =
          (x0 u + y0 u) + (xm u + ym u) + ((xl u + yl u) + yq u) := by
        have ha : ∀ a b c d : Rat, (a + b) + (c + d) = (a + c) + (b + d) := fun a b c d => by
          rw [Rat.add_assoc, ← Rat.add_assoc b c d, Rat.add_comm b c, Rat.add_assoc c b d, ← Rat.add_assoc]
        rw [ha (x0 u + xm u) (xl u) (y0 u + (ym u + yq u)) (yl u),
          ha (x0 u) (xm u) (y0 u) (ym u + yq u),
          ← Rat.add_assoc (xm u) (ym u) (yq u),
          ← Rat.add_assoc (x0 u + y0 u) (xm u + ym u) (yq u),
          Rat.add_assoc (x0 u + y0 u + (xm u + ym u)) (yq u) (xl u + yl u),
          Rat.add_comm (yq u) (xl u + yl u)]
      exact ha1
    rw [leS, leD] at hlast3
    rw [hrearr, hface0, hmid, hlast3, chainAdd_zero, chainAdd_zero]
  rw [h0]
  funext u; unfold linExt chainZero
  exact foldl_add_eq_zero _ _ (fun _ _ => Rat.mul_zero _)
theorem tailSum_genFace {q n : Nat} (t : Tuple (q + 1) n) (r : Fin (q + 2)) (m : Fin (q + 1)) :
    (if (rmToKI r m).1.val = 0 then (0 : Rat) else (tailSum t (rmToKI r m).1.val : Rat)) =
    (if m.val = 0 then (0 : Rat) else (tailSum (genFaceTuple r t) m.val : Rat)) +
    (if r.val = q + 1 then (t.1 ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ : Rat) else 0) := by
  unfold rmToKI
  by_cases h1 : r.val = q + 1
  · simp only [h1, ↓reduceDIte, ↓reduceIte]
    have hfl : genFaceTuple r t = faceLastTuple t := by
      unfold genFaceTuple; simp [show ¬ (r.val < q + 1) by omega]
    rw [hfl]
    by_cases hm0 : m.val = 0
    · simp only [hm0, ↓reduceDIte, ↓reduceIte, Nat.add_one_ne_zero, Rat.zero_add]
      have hts : tailSum t (q + 1) = t.1 ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ := by
        rw [tailSum_succ t (q + 1) (Nat.lt_succ_self (q + 1)), tailSum_gt t (q + 2) (Nat.le_refl _), Nat.add_zero]
      rw [hts]
    · simp only [hm0, ↓reduceDIte, ↓reduceIte]
      have hts : tailSum t m.val = tailSum (faceLastTuple t) m.val + t.1 ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ := by
        unfold tailSum
        change sumFin (fun j : Fin (q + 1) => if m.val ≤ j.castSucc.val then t.1 j.castSucc else 0) +
            (if m.val ≤ q + 1 then t.1 ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ else 0) = _
        have hlast : (if m.val ≤ q + 1 then t.1 ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ else 0) =
            t.1 ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ := by
          have := m.isLt; simp [show m.val ≤ q + 1 by omega]
        rw [hlast]
        congr 1
        apply sumFin_ext; intro j
        by_cases hmj : m.val ≤ j.val
        · have hj0 : j.val ≠ 0 := by omega
          simp only [Fin.castSucc, Fin.val_castAdd, hmj, ↓reduceIte]
          unfold faceLastTuple faceLastFun
          simp only [hj0, ↓reduceDIte]; rfl
        · simp only [Fin.castSucc, Fin.val_castAdd, hmj, ↓reduceIte]
      rw [hts, Rat.natCast_add]
  · simp only [h1, ↓reduceDIte, ↓reduceIte, Rat.add_zero]
    have hr_lt : r.val < q + 1 := by have := r.isLt; omega
    have hft : genFaceTuple r t = faceTuple ⟨r.val, hr_lt⟩ t := by
      unfold genFaceTuple; simp [hr_lt]
    rw [hft]
    by_cases h2 : m.val ≤ r.val
    · simp only [h2, ↓reduceDIte]
      by_cases hm0 : m.val = 0
      · simp only [hm0, ↓reduceIte]
      · simp only [hm0, ↓reduceIte]
        congr 1
        have hsum_eq : ∀ s : Nat, s ≤ r.val → tailSum t s = tailSum (faceTuple ⟨r.val, hr_lt⟩ t) s := by
          intro s hs
          have hcomp : ∀ {p : Nat} (u : Tuple p n) (k : Nat),
              sumFin (fun j : Fin (p + 1) => if j.val < k then u.1 j else 0) + tailSum u k = n := by
            intro p u k
            unfold tailSum
            have hadd : ∀ {len : Nat} (f g : Fin len → Nat),
                sumFin f + sumFin g = sumFin (fun j => f j + g j) := by
              intro len; induction len with
              | zero => intro _ _; rfl
              | succ len ih =>
                intro f g; unfold sumFin
                have hih := ih (fun j : Fin len => f j.castSucc) (fun j : Fin len => g j.castSucc)
                change (sumFin (fun j : Fin len => f j.castSucc) + f ⟨len, Nat.lt_succ_self len⟩) +
                    (sumFin (fun j : Fin len => g j.castSucc) + g ⟨len, Nat.lt_succ_self len⟩) =
                    sumFin (fun j : Fin len => f j.castSucc + g j.castSucc) + (f ⟨len, Nat.lt_succ_self len⟩ + g ⟨len, Nat.lt_succ_self len⟩)
                rw [← hih]
                have hnat : ∀ a b c d : Nat, (a + b) + (c + d) = (a + c) + (b + d) := fun _ _ _ _ => by omega
                exact hnat _ _ _ _
            rw [hadd]
            have heq : (fun j : Fin (p + 1) => (if j.val < k then u.1 j else 0) + (if k ≤ j.val then u.1 j else 0)) = u.1 := by
              funext j; by_cases hjk : j.val < k
              · simp [hjk, show ¬ (k ≤ j.val) by omega]
              · simp [hjk, show k ≤ j.val by omega]
            rw [heq]; exact u.2
          have h1' := hcomp t s
          have h2' := hcomp (faceTuple ⟨r.val, hr_lt⟩ t) s
          have hpref :
              sumFin (fun j : Fin (q + 2) => if j.val < s then t.1 j else 0) =
              sumFin (fun j : Fin (q + 1) => if j.val < s then (faceTuple ⟨r.val, hr_lt⟩ t).1 j else 0) := by
            change sumFin (fun j : Fin (q + 1) => if j.castSucc.val < s then t.1 j.castSucc else 0) +
                (if q + 1 < s then t.1 ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ else 0) = _
            have hlast0 : (if q + 1 < s then t.1 ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ else 0) = 0 := by
              simp [show ¬ (q + 1 < s) by omega]
            rw [hlast0, Nat.add_zero]
            apply sumFin_ext; intro j
            by_cases hjs : j.val < s
            · have hjr : j.val < r.val := by omega
              simp only [Fin.castSucc, Fin.val_castAdd, hjs, ↓reduceIte]
              unfold faceTuple faceFun; simp only [hjr, ↓reduceDIte]; rfl
            · simp only [Fin.castSucc, Fin.val_castAdd, hjs, ↓reduceIte]
          rw [hpref] at h1'
          omega
        exact hsum_eq m.val h2
    · simp only [h2, ↓reduceDIte, Nat.add_one_ne_zero, ↓reduceIte]
      have hm0 : m.val ≠ 0 := by omega
      simp only [hm0, ↓reduceIte]
      congr 1
      unfold tailSum
      rw [sumFin_succ_first]
      have h0 : (if m.val + 1 ≤ 0 then t.1 ⟨0, Nat.zero_lt_succ (q + 1)⟩ else 0) = 0 := by simp
      rw [h0, Nat.zero_add]
      apply sumFin_ext; intro j
      by_cases hmj : m.val ≤ j.val
      · have hmj1 : m.val + 1 ≤ j.val + 1 := by omega
        have hjr1 : ¬ (j.val < r.val) := by omega
        have hjr2 : j.val ≠ r.val := by omega
        simp only [hmj, hmj1, ↓reduceIte]
        unfold faceTuple faceFun
        simp only [hjr1, ↓reduceDIte]; simp only [hjr2, ↓reduceDIte]
      · have hmj1 : ¬ (m.val + 1 ≤ j.val + 1) := by omega
        simp only [hmj, hmj1, ↓reduceIte]
theorem bPrime_WOp {q n : Nat} (c : Chain (q + 1) n) :
    bp (WOp c) = chainAdd (WOp (b c)) (normOp (eD c)) := by
  have hR_lin : chainAdd (WOp (b c)) (normOp (eD c)) =
      linExt (fun t => chainAdd (WOp (bBasis t)) (normOp (eDBasis t))) c := by
    unfold WOp b normOp eD
    rw [leC, leC]
    funext u; unfold chainAdd linExt
    rw [← foldl_add_distrib]
    apply foldl_add_ext; intro t _
    rw [Rat.mul_add]
  rw [hR_lin]
  unfold bp WOp
  rw [leC]
  apply congrFun (linExt_eq_of_basis _) c
  intro t
  unfold WBasis
  rw [leSCF]
  change sumChainFin _ = chainAdd (linExt WBasis (bBasis t)) (normOp (eDBasis t))
  rw [bBasis_eq_sum_genFace, leSCF]
  unfold normOp eDBasis
  rw [leS, leD]
  unfold normBasis
  rw [← sumChainFin_smul]
  have hL :
      sumChainFin (fun k : Fin (q + 2) =>
        linExt bpB (if k.val = 0 then chainZero
          else chainSmul (- sign (k.val * (q + 1)) * (tailSum t k.val : Rat)) (delta (rT k.val t)))) =
      sumChainFin (fun k : Fin (q + 2) => sumChainFin (fun i : Fin (q + 1) =>
        let rm := kiToRM k i
        chainSmul (-(if (rmToKI rm.1 rm.2).1.val = 0 then (0 : Rat) else (tailSum t (rmToKI rm.1 rm.2).1.val : Rat)) *
            (sign rm.1.val * mulMono (t.1 rm.1)
              (t.1 ⟨(rm.1.val + 1) % (q + 2), Nat.mod_lt _ (Nat.zero_lt_succ (q + 1))⟩) *
              sign (rm.2.val * q)))
          (delta (rT rm.2.val (genFaceTuple rm.1 t))))) := by
    apply sumChainFin_ext; intro k
    by_cases hk0 : k.val = 0
    · simp only [hk0, ↓reduceIte, leZ]
      symm; apply sumChainFin_zero; intro i
      rw [rmToKI_kiToRM k i]
      simp only [hk0, ↓reduceIte, Rat.neg_zero, Rat.zero_mul, zero_chainSmul]
    · simp only [hk0, ↓reduceIte, leS, leD]
      unfold bpB
      rw [← sumChainFin_smul]
      apply sumChainFin_ext; intro i
      rw [rmToKI_kiToRM k i, chainSmul_smul, faceTuple_rotTuple k i t]
      simp only [hk0, ↓reduceIte]
      have hmul :
          mulMono ((rT k.val t).1 ⟨i.val, by omega⟩) ((rT k.val t).1 ⟨i.val + 1, by omega⟩) =
          mulMono (t.1 (kiToRM k i).1)
            (t.1 ⟨((kiToRM k i).1.val + 1) % (q + 2), Nat.mod_lt _ (Nat.zero_lt_succ (q + 1))⟩) := by
        unfold rT kiToRM
        congr 1
        · apply congrArg t.1; apply Fin.ext; dsimp; rw [Nat.add_comm]
        · apply congrArg t.1; apply Fin.ext; dsimp; rw [Nat.mod_add_mod]; congr 1; omega
      rw [hmul]
      have hcoef :
          - sign (k.val * (q + 1)) * (tailSum t k.val : Rat) *
            (sign i.val * mulMono (t.1 (kiToRM k i).1)
              (t.1 ⟨((kiToRM k i).1.val + 1) % (q + 2), Nat.mod_lt _ (Nat.zero_lt_succ (q + 1))⟩)) =
          - (tailSum t k.val : Rat) *
            (sign (kiToRM k i).1.val * mulMono (t.1 (kiToRM k i).1)
              (t.1 ⟨((kiToRM k i).1.val + 1) % (q + 2), Nat.mod_lt _ (Nat.zero_lt_succ (q + 1))⟩) *
              sign ((kiToRM k i).2.val * q)) := by
        rw [Rat.neg_mul, Rat.neg_mul, Rat.neg_mul]
        congr 1
        rw [Rat.mul_assoc (sign (k.val * (q + 1))), Rat.mul_comm (tailSum t k.val : Rat),
          ← Rat.mul_assoc (sign (k.val * (q + 1))), ← Rat.mul_assoc (sign (k.val * (q + 1))),
          sign_kiToRM k i]
        rw [Rat.mul_comm (tailSum t k.val : Rat), Rat.mul_assoc (sign (kiToRM k i).1.val),
          Rat.mul_comm (sign ((kiToRM k i).2.val * q)), ← Rat.mul_assoc (sign (kiToRM k i).1.val),
          Rat.mul_comm (sign (kiToRM k i).1.val * _)]
      rw [hcoef]
  rw [hL]
  rw [sumChainFin_reindex2 kiToRM rmToKI kiToRM_rmToKI rmToKI_kiToRM (fun r m =>
    chainSmul (-(if (rmToKI r m).1.val = 0 then (0 : Rat) else (tailSum t (rmToKI r m).1.val : Rat)) *
        (sign r.val * mulMono (t.1 r)
          (t.1 ⟨(r.val + 1) % (q + 2), Nat.mod_lt _ (Nat.zero_lt_succ (q + 1))⟩) *
          sign (m.val * q)))
      (delta (rT m.val (genFaceTuple r t))))]
  have hsplit_rm :
      sumChainFin (fun r : Fin (q + 2) => sumChainFin (fun m : Fin (q + 1) =>
        chainSmul (-(if (rmToKI r m).1.val = 0 then (0 : Rat) else (tailSum t (rmToKI r m).1.val : Rat)) *
            (sign r.val * mulMono (t.1 r)
              (t.1 ⟨(r.val + 1) % (q + 2), Nat.mod_lt _ (Nat.zero_lt_succ (q + 1))⟩) *
              sign (m.val * q)))
          (delta (rT m.val (genFaceTuple r t))))) =
      chainAdd
        (sumChainFin (fun r : Fin (q + 2) => sumChainFin (fun m : Fin (q + 1) =>
          chainSmul (-(if m.val = 0 then (0 : Rat) else (tailSum (genFaceTuple r t) m.val : Rat)) *
              (sign r.val * mulMono (t.1 r)
                (t.1 ⟨(r.val + 1) % (q + 2), Nat.mod_lt _ (Nat.zero_lt_succ (q + 1))⟩) *
                sign (m.val * q)))
            (delta (rT m.val (genFaceTuple r t))))))
        (sumChainFin (fun r : Fin (q + 2) => sumChainFin (fun m : Fin (q + 1) =>
          chainSmul (-(if r.val = q + 1 then (t.1 ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ : Rat) else 0) *
              (sign r.val * mulMono (t.1 r)
                (t.1 ⟨(r.val + 1) % (q + 2), Nat.mod_lt _ (Nat.zero_lt_succ (q + 1))⟩) *
                sign (m.val * q)))
            (delta (rT m.val (genFaceTuple r t)))))) := by
    rw [← sumChainFin_add]
    apply sumChainFin_ext; intro r
    rw [← sumChainFin_add]
    apply sumChainFin_ext; intro m
    rw [tailSum_genFace t r m, Rat.neg_add, Rat.add_mul]
    funext u; unfold chainAdd chainSmul; exact Rat.add_mul _ _ _
  rw [hsplit_rm]
  congr 1
  · apply sumChainFin_ext; intro r
    rw [leS, leD]
    unfold WBasis
    rw [← sumChainFin_smul]
    apply sumChainFin_ext; intro m
    by_cases hm0 : m.val = 0
    · simp only [hm0, ↓reduceIte, Rat.neg_zero, Rat.zero_mul, zero_chainSmul, chainSmul_zero]
    · simp only [hm0, ↓reduceIte, chainSmul_smul]
      congr 1
      rw [Rat.neg_mul, Rat.neg_mul, Rat.mul_neg]
      congr 1
      rw [Rat.mul_comm (tailSum (genFaceTuple r t) m.val : Rat), Rat.mul_assoc (sign r.val * _)]
  ·
    conv => lhs; unfold sumChainFin
    have hinit :
        sumChainFin (fun i : Fin (q + 1) => sumChainFin (fun m : Fin (q + 1) =>
          chainSmul (-(if i.castSucc.val = q + 1 then (t.1 ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ : Rat) else 0) *
              (sign i.castSucc.val * mulMono (t.1 i.castSucc)
                (t.1 ⟨(i.castSucc.val + 1) % (q + 2), Nat.mod_lt _ (Nat.zero_lt_succ (q + 1))⟩) *
                sign (m.val * q)))
            (delta (rT m.val (genFaceTuple i.castSucc t))))) = chainZero := by
      apply sumChainFin_zero; intro i
      apply sumChainFin_zero; intro m
      have hne : i.castSucc.val ≠ q + 1 := by simp [Fin.castSucc]; omega
      simp only [hne, ↓reduceIte, Rat.neg_zero, Rat.zero_mul, zero_chainSmul]
    rw [hinit, chainZero_add]
    change sumChainFin _ = sumChainFin _
    apply sumChainFin_ext; intro m
    simp only [↓reduceIte, chainSmul_smul]
    have hfl : genFaceTuple ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ t = faceLastTuple t := by
      unfold genFaceTuple; simp
    have h0 : (⟨(q + 1 + 1) % (q + 2), Nat.mod_lt _ (Nat.zero_lt_succ (q + 1))⟩ : Fin (q + 2)) =
        ⟨0, Nat.zero_lt_succ (q + 1)⟩ := Fin.ext (Nat.mod_self (q + 2))
    rw [hfl, h0]
    congr 1
    rw [sign_succ (q + 1), Rat.neg_mul, Rat.neg_mul, Rat.neg_mul, Rat.neg_mul]
    congr 1
    have hmul4 : ∀ a b c d : Rat, a * (b * c * d) = b * a * c * d := fun a b c d => by
      rw [← Rat.mul_assoc a (b * c) d, ← Rat.mul_assoc a b c, Rat.mul_comm a b]
    exact hmul4 _ _ _ _
theorem WOp_telescope {q n : Nat} (c : Chain q n) :
    chainAdd (chainSub (WOp c) (cycOp (WOp c))) (eD (sM1 (normOp c))) =
    chainSmul (n : Rat) c := by
  have hL :
      chainAdd (chainSub (WOp c) (cycOp (WOp c))) (eD (sM1 (normOp c))) =
      linExt (fun t =>
        chainAdd (chainSub (WBasis t) (cycOp (WBasis t))) (eD (sM1 (normBasis t)))) c := by
    have hc1 : cycOp (WOp c) = linExt (fun t => cycOp (WBasis t)) c := by
      unfold cycOp WOp; exact leC _ _ c
    have hc2 : eD (sM1 (normOp c)) = linExt (fun t => eD (sM1 (normBasis t))) c := by
      unfold eD sM1 normOp; rw [leC, leC]
      exact congrFun (linExt_eq_of_basis (fun t => (leC _ _ _).symm)) c
    rw [hc1, hc2]; unfold WOp
    rw [linExt_sub_fn, linExt_add_fn]
  have hR : chainSmul (n : Rat) c = linExt (fun t => chainSmul (n : Rat) (delta t)) c := by
    conv => lhs; arg 2; rw [← linExt_delta_id c]
    funext u; unfold chainSmul linExt
    rw [← foldl_add_smul_left]
    apply foldl_add_ext; intro t _
    rw [← Rat.mul_assoc, Rat.mul_comm (n : Rat), Rat.mul_assoc]
  rw [hL, hR]
  apply congrFun (linExt_eq_of_basis _) c
  intro t
  have hcycW :
      cycOp (WBasis t) =
      sumChainFin (fun j : Fin (q + 1) =>
        if j.val = q then chainZero
        else chainSmul (- sign (j.val * q) * (tailSum t (j.val + 1) : Rat))
          (delta (rT j.val t))) := by
    unfold cycOp WBasis
    rw [leSCF]
    have hstep :
        (fun k : Fin (q + 1) =>
          linExt (fun u => chainSmul (sign q) (delta (cycTuple u)))
            (if k.val = 0 then chainZero
             else chainSmul (- sign (k.val * q) * (tailSum t k.val : Rat)) (delta (rT k.val t)))) =
        fun k : Fin (q + 1) =>
          let j : Fin (q + 1) := ⟨(k.val + q) % (q + 1), Nat.mod_lt _ (Nat.zero_lt_succ q)⟩
          if j.val = q then chainZero
          else chainSmul (- sign (j.val * q) * (tailSum t (j.val + 1) : Rat)) (delta (rT j.val t)) := by
      funext k
      by_cases hk0 : k.val = 0
      · have hjq : (k.val + q) % (q + 1) = q := by rw [hk0, Nat.zero_add]; exact Nat.mod_eq_of_lt (Nat.lt_succ_self q)
        simp only [hk0, ↓reduceIte, leZ]
        have h0q : (0 + q) % (q + 1) = q := by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (Nat.lt_succ_self q)
        simp only [h0q, ↓reduceIte]
      · have hj : (k.val + q) % (q + 1) = k.val - 1 := by
          have hlt := k.isLt
          have heq : k.val + q = (q + 1) + (k.val - 1) := by omega
          rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have hjne : (k.val + q) % (q + 1) ≠ q := by have := k.isLt; omega
        simp only [hk0, hjne, ↓reduceIte, leS, leD, chainSmul_smul]
        rw [cycTuple_eq_rotTuple, rotTuple_add, ← rotTuple_mod, Nat.add_comm q k.val]
        have hk_eq : (k.val + q) % (q + 1) + 1 = k.val := by omega
        rw [hk_eq]
        congr 1
        rw [Rat.neg_mul, Rat.neg_mul, Rat.neg_mul]
        congr 1
        rw [Rat.mul_assoc, Rat.mul_comm (tailSum t k.val : Rat), ← Rat.mul_assoc]
        congr 1
        rw [← sign_add]
        unfold sign
        have hpar : (k.val * q + q) % 2 = ((k.val - 1) * q) % 2 := by
          have hdiff : k.val * q + q = (k.val - 1) * q + 2 * q := by
            have hk1 : k.val = (k.val - 1) + 1 := by omega
            conv => lhs; rw [hk1, Nat.add_mul, Nat.one_mul]
            omega
          rw [hdiff]; omega
        rw [hj]; simp [hpar]
    rw [hstep]
    exact sumChainFin_reindex
      (fun k : Fin (q + 1) => ⟨(k.val + q) % (q + 1), Nat.mod_lt _ (Nat.zero_lt_succ q)⟩)
      (fun j : Fin (q + 1) => ⟨(j.val + 1) % (q + 1), Nat.mod_lt _ (Nat.zero_lt_succ q)⟩)
      (fun j => Fin.ext (by
        dsimp; rw [Nat.mod_add_mod]
        have hlt := j.isLt
        have heq : j.val + 1 + q = (q + 1) + j.val := by omega
        rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]))
      (fun k => Fin.ext (by
        dsimp; rw [Nat.mod_add_mod]
        have hlt := k.isLt
        have heq : k.val + q + 1 = (q + 1) + k.val := by omega
        rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]))
      (fun j : Fin (q + 1) =>
        if j.val = q then chainZero
        else chainSmul (- sign (j.val * q) * (tailSum t (j.val + 1) : Rat)) (delta (rT j.val t)))
  have heD_term :
      eD (sM1 (normBasis t)) =
      sumChainFin (fun j : Fin (q + 1) =>
        chainSmul (sign (j.val * q) * (t.1 j : Rat)) (delta (rT j.val t))) := by
    unfold eD sM1 normBasis
    rw [leSCF, leSCF]
    have hstep :
        (fun k : Fin (q + 1) =>
          linExt eDBasis (linExt (fun u => delta (s1T u))
            (chainSmul (sign (k.val * q)) (delta (rT k.val t))))) =
        fun k : Fin (q + 1) =>
          let j : Fin (q + 1) := ⟨(k.val + q) % (q + 1), Nat.mod_lt _ (Nat.zero_lt_succ q)⟩
          chainSmul (sign (j.val * q) * (t.1 j : Rat)) (delta (rT j.val t)) := by
      funext k
      rw [leS, leD, leS, leD]
      unfold eDBasis
      rw [chainSmul_smul]
      have hmul : mulMono ((s1T (rT k.val t)).1 ⟨q + 1, Nat.lt_succ_self (q + 1)⟩)
          ((s1T (rT k.val t)).1 ⟨0, Nat.zero_lt_succ (q + 1)⟩) = 1 := by
        unfold s1T; simp [mulMono_zero_right]
      have hval : (s1T (rT k.val t)).1 ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ =
          t.1 ⟨(k.val + q) % (q + 1), Nat.mod_lt _ (Nat.zero_lt_succ q)⟩ := by
        unfold s1T rT; simp only [Nat.add_one_ne_zero, ↓reduceDIte]
        apply congrArg t.1; apply Fin.ext; dsimp; rw [Nat.add_comm]
      have hface : faceLastTuple (s1T (rT k.val t)) =
          rT ((k.val + q) % (q + 1)) t := by
        have h1 : faceLastTuple (s1T (rT k.val t)) = cycTuple (rT k.val t) := by
          apply Subtype.ext; funext i
          unfold faceLastTuple faceLastFun s1T cycTuple cycFun
          by_cases hi : i.val = 0
          · simp only [hi, ↓reduceDIte, Nat.add_zero]; rfl
          · simp only [hi, ↓reduceDIte]
        rw [h1, cycTuple_eq_rotTuple, rotTuple_add, ← rotTuple_mod, Nat.add_comm]
      rw [hmul, Rat.mul_one, hval, hface]
      congr 1
      rw [← Rat.mul_assoc]
      congr 1
      rw [sign_succ (q + 1), sign_succ q, Rat.neg_neg, ← sign_add]
      unfold sign
      have hpar : (k.val * q + q) % 2 = (((k.val + q) % (q + 1)) * q) % 2 := by
        by_cases hk : k.val = 0
        · rw [hk, Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt (Nat.lt_succ_self q)]
          have hqq : (q * q) % 2 = q % 2 := by
            have hq : q % 2 = 0 ∨ q % 2 = 1 := by omega
            rcases hq with hq | hq <;> simp [Nat.mul_mod, hq]
          exact hqq.symm
        · have hmod : (k.val + q) % (q + 1) = k.val - 1 := by
            have hlt := k.isLt
            have heq : k.val + q = (q + 1) + (k.val - 1) := by omega
            rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hmod]
          have hdiff : k.val * q + q = (k.val - 1) * q + 2 * q := by
            have hk1 : k.val = (k.val - 1) + 1 := by omega
            conv => lhs; rw [hk1, Nat.add_mul, Nat.one_mul]
            omega
          rw [hdiff]; omega
      simp [hpar]
    rw [hstep]
    exact sumChainFin_reindex
      (fun k : Fin (q + 1) => ⟨(k.val + q) % (q + 1), Nat.mod_lt _ (Nat.zero_lt_succ q)⟩)
      (fun j : Fin (q + 1) => ⟨(j.val + 1) % (q + 1), Nat.mod_lt _ (Nat.zero_lt_succ q)⟩)
      (fun j => Fin.ext (by
        dsimp; rw [Nat.mod_add_mod]
        have hlt := j.isLt
        have heq : j.val + 1 + q = (q + 1) + j.val := by omega
        rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]))
      (fun k => Fin.ext (by
        dsimp; rw [Nat.mod_add_mod]
        have hlt := k.isLt
        have heq : k.val + q + 1 = (q + 1) + k.val := by omega
        rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]))
      (fun j : Fin (q + 1) => chainSmul (sign (j.val * q) * (t.1 j : Rat)) (delta (rT j.val t)))
  rw [hcycW, heD_term]
  unfold WBasis
  funext u
  unfold chainAdd chainSub
  rw [scfA, scfA, scfA]
  have hneg : - srf (fun i : Fin (q + 1) => (if i.val = q then chainZero else chainSmul (- sign (i.val * q) * (tailSum t (i.val + 1) : Rat)) (delta (rT i.val t))) u) =
      (-1 : Rat) * srf (fun i : Fin (q + 1) => (if i.val = q then chainZero else chainSmul (- sign (i.val * q) * (tailSum t (i.val + 1) : Rat)) (delta (rT i.val t))) u) := by
    rw [Rat.neg_mul, Rat.one_mul]
  rw [Rat.sub_eq_add_neg, hneg, ← srfS (-1)]
  rw [← srfA, ← srfA]
  rw [srf1 ⟨0, Nat.zero_lt_succ q⟩ _ (fun j hj => by
    have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
    simp only [hj0, ↓reduceIte]
    have hts := tailSum_succ t j.val j.isLt
    by_cases hjq : j.val = q
    · have hts0 : tailSum t (j.val + 1) = 0 := tailSum_gt t (j.val + 1) (by omega)
      have hts_eq : tailSum t j.val = t.1 j := by rw [hts, hts0, Nat.add_zero]
      simp only [hjq, ↓reduceIte, chainZero, Rat.mul_zero, Rat.add_zero]
      unfold chainSmul
      have hts_q : tailSum t q = t.1 j := by rw [← hts_eq]; exact congrArg (tailSum t) hjq.symm
      rw [hts_q, Rat.neg_mul, Rat.neg_mul, Rat.add_comm, Rat.add_neg_cancel]
    · simp only [hjq, ↓reduceIte]
      unfold chainSmul
      rw [hts, Rat.natCast_add]
      rw [Rat.neg_mul, Rat.neg_mul, Rat.neg_mul, Rat.neg_mul, Rat.one_mul, Rat.neg_mul, Rat.neg_neg]
      rw [← Rat.neg_mul, ← Rat.add_mul, ← Rat.add_mul]
      have hcoef :
          - (sign (j.val * q) * ((t.1 j : Rat) + (tailSum t (j.val + 1) : Rat))) +
            sign (j.val * q) * (tailSum t (j.val + 1) : Rat) +
            sign (j.val * q) * (t.1 j : Rat) = 0 := by
        rw [Rat.mul_add, Rat.neg_add,
          Rat.add_assoc (- (sign (j.val * q) * (t.1 j : Rat))),
          Rat.add_comm (- (sign (j.val * q) * (tailSum t (j.val + 1) : Rat))),
          Rat.add_neg_cancel, Rat.add_zero, Rat.add_comm, Rat.add_neg_cancel]
      rw [hcoef, Rat.zero_mul])]
  simp only [↓reduceIte, chainZero, Rat.zero_add, Nat.zero_mul, sign_zero, Rat.one_mul, rotTuple_zero]
  have hts0 : tailSum t 0 = t.1 ⟨0, Nat.zero_lt_succ q⟩ + tailSum t 1 :=
    tailSum_succ t 0 (Nat.zero_lt_succ q)
  rw [tailSum_zero] at hts0
  by_cases hq0 : (0 : Nat) = q
  · have ht1 : tailSum t 1 = 0 := tailSum_gt t 1 (by omega)
    have hn_eq : n = t.1 ⟨0, Nat.zero_lt_succ q⟩ := by omega
    simp only [hq0, ↓reduceIte, chainZero, Rat.mul_zero, Rat.zero_add, hn_eq]
  · simp only [hq0, ↓reduceIte]
    unfold chainSmul
    rw [Rat.neg_mul, Rat.one_mul, Rat.neg_mul, Rat.neg_mul, Rat.one_mul, Rat.neg_neg]
    rw [← Rat.add_mul, Rat.add_comm, ← Rat.natCast_add, ← hts0]
theorem cartan_homotopy_succ {q n : Nat} (c : Chain (q + 1) n) :
    chainAdd (chainAdd (b (ED c)) (ED (b c)))
      (chainAdd (BOp (eD c)) (eD (sM1 (normOp c)))) =
    chainSmul (n : Rat) c := by
  unfold ED EPrime BOp
  rw [b_oneMinusT, bPrime_sM1_succ, bPrime_WOp]
  have hs_add : sM1 (chainAdd (WOp (b c)) (normOp (eD c))) =
      chainAdd (sM1 (WOp (b c))) (sM1 (normOp (eD c))) := by
    unfold sM1; exact leA _ _ _
  rw [hs_add]
  have hcyc_sub : cycOp (chainSub (WOp c) (chainAdd (sM1 (WOp (b c))) (sM1 (normOp (eD c))))) =
      chainSub (cycOp (WOp c)) (chainAdd (cycOp (sM1 (WOp (b c)))) (cycOp (sM1 (normOp (eD c))))) := by
    unfold cycOp; rw [linExt_sub, leA]
  rw [hcyc_sub]
  rw [← WOp_telescope c]
  funext u; unfold chainAdd chainSub
  let w := WOp c u
  let tw := cycOp (WOp c) u
  let a := sM1 (WOp (b c)) u
  let ta := cycOp (sM1 (WOp (b c))) u
  let d := sM1 (normOp (eD c)) u
  let td := cycOp (sM1 (normOp (eD c))) u
  let e := eD (sM1 (normOp c)) u
  change ((w - (a + d) - (tw - (ta + td))) + (a - ta)) + ((d - td) + e) = (w - tw) + e
  have h1 : (w - (a + d) - (tw - (ta + td))) + (a - ta) + (d - td) = w - tw := by
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
      Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
    rw [Rat.neg_add, Rat.neg_add, Rat.neg_add, Rat.neg_add, Rat.neg_neg, Rat.neg_neg]
    have ha : ∀ p q r s : Rat, (p + q) + (r + s) = (p + r) + (q + s) := fun p q r s => by
      rw [Rat.add_assoc, ← Rat.add_assoc q r s, Rat.add_comm q r, Rat.add_assoc r q s, ← Rat.add_assoc]
    have hstep1 : w + (-a + -d) + (-tw + (ta + td)) + (a + -ta) + (d + -td) =
        (w + -tw) + (((-a + a) + (-d + d)) + ((ta + -ta) + (td + -td))) := by
      rw [ha w (-a + -d) (-tw) (ta + td),
        Rat.add_assoc (w + -tw), Rat.add_assoc (w + -tw)]
      congr 1
      rw [Rat.add_assoc (-a + -d + (ta + td)) (a + -ta) (d + -td),
        ha (a) (-ta) (d) (-td),
        ha (-a + -d) (ta + td) (a + d) (-ta + -td),
        ha (-a) (-d) a d, ha ta td (-ta) (-td)]
    rw [hstep1, Rat.add_comm (-a) (a), Rat.add_neg_cancel,
      Rat.add_comm (-d) (d), Rat.add_neg_cancel,
      Rat.add_neg_cancel, Rat.add_neg_cancel,
      Rat.add_zero, Rat.add_zero, Rat.add_zero]
  rw [← Rat.add_assoc, h1]
theorem goodwillie_reduction {q n : Nat} (hn : n > 0) (c : Chain (q + 1) n)
    (hcyc : IsCyclicCycle (q + 1) n c) :
    ∃ z : Chain (q + 1) n, b z = chainZero ∧ IsCyclicBoundary (q + 1) n (chainSub c z) := by
  rcases hcyc with ⟨u, hu⟩
  have hn_ne : (n : Rat) ≠ 0 := fun h => by
    have : n = 0 := Rat.natCast_inj.mp h
    omega
  let invN : Rat := (n : Rat)⁻¹
  let z : Chain (q + 1) n := chainSmul invN (eD (sM1 (normOp c)))
  refine ⟨z, ?_, ?_⟩
  ·
    have hbs : b (sM1 (normOp c)) = chainZero := by
      rw [b_sM1_succ, cycOp_normOp, chainSub_self, bPrime_normOp, hu, normOp_oneMinusT]
      have hs0 : sM1 (chainZero : Chain q n) = chainZero := by unfold sM1; exact leZ _
      rw [hs0, chainSub_zero]
    have hbe : b (eD (sM1 (normOp c))) = chainZero := by
      have h0 := b_eD_add_eD_b (sM1 (normOp c))
      rw [hbs] at h0
      have he0 : eD (chainZero : Chain (q + 1) n) = chainZero := by unfold eD; exact leZ _
      rw [he0, chainAdd_zero] at h0
      exact h0
    unfold z b
    rw [leS]
    change chainSmul invN (b (eD (sM1 (normOp c)))) = chainZero
    rw [hbe, chainSmul_zero]
  ·
    refine ⟨chainSmul invN (ED c),
      chainSmul invN (chainAdd (EPrime (b c)) (sM1 (normOp (eD c)))), ?_⟩
    have hcart := cartan_homotopy_succ c
    have hmul := congrArg (chainSmul invN) hcart
    rw [chainSmul_smul, Rat.inv_mul_cancel _ hn_ne, one_chainSmul] at hmul
    rw [chainSmul_add, chainSmul_add, chainSmul_add] at hmul
    unfold b cycOp
    rw [leS, leS]
    change chainSub c (chainSmul invN (eD (sM1 (normOp c)))) =
      chainAdd (chainSmul invN (b (ED c)))
        (chainSub (chainSmul invN (chainAdd (EPrime (b c)) (sM1 (normOp (eD c)))))
          (chainSmul invN (cycOp (chainAdd (EPrime (b c)) (sM1 (normOp (eD c)))))))
    have hcyc_add : cycOp (chainAdd (EPrime (b c)) (sM1 (normOp (eD c)))) =
        chainAdd (cycOp (EPrime (b c))) (cycOp (sM1 (normOp (eD c)))) := by
      unfold cycOp; exact leA _ _ _
    rw [hcyc_add, ← chainSmul_sub]
    have hsub_add :
        chainSub (chainAdd (EPrime (b c)) (sM1 (normOp (eD c))))
          (chainAdd (cycOp (EPrime (b c))) (cycOp (sM1 (normOp (eD c))))) =
        chainAdd (ED (b c)) (BOp (eD c)) := by
      unfold ED BOp
      funext v; unfold chainSub chainAdd; dsimp
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add]
      rw [Rat.add_assoc, ← Rat.add_assoc (sM1 (normOp (eD c)) v),
        Rat.add_comm (sM1 (normOp (eD c)) v), Rat.add_assoc, ← Rat.add_assoc]
    rw [hsub_add, chainSmul_add]
    conv => lhs; arg 1; rw [← hmul]
    funext v; unfold chainSub chainAdd
    rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_assoc, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
theorem mulMono_3 (x y z : Nat) :
    mulMono y z * mulMono x (y + z) = mulMono x y * mulMono (x + y) z := by
  unfold mulMono
  rcases (by omega : x % 2 = 0 ∨ x % 2 = 1) with hx | hx <;>
  rcases (by omega : y % 2 = 0 ∨ y % 2 = 1) with hy | hy <;>
  rcases (by omega : z % 2 = 0 ∨ z % 2 = 1) with hz | hz <;>
    simp [hx, hy, hz, Nat.add_mod]
def lew {q q' m1 m2 : Nat} (f : Tuple q m1 → Chain q' m2) (c : Chain q m1) : Chain q' m2 :=
  fun u => (allFinTuples (q + 1) m1).foldl (fun acc t => acc + c t * f t u) 0
theorem lewD {q q' m1 m2 : Nat} (f : Tuple q m1 → Chain q' m2) (t : Tuple q m1) :
    lew f (delta t) = f t := by
  funext u; unfold lew delta
  exact foldl_add_single (allTuples q m1) (allTuples_nodup q m1) t (allTuples_mem t) (fun x => f x u)
theorem lewZ {q q' m1 m2 : Nat} (f : Tuple q m1 → Chain q' m2) :
    lew f (chainZero : Chain q m1) = chainZero := by
  funext u; unfold lew chainZero
  exact foldl_add_eq_zero _ _ (fun _ _ => Rat.zero_mul _)
theorem linExtW_add {q q' m1 m2 : Nat} (f : Tuple q m1 → Chain q' m2) (c1 c2 : Chain q m1) :
    lew f (chainAdd c1 c2) = chainAdd (lew f c1) (lew f c2) := by
  funext u; unfold lew chainAdd
  rw [← foldl_add_distrib]
  apply foldl_add_ext; intro t _; exact Rat.add_mul (c1 t) (c2 t) (f t u)
theorem lewS {q q' m1 m2 : Nat} (f : Tuple q m1 → Chain q' m2) (α : Rat) (c : Chain q m1) :
    lew f (chainSmul α c) = chainSmul α (lew f c) := by
  funext u; unfold lew chainSmul
  rw [← foldl_add_smul_left]
  apply foldl_add_ext; intro t _; exact Rat.mul_assoc α (c t) (f t u)
theorem linExtW_sub {q q' m1 m2 : Nat} (f : Tuple q m1 → Chain q' m2) (c1 c2 : Chain q m1) :
    lew f (chainSub c1 c2) = chainSub (lew f c1) (lew f c2) := by
  have hsub : ∀ {p n : Nat} (x y : Chain p n), chainSub x y = chainAdd x (chainSmul (-1) y) := by
    intro p n x y; funext u; unfold chainSub chainAdd chainSmul
    rw [Rat.sub_eq_add_neg, Rat.neg_mul, Rat.one_mul]
  rw [hsub c1 c2, linExtW_add, lewS, hsub]
theorem linExtW_eq_of_basis {q q' m1 m2 : Nat} {f g : Tuple q m1 → Chain q' m2}
    (h : ∀ t, f t = g t) : lew f = lew g := by
  funext c u; unfold lew
  apply foldl_add_ext; intro t _; rw [h t]
theorem lewC {q1 q2 q3 m1 m2 m3 : Nat}
    (g : Tuple q2 m2 → Chain q3 m3) (f : Tuple q1 m1 → Chain q2 m2) (c : Chain q1 m1) :
    lew g (lew f c) = lew (fun t => lew g (f t)) c := by
  funext u; unfold lew
  have h1 : ∀ (l : List (Tuple q2 m2)),
      l.foldl (fun acc s => acc + (allFinTuples (q1 + 1) m1).foldl (fun a t => a + c t * f t s) 0 * g s u) 0 =
      (allFinTuples (q1 + 1) m1).foldl (fun a t => a + c t * l.foldl (fun acc s => acc + f t s * g s u) 0) 0 := by
    intro l
    induction l with
    | nil =>
      symm; exact foldl_add_eq_zero _ _ (fun _ _ => Rat.mul_zero _)
    | cons x xs ih =>
      rw [foldl_add_cons, ih]
      have hdist :
          (allFinTuples (q1 + 1) m1).foldl (fun a t => a + c t * f t x) 0 * g x u =
          (allFinTuples (q1 + 1) m1).foldl (fun a t => a + c t * (f t x * g x u)) 0 := by
        rw [← foldl_add_smul_right]
        apply foldl_add_ext; intro t _; exact Rat.mul_assoc (c t) (f t x) (g x u)
      rw [hdist, ← foldl_add_distrib]
      apply foldl_add_ext; intro t _
      rw [foldl_add_cons, Rat.mul_add]
  exact h1 (allFinTuples (q2 + 1) m2)
theorem linExt_eq_linExtW {q q' n : Nat} (f : Tuple q n → Chain q' n) (c : Chain q n) :
    linExt f c = lew f c := rfl
theorem linExtW_sumChainFin {q q' m1 m2 : Nat} (f : Tuple q m1 → Chain q' m2) :
    ∀ {k : Nat} (g : Fin k → Chain q m1),
      lew f (sumChainFin g) = sumChainFin (fun i => lew f (g i))
  | 0, _ => lewZ f
  | _ + 1, g => by
    change lew f (chainAdd (sumChainFin (fun i => g i.castSucc)) (g ⟨_, _⟩)) =
      chainAdd (sumChainFin (fun i => lew f (g i.castSucc))) (lew f (g ⟨_, _⟩))
    rw [linExtW_add, linExtW_sumChainFin f]
def azF {q : Nat} (f : Fin (q + 1) → Nat) : Fin (q + 2) → Nat :=
  fun j => if h : j.val < q + 1 then f ⟨j.val, h⟩ else 0
theorem sumFin_appendZeroFun {q : Nat} (f : Fin (q + 1) → Nat) :
    sumFin (azF f) = sumFin f := by
  change sumFin (fun j : Fin (q + 1) => azF f j.castSucc) +
    azF f ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ = sumFin f
  have hlast : azF f ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ = 0 := by
    unfold azF; simp
  rw [hlast, Nat.add_zero]
  apply sumFin_ext; intro j
  unfold azF; simp [Fin.castSucc]
def azT {q n : Nat} (t : Tuple q n) : Tuple (q + 1) n :=
  ⟨azF t.1, by rw [sumFin_appendZeroFun]; exact t.2⟩
def azC {q n : Nat} (c : Chain q n) : Chain (q + 1) n :=
  linExt (fun t => delta (azT t)) c
def tA {q n : Nat} (c : Chain (q + 1) n) : Chain q n :=
  linExt (fun t =>
    chainSmul (mulMono (t.1 ⟨q + 1, Nat.lt_succ_self (q + 1)⟩) (t.1 ⟨0, Nat.zero_lt_succ (q + 1)⟩))
      (delta (faceLastTuple t))) c
theorem tensorA_zero {q n : Nat} : tA (chainZero : Chain (q + 1) n) = chainZero :=
  leZ _
theorem tensorA_add {q n : Nat} (c1 c2 : Chain (q + 1) n) :
    tA (chainAdd c1 c2) = chainAdd (tA c1) (tA c2) :=
  leA _ c1 c2
theorem tensorA_sub {q n : Nat} (c1 c2 : Chain (q + 1) n) :
    tA (chainSub c1 c2) = chainSub (tA c1) (tA c2) :=
  linExt_sub _ c1 c2
theorem tensorA_smul {q n : Nat} (α : Rat) (c : Chain (q + 1) n) :
    tA (chainSmul α c) = chainSmul α (tA c) :=
  leS _ α c
theorem tensorA_appendZero {q n : Nat} (c : Chain q n) :
    tA (azC c) = c := by
  unfold tA azC
  rw [leC]
  have h : linExt (fun t : Tuple q n =>
      linExt (fun u => chainSmul (mulMono (u.1 ⟨q + 1, Nat.lt_succ_self (q + 1)⟩) (u.1 ⟨0, Nat.zero_lt_succ (q + 1)⟩))
        (delta (faceLastTuple u))) (delta (azT t))) = linExt delta := by
    apply linExt_eq_of_basis; intro t
    rw [leD]
    have hmul : mulMono ((azT t).1 ⟨q + 1, Nat.lt_succ_self (q + 1)⟩)
        ((azT t).1 ⟨0, Nat.zero_lt_succ (q + 1)⟩) = 1 := by
      unfold azT azF; simp [mulMono_zero_left]
    have hface : faceLastTuple (azT t) = t := by
      apply Subtype.ext; funext j
      unfold faceLastTuple faceLastFun azT azF
      by_cases hj : j.val = 0
      · simp only [hj, Nat.lt_irrefl, Nat.zero_lt_succ, ↓reduceDIte, Nat.zero_add]
        apply congrArg t.1; apply Fin.ext; exact hj.symm
      · simp only [hj, j.isLt, ↓reduceDIte]
    rw [hmul, hface, one_chainSmul]
  rw [h, linExt_delta_id]
theorem tensorA_bPrime {q n : Nat} (c : Chain (q + 2) n) :
    tA (bp c) = b (tA c) := by
  unfold tA bp b
  rw [leC, leC]
  apply congrFun (linExt_eq_of_basis _) c
  intro t
  rw [leS, leD]
  unfold bpB bBasis
  rw [leSCF]
  conv => lhs; unfold sumChainFin
  rw [chainSmul_add, ← sumChainFin_smul]
  congr 1
  · apply sumChainFin_ext; intro i
    dsimp only
    rw [leS, leD, chainSmul_smul, chainSmul_smul]
    by_cases hi0 : i.val = 0
    · have hface : faceLastTuple (faceTuple i.castSucc t) = faceTuple ⟨0, Nat.zero_lt_succ q⟩ (faceLastTuple t) := by
        apply Subtype.ext; funext j
        unfold faceLastTuple faceLastFun faceTuple faceFun
        by_cases hj0 : j.val = 0
        · simp only [Fin.castSucc, Fin.val_castAdd, hj0, hi0, Nat.lt_irrefl, ↓reduceDIte, Nat.zero_add]
          simp only [show ¬ (q + 1 < 0) by omega, show q + 1 ≠ 0 by omega, Nat.add_one_ne_zero, ↓reduceDIte]
          omega
        · simp only [Fin.castSucc, Fin.val_castAdd, hj0, hi0, show ¬ (j.val < 0) by omega, Nat.add_one_ne_zero, ↓reduceDIte]
      have hmul :
          (sign i.castSucc.val * mulMono (t.1 ⟨i.castSucc.val, by omega⟩) (t.1 ⟨i.castSucc.val + 1, by omega⟩)) *
            mulMono ((faceTuple i.castSucc t).1 ⟨q + 1, Nat.lt_succ_self (q + 1)⟩) ((faceTuple i.castSucc t).1 ⟨0, Nat.zero_lt_succ (q + 1)⟩) =
          mulMono (t.1 ⟨q + 2, Nat.lt_succ_self (q + 2)⟩) (t.1 ⟨0, Nat.zero_lt_succ (q + 2)⟩) *
            (sign i.val * mulMono ((faceLastTuple t).1 ⟨i.val, by omega⟩) ((faceLastTuple t).1 ⟨i.val + 1, by omega⟩)) := by
        have hfl_q1 : (faceTuple i.castSucc t).1 ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ = t.1 ⟨q + 2, Nat.lt_succ_self (q + 2)⟩ := by
          unfold faceTuple faceFun; simp [Fin.castSucc, hi0]
        have hfl_0 : (faceTuple i.castSucc t).1 ⟨0, Nat.zero_lt_succ (q + 1)⟩ =
            t.1 ⟨0, Nat.zero_lt_succ (q + 2)⟩ + t.1 ⟨1, by omega⟩ := by
          unfold faceTuple faceFun; simp [Fin.castSucc, hi0]
        have hlt_0 : (faceLastTuple t).1 ⟨i.val, by omega⟩ =
            t.1 ⟨q + 2, Nat.lt_succ_self (q + 2)⟩ + t.1 ⟨0, Nat.zero_lt_succ (q + 2)⟩ := by
          unfold faceLastTuple faceLastFun; simp [hi0]
        have hlt_1 : (faceLastTuple t).1 ⟨i.val + 1, by omega⟩ = t.1 ⟨1, by omega⟩ := by
          unfold faceLastTuple faceLastFun; simp [hi0]
        have hti0 : t.1 ⟨i.castSucc.val, by omega⟩ = t.1 ⟨0, Nat.zero_lt_succ (q + 2)⟩ := by
          apply congrArg t.1; apply Fin.ext; exact hi0
        have hti1 : t.1 ⟨i.castSucc.val + 1, by omega⟩ = t.1 ⟨1, by omega⟩ := by
          apply congrArg t.1; apply Fin.ext; change i.val + 1 = 1; omega
        have hcs : sign i.castSucc.val = sign i.val := rfl
        rw [hfl_q1, hfl_0, hlt_0, hlt_1, hti0, hti1, hcs, hi0, sign_zero, Rat.one_mul, Rat.one_mul]
        exact mulMono_3 (t.1 ⟨q + 2, _⟩) (t.1 ⟨0, _⟩) (t.1 ⟨1, _⟩)
      have hface' : faceTuple ⟨0, Nat.zero_lt_succ q⟩ (faceLastTuple t) = faceTuple i (faceLastTuple t) := by
        congr 1; apply Fin.ext; exact hi0.symm
      rw [hmul, hface, hface']
    · have hface : faceLastTuple (faceTuple i.castSucc t) = faceTuple i (faceLastTuple t) := by
        apply Subtype.ext; funext j
        unfold faceLastTuple faceLastFun faceTuple faceFun
        by_cases hj0 : j.val = 0
        · simp only [Fin.castSucc, Fin.val_castAdd, hj0, show 0 < i.val by omega, ↓reduceDIte]
          have hq1 : ¬ (q + 1 < i.val) := by have := i.isLt; omega
          have hq2 : q + 1 ≠ i.val := by have := i.isLt; omega
          simp only [hq1, hq2, ↓reduceDIte]
        · simp only [Fin.castSucc, Fin.val_castAdd, hj0, ↓reduceDIte]
          by_cases hji : j.val < i.val
          · simp only [hji, ↓reduceDIte]
          · by_cases hje : j.val = i.val
            · simp only [hje, ↓reduceDIte]
              have hi1 : i.val + 1 ≠ 0 := Nat.add_one_ne_zero i.val
              simp only [hi0, hi1, ↓reduceDIte]
            · simp only [hji, hje, ↓reduceDIte]
              have hj1 : j.val + 1 ≠ 0 := Nat.add_one_ne_zero j.val
              simp only [hj1, ↓reduceDIte]
      have hmul :
          (sign i.castSucc.val * mulMono (t.1 ⟨i.castSucc.val, by omega⟩) (t.1 ⟨i.castSucc.val + 1, by omega⟩)) *
            mulMono ((faceTuple i.castSucc t).1 ⟨q + 1, Nat.lt_succ_self (q + 1)⟩) ((faceTuple i.castSucc t).1 ⟨0, Nat.zero_lt_succ (q + 1)⟩) =
          mulMono (t.1 ⟨q + 2, Nat.lt_succ_self (q + 2)⟩) (t.1 ⟨0, Nat.zero_lt_succ (q + 2)⟩) *
            (sign i.val * mulMono ((faceLastTuple t).1 ⟨i.val, by omega⟩) ((faceLastTuple t).1 ⟨i.val + 1, by omega⟩)) := by
        have hfl_q1 : (faceTuple i.castSucc t).1 ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ = t.1 ⟨q + 2, Nat.lt_succ_self (q + 2)⟩ := by
          unfold faceTuple faceFun; simp only [Fin.castSucc, Fin.val_castAdd, show ¬ (q + 1 < i.val) by have := i.isLt; omega, show q + 1 ≠ i.val by have := i.isLt; omega, ↓reduceDIte]
        have hfl_0 : (faceTuple i.castSucc t).1 ⟨0, Nat.zero_lt_succ (q + 1)⟩ = t.1 ⟨0, Nat.zero_lt_succ (q + 2)⟩ := by
          unfold faceTuple faceFun; simp only [Fin.castSucc, Fin.val_castAdd, show 0 < i.val by omega, ↓reduceDIte]
        have hlt_i : (faceLastTuple t).1 ⟨i.val, by omega⟩ = t.1 ⟨i.val, by omega⟩ := by
          unfold faceLastTuple faceLastFun; simp only [hi0, ↓reduceDIte]
        have hlt_i1 : (faceLastTuple t).1 ⟨i.val + 1, by omega⟩ = t.1 ⟨i.val + 1, by omega⟩ := by
          unfold faceLastTuple faceLastFun; simp only [Nat.add_one_ne_zero, ↓reduceDIte]
        have hcs : sign i.castSucc.val = sign i.val := rfl
        have hti0 : t.1 ⟨i.castSucc.val, by omega⟩ = t.1 ⟨i.val, by omega⟩ := rfl
        have hti1 : t.1 ⟨i.castSucc.val + 1, by omega⟩ = t.1 ⟨i.val + 1, by omega⟩ := rfl
        rw [hfl_q1, hfl_0, hlt_i, hlt_i1, hcs, hti0, hti1, Rat.mul_comm]
      rw [hmul, hface]
  · dsimp only
    rw [leS, leD, chainSmul_smul, chainSmul_smul]
    have hface : faceLastTuple (faceTuple ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ t) = faceLastTuple (faceLastTuple t) := by
      apply Subtype.ext; funext j
      unfold faceLastTuple faceLastFun faceTuple faceFun
      by_cases hj0 : j.val = 0
      · simp only [hj0, Nat.lt_irrefl, Nat.zero_lt_succ, Nat.add_one_ne_zero, ↓reduceDIte]
        omega
      · simp only [hj0, ↓reduceDIte]
        have hjlt : j.val < q + 1 := j.isLt
        simp only [hjlt, ↓reduceDIte]
    have hmul :
        (sign (q + 1) * mulMono (t.1 ⟨q + 1, by omega⟩) (t.1 ⟨q + 2, Nat.lt_succ_self (q + 2)⟩)) *
          mulMono ((faceTuple ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ t).1 ⟨q + 1, Nat.lt_succ_self (q + 1)⟩)
            ((faceTuple ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ t).1 ⟨0, Nat.zero_lt_succ (q + 1)⟩) =
        mulMono (t.1 ⟨q + 2, Nat.lt_succ_self (q + 2)⟩) (t.1 ⟨0, Nat.zero_lt_succ (q + 2)⟩) *
          (sign (q + 1) * mulMono ((faceLastTuple t).1 ⟨q + 1, Nat.lt_succ_self (q + 1)⟩)
            ((faceLastTuple t).1 ⟨0, Nat.zero_lt_succ (q + 1)⟩)) := by
      have hfl_q1 : (faceTuple ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ t).1 ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ =
          t.1 ⟨q + 1, by omega⟩ + t.1 ⟨q + 2, Nat.lt_succ_self (q + 2)⟩ := by
        unfold faceTuple faceFun; simp only [Nat.lt_irrefl, ↓reduceDIte]
      have hfl_0 : (faceTuple ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ t).1 ⟨0, Nat.zero_lt_succ (q + 1)⟩ =
          t.1 ⟨0, Nat.zero_lt_succ (q + 2)⟩ := by
        unfold faceTuple faceFun; simp only [Nat.zero_lt_succ, ↓reduceDIte]
      have hlt_q1 : (faceLastTuple t).1 ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ = t.1 ⟨q + 1, by omega⟩ := by
        unfold faceLastTuple faceLastFun; simp only [Nat.add_one_ne_zero, ↓reduceDIte]
      have hlt_0 : (faceLastTuple t).1 ⟨0, Nat.zero_lt_succ (q + 1)⟩ =
          t.1 ⟨q + 2, Nat.lt_succ_self (q + 2)⟩ + t.1 ⟨0, Nat.zero_lt_succ (q + 2)⟩ := by
        unfold faceLastTuple faceLastFun; simp only [↓reduceDIte]
      rw [hfl_q1, hfl_0, hlt_q1, hlt_0]
      rw [Rat.mul_assoc (sign (q + 1)), ← mulMono_3 (t.1 ⟨q + 1, _⟩) (t.1 ⟨q + 2, _⟩) (t.1 ⟨0, _⟩),
        ← Rat.mul_assoc (mulMono (t.1 ⟨q + 2, _⟩) (t.1 ⟨0, _⟩)),
        Rat.mul_comm (mulMono (t.1 ⟨q + 2, _⟩) (t.1 ⟨0, _⟩)) (sign (q + 1)),
        Rat.mul_assoc (sign (q + 1))]
    rw [hmul, hface]
def sBar {q n : Nat} (c : Chain (q + 1) n) : Chain (q + 2) n :=
  linExt (fun t => chainSmul (sign (q + 1)) (delta (azT t))) c
theorem sBar_zero {q n : Nat} : sBar (chainZero : Chain (q + 1) n) = chainZero :=
  leZ _
theorem sBar_add {q n : Nat} (c1 c2 : Chain (q + 1) n) :
    sBar (chainAdd c1 c2) = chainAdd (sBar c1) (sBar c2) :=
  leA _ c1 c2
theorem sBar_sub {q n : Nat} (c1 c2 : Chain (q + 1) n) :
    sBar (chainSub c1 c2) = chainSub (sBar c1) (sBar c2) :=
  linExt_sub _ c1 c2
theorem sBar_smul {q n : Nat} (α : Rat) (c : Chain (q + 1) n) :
    sBar (chainSmul α c) = chainSmul α (sBar c) :=
  leS _ α c
theorem bPrime_sBar_zero {n : Nat} (c : Chain 1 n) (hc : bp c = chainZero) :
    bp (sBar c) = c := by
  have h1 : bp (sBar c) = chainSub c (linExt (fun t : Tuple 0 n => delta (azT t)) (bp c)) := by
    have hL : bp (sBar c) = linExt (fun t => bp (chainSmul (sign 1) (delta (azT t)))) c := by
      unfold bp sBar; exact leC _ _ c
    have hR : chainSub c (linExt (fun t : Tuple 0 n => delta (azT t)) (bp c)) =
        linExt (fun t => chainSub (delta t) (linExt (fun u : Tuple 0 n => delta (azT u)) (bpB t))) c := by
      have hcomp : linExt (fun t : Tuple 0 n => delta (azT t)) (bp c) =
          linExt (fun t => linExt (fun u : Tuple 0 n => delta (azT u)) (bpB t)) c := by
        unfold bp; exact leC _ _ c
      rw [hcomp]
      conv => lhs; arg 1; rw [← linExt_delta_id c]
      exact linExt_sub_fn _ _ c
    rw [hL, hR]
    apply congrFun (linExt_eq_of_basis _) c
    intro t
    unfold bp
    rw [leS, leD]
    unfold bpB
    change chainSmul (sign 1)
        (chainAdd
          (chainAdd chainZero
            (chainSmul (sign 0 * mulMono ((azT t).1 ⟨0, by omega⟩) ((azT t).1 ⟨1, by omega⟩))
              (delta (faceTuple ⟨0, by omega⟩ (azT t)))))
          (chainSmul (sign 1 * mulMono ((azT t).1 ⟨1, by omega⟩) ((azT t).1 ⟨2, by omega⟩))
            (delta (faceTuple ⟨1, by omega⟩ (azT t))))) =
      chainSub (delta t)
        (linExt (fun u : Tuple 0 n => delta (azT u))
          (chainAdd chainZero
            (chainSmul (sign 0 * mulMono (t.1 ⟨0, by omega⟩) (t.1 ⟨1, by omega⟩))
              (delta (faceTuple ⟨0, by omega⟩ t)))))
    rw [chainZero_add, chainZero_add, leS, leD, chainSmul_add, chainSmul_smul, chainSmul_smul]
    have hm1 : mulMono ((azT t).1 ⟨0, by omega⟩) ((azT t).1 ⟨1, by omega⟩) =
        mulMono (t.1 ⟨0, by omega⟩) (t.1 ⟨1, by omega⟩) := by
      unfold azT azF; rfl
    have hm2 : mulMono ((azT t).1 ⟨1, by omega⟩) ((azT t).1 ⟨2, by omega⟩) = 1 := by
      unfold azT azF; simp [mulMono_zero_right]
    have hf1 : faceTuple ⟨0, by omega⟩ (azT t) = azT (faceTuple ⟨0, by omega⟩ t) := by
      apply Subtype.ext; funext j
      unfold faceTuple faceFun azT azF
      by_cases hj : j.val = 0
      · simp only [hj, Nat.lt_irrefl, Nat.zero_lt_succ, ↓reduceDIte]; rfl
      · simp only [hj, show ¬ (j.val < 0) by omega, show ¬ (j.val < 1) by omega, ↓reduceDIte]
        have hj1 : j.val = 1 := by have := j.isLt; omega
        simp only [hj1, show ¬ (1 + 1 < 2) by omega, ↓reduceDIte]
    have hf2 : faceTuple ⟨1, by omega⟩ (azT t) = t := by
      apply Subtype.ext; funext j
      unfold faceTuple faceFun azT azF
      by_cases hj : j.val = 0
      · simp only [hj, Nat.zero_lt_succ, ↓reduceDIte]
        apply congrArg t.1; apply Fin.ext; exact hj.symm
      · have hj1 : j.val = 1 := by have := j.isLt; omega
        simp only [hj1, Nat.lt_irrefl, ↓reduceDIte, show (1 < 2) by omega, show ¬ (1 + 1 < 2) by omega, Nat.add_zero]
        apply congrArg t.1; apply Fin.ext; exact hj1.symm
    rw [hm1, hm2, hf1, hf2]
    have hs1 : sign 1 = -1 := rfl
    have hneg1 : (-1 : Rat) * -1 = 1 := by rw [Rat.neg_mul, Rat.one_mul, Rat.neg_neg]
    rw [sign_zero, hs1, Rat.one_mul, Rat.mul_one, hneg1, one_chainSmul]
    funext u; unfold chainAdd chainSub chainSmul
    rw [Rat.neg_mul, Rat.one_mul, Rat.neg_mul, Rat.add_comm, ← Rat.sub_eq_add_neg]
  rw [h1, hc, leZ, chainSub_zero]
theorem bPrime_sBar_succ {q n : Nat} (c : Chain (q + 2) n) :
    chainAdd (bp (sBar c)) (sBar (bp c)) = c := by
  have h1 : bp (sBar c) = linExt (fun t => bp (chainSmul (sign (q + 2)) (delta (azT t)))) c := by
    unfold bp sBar; exact leC _ _ c
  have h2 : sBar (bp c) = linExt (fun t => sBar (bpB t)) c := by
    unfold sBar bp; exact leC _ _ c
  rw [h1, h2, linExt_add_fn]
  have heq : linExt (fun t : Tuple (q + 2) n =>
      chainAdd (bp (chainSmul (sign (q + 2)) (delta (azT t)))) (sBar (bpB t))) =
      linExt delta := by
    apply linExt_eq_of_basis; intro t
    unfold bp
    rw [leS, leD]
    unfold bpB sBar
    rw [leSCF]
    conv => lhs; arg 1; arg 2; unfold sumChainFin
    rw [chainSmul_add, chainSmul_smul]
    have hlast :
        chainSmul (sign (q + 2) * (sign (q + 2) *
          mulMono ((azT t).1 ⟨q + 2, by omega⟩) ((azT t).1 ⟨q + 3, by omega⟩)))
          (delta (faceTuple ⟨q + 2, Nat.lt_succ_self (q + 2)⟩ (azT t))) = delta t := by
      have hm : mulMono ((azT t).1 ⟨q + 2, by omega⟩) ((azT t).1 ⟨q + 3, by omega⟩) = 1 := by
        unfold azT azF; simp [mulMono_zero_right]
      have hf : faceTuple ⟨q + 2, Nat.lt_succ_self (q + 2)⟩ (azT t) = t := by
        apply Subtype.ext; funext j
        unfold faceTuple faceFun azT azF
        by_cases hj : j.val < q + 2
        · simp only [hj, show j.val < q + 3 by omega, ↓reduceDIte]
        · have hj2 : j.val = q + 2 := by have := j.isLt; omega
          simp only [hj2, Nat.lt_irrefl, show q + 2 < q + 3 by omega, show ¬ (q + 2 + 1 < q + 3) by omega, ↓reduceDIte, Nat.add_zero]
          apply congrArg t.1; apply Fin.ext; exact hj2.symm
      rw [hm, Rat.mul_one, sign_mul_self, hf, one_chainSmul]
    rw [hlast]
    have hcancel :
        chainAdd
          (chainSmul (sign (q + 2)) (sumChainFin fun i : Fin (q + 2) =>
            chainSmul (sign i.castSucc.val *
                mulMono ((azT t).1 ⟨i.castSucc.val, by omega⟩) ((azT t).1 ⟨i.castSucc.val + 1, by omega⟩))
              (delta (faceTuple i.castSucc (azT t)))))
          (sumChainFin fun i : Fin (q + 2) =>
            linExt (fun u => chainSmul (sign (q + 1)) (delta (azT u)))
              (chainSmul (sign i.val * mulMono (t.1 ⟨i.val, by omega⟩) (t.1 ⟨i.val + 1, by omega⟩))
                (delta (faceTuple i t)))) = chainZero := by
      rw [← sumChainFin_smul, ← sumChainFin_add]
      apply sumChainFin_zero; intro i
      rw [leS, leD, chainSmul_smul, chainSmul_smul]
      have hm : mulMono ((azT t).1 ⟨i.castSucc.val, by omega⟩) ((azT t).1 ⟨i.castSucc.val + 1, by omega⟩) =
          mulMono (t.1 ⟨i.val, by omega⟩) (t.1 ⟨i.val + 1, by omega⟩) := by
        unfold azT azF
        have h1' : i.castSucc.val < q + 3 := by have := i.isLt; change i.val < q + 3; omega
        have h2' : i.castSucc.val + 1 < q + 3 := by have := i.isLt; change i.val + 1 < q + 3; omega
        simp only [h1', h2', ↓reduceDIte]; rfl
      have hf : faceTuple i.castSucc (azT t) = azT (faceTuple i t) := by
        apply Subtype.ext; funext j
        unfold faceTuple faceFun azT azF
        by_cases hji : j.val < i.val
        · have hj1 : j.val < q + 2 := by have := i.isLt; omega
          have hj2 : j.val < q + 3 := by omega
          simp only [Fin.castSucc, Fin.val_castAdd, hji, hj1, hj2, ↓reduceDIte]
        · by_cases hje : j.val = i.val
          · have hj1 : j.val < q + 2 := by have := i.isLt; omega
            simp only [Fin.castSucc, Fin.val_castAdd, hji, hj1, ↓reduceDIte]
            simp only [hje, show i.val < q + 3 by have := i.isLt; omega, show i.val + 1 < q + 3 by have := i.isLt; omega, ↓reduceDIte]
          · by_cases hj2 : j.val < q + 2
            · have hj3 : j.val + 1 < q + 3 := by omega
              simp only [Fin.castSucc, Fin.val_castAdd, hji, hje, hj2, hj3, ↓reduceDIte]
            · have hj3 : ¬ (j.val + 1 < q + 3) := by omega
              simp only [Fin.castSucc, Fin.val_castAdd, hji, hje, hj2, hj3, ↓reduceDIte]
      rw [hm, hf]
      have hcs : i.castSucc.val = i.val := rfl
      rw [hcs, sign_succ (q + 1)]
      funext u; unfold chainAdd chainSmul chainZero
      rw [Rat.neg_mul, ← Rat.add_mul, Rat.mul_comm (sign (q + 1)), Rat.add_comm (- _), Rat.add_neg_cancel, Rat.zero_mul]
    rw [chainAdd_comm (chainSmul (sign (q + 2)) _), chainAdd_assoc, hcancel, chainAdd_zero]
  rw [heq, linExt_delta_id]
theorem bPrime_sBar_of_cycle : ∀ {q n : Nat} (c : Chain (q + 1) n),
    bp c = chainZero → bp (sBar c) = c
  | 0, _, c, hc => bPrime_sBar_zero c hc
  | _ + 1, _, c, hc => by
    have h := bPrime_sBar_succ c
    rw [hc, sBar_zero, chainAdd_zero] at h
    exact h
theorem bPrime_bPrime {q n : Nat} (c : Chain (q + 2) n) :
    bp (bp c) = chainZero := by
  unfold bp
  rw [leC]
  have h : linExt (fun t : Tuple (q + 2) n => linExt bpB (bpB t)) =
      linExt (fun _ => chainZero) := by
    apply linExt_eq_of_basis; intro t
    unfold bpB
    rw [leSCF]
    funext u; unfold chainZero
    rw [scfA]
    have hsimp :
        (fun i : Fin (q + 2) =>
          linExt (fun t' : Tuple (q + 1) n => sumChainFin fun j : Fin (q + 1) =>
            chainSmul (sign j.val * mulMono (t'.1 ⟨j.val, by omega⟩) (t'.1 ⟨j.val + 1, by omega⟩))
              (delta (faceTuple j t')))
            (chainSmul (sign i.val * mulMono (t.1 ⟨i.val, by omega⟩) (t.1 ⟨i.val + 1, by omega⟩))
              (delta (faceTuple i t))) u) =
        (fun i : Fin (q + 2) =>
          srf fun j : Fin (q + 1) =>
            (sign i.val * mulMono (t.1 ⟨i.val, by omega⟩) (t.1 ⟨i.val + 1, by omega⟩)) *
            (sign j.val * mulMono ((faceTuple i t).1 ⟨j.val, by omega⟩) ((faceTuple i t).1 ⟨j.val + 1, by omega⟩)) *
            delta (faceTuple j (faceTuple i t)) u) := by
      funext i
      rw [leS, leD]; change _ * sumChainFin _ u = _; rw [scfA, ← srfS]
      apply srfE; intro j
      unfold chainSmul; rw [← Rat.mul_assoc]
    rw [hsimp]
    let f : Fin (q + 2) → Fin (q + 1) → Fin (q + 2) × Fin (q + 1) := fun i j =>
      if h : i.val ≤ j.val then
        (⟨j.val + 1, by have := j.isLt; omega⟩, ⟨i.val, by have := j.isLt; omega⟩)
      else
        (⟨j.val, by have := j.isLt; omega⟩, ⟨i.val - 1, by have := i.isLt; omega⟩)
    have hff : ∀ i j, f (f i j).1 (f i j).2 = (i, j) := by
      intro i j; unfold f
      by_cases h : i.val ≤ j.val
      · simp only [h, ↓reduceDIte]
        have h' : ¬ (j.val + 1 ≤ i.val) := by omega
        simp only [h', ↓reduceDIte]
        apply Prod.ext
        · apply Fin.ext; rfl
        · apply Fin.ext; rfl
      · simp only [h, ↓reduceDIte]
        have h' : j.val ≤ i.val - 1 := by omega
        simp only [h', ↓reduceDIte]
        apply Prod.ext
        · apply Fin.ext; dsimp; omega
        · apply Fin.ext; rfl
    let g : Fin (q + 2) → Fin (q + 1) → Rat := fun i j =>
      (sign i.val * mulMono (t.1 ⟨i.val, by omega⟩) (t.1 ⟨i.val + 1, by omega⟩)) *
      (sign j.val * mulMono ((faceTuple i t).1 ⟨j.val, by omega⟩) ((faceTuple i t).1 ⟨j.val + 1, by omega⟩)) *
      delta (faceTuple j (faceTuple i t)) u
    have hneg : ∀ i j, g (f i j).1 (f i j).2 = - g i j := by
      intro i j
      have hle : ∀ (a : Fin (q + 2)) (b : Fin (q + 1)) (hab : a.val ≤ b.val),
          g ⟨b.val + 1, by have := b.isLt; omega⟩ ⟨a.val, by have := b.isLt; omega⟩ = - g a b := by
        intro a b hab
        dsimp only [g]
        have hface :
            faceTuple ⟨a.val, by have := b.isLt; omega⟩ (faceTuple ⟨b.val + 1, by have := b.isLt; omega⟩ t) =
            faceTuple b (faceTuple a t) := by
          apply Subtype.ext; funext k
          unfold faceTuple faceFun
          by_cases hka : k.val < a.val
          · have h1 : k.val < b.val := by omega
            have h2 : k.val < b.val + 1 := by omega
            simp only [hka, h1, h2, ↓reduceDIte]
          · by_cases hkae : k.val = a.val
            · by_cases hab' : a.val = b.val
              · have hkb : ¬ (k.val < b.val) := by omega
                have hkb1 : k.val < b.val + 1 := by omega
                have hkb2 : ¬ (b.val + 1 < b.val + 1) := Nat.lt_irrefl _
                have hne : b.val + 1 ≠ b.val := by omega
                have hnl : ¬ (b.val + 1 < b.val) := by omega
                simp only [hka, hkb, ↓reduceDIte]
                simp only [hkae, hab', Nat.lt_irrefl, hkb2, hnl, hne, ↓reduceDIte]
                simp only [Nat.lt_succ_self, ↓reduceDIte]; omega
              · have hlt1 : k.val < b.val := by omega
                have hlt2 : a.val < b.val + 1 := by omega
                have hlt3 : a.val + 1 < b.val + 1 := by omega
                simp only [hka, hlt1, ↓reduceDIte]
                simp only [hkae, hlt2, hlt3, ↓reduceDIte]
            · by_cases hkb : k.val < b.val
              · have hlt : k.val + 1 < b.val + 1 := by omega
                simp only [hka, hkae, hkb, hlt, ↓reduceDIte]
              · by_cases hkbe : k.val = b.val
                · have h1 : ¬ (b.val + 1 < b.val + 1) := Nat.lt_irrefl _
                  have h2 : ¬ (b.val < a.val) := by omega
                  have h3 : b.val ≠ a.val := by omega
                  have h4 : ¬ (b.val + 1 < a.val) := by omega
                  have h5 : b.val + 1 ≠ a.val := by omega
                  simp only [hka, hkae, hkb, ↓reduceDIte]
                  simp only [hkbe, h1, h2, h3, h4, h5, ↓reduceDIte]
                · have h1 : ¬ (k.val + 1 < b.val + 1) := by omega
                  have h2 : k.val + 1 ≠ b.val + 1 := by omega
                  have h3 : ¬ (k.val + 1 < a.val) := by omega
                  have h4 : k.val + 1 ≠ a.val := by omega
                  simp only [hka, hkae, hkb, hkbe, h1, h2, h3, h4, ↓reduceDIte]
        have hsign : sign (b.val + 1) * sign a.val = - (sign a.val * sign b.val) := by
          rw [sign_succ, Rat.neg_mul, Rat.mul_comm (sign b.val)]
        have hmul :
            mulMono (t.1 ⟨b.val + 1, by omega⟩) (t.1 ⟨b.val + 2, by omega⟩) *
              mulMono ((faceTuple ⟨b.val + 1, by have := b.isLt; omega⟩ t).1 ⟨a.val, by omega⟩)
                ((faceTuple ⟨b.val + 1, by have := b.isLt; omega⟩ t).1 ⟨a.val + 1, by omega⟩) =
            mulMono (t.1 ⟨a.val, by omega⟩) (t.1 ⟨a.val + 1, by omega⟩) *
              mulMono ((faceTuple a t).1 ⟨b.val, by omega⟩) ((faceTuple a t).1 ⟨b.val + 1, by omega⟩) := by
          unfold faceTuple faceFun
          by_cases hab' : a.val = b.val
          · have h1 : ¬ (b.val + 1 < b.val + 1) := Nat.lt_irrefl _
            have h2 : b.val < b.val + 1 := Nat.lt_succ_self _
            have h3 : ¬ (b.val < b.val) := Nat.lt_irrefl _
            have h4 : ¬ (b.val + 1 < b.val) := by omega
            have h5 : b.val + 1 ≠ b.val := by omega
            simp only [hab', h1, h2, h3, h4, h5, ↓reduceDIte]
            exact mulMono_3 (t.1 ⟨b.val, _⟩) (t.1 ⟨b.val + 1, _⟩) (t.1 ⟨b.val + 2, _⟩)
          · have h1 : a.val < b.val + 1 := by omega
            have h2 : a.val + 1 < b.val + 1 := by omega
            have h3 : ¬ (b.val < a.val) := by omega
            have h4 : b.val ≠ a.val := by omega
            have h5 : ¬ (b.val + 1 < a.val) := by omega
            have h6 : b.val + 1 ≠ a.val := by omega
            simp only [h1, h2, h3, h4, h5, h6, ↓reduceDIte]
            rw [Rat.mul_comm]
        rw [hface]
        have hre : ∀ s1 s2 m1 m2 d : Rat,
            (s1 * m1) * (s2 * m2) * d = (s1 * s2) * (m1 * m2) * d := fun s1 s2 m1 m2 d => by
          congr 1; rw [Rat.mul_assoc s1 m1, ← Rat.mul_assoc m1 s2 m2, Rat.mul_comm m1 s2,
            Rat.mul_assoc s2 m1 m2, ← Rat.mul_assoc s1 s2]
        rw [hre (sign (b.val + 1)) (sign a.val), hre (sign a.val) (sign b.val), hsign, hmul, Rat.neg_mul, Rat.neg_mul]
      by_cases h : i.val ≤ j.val
      · unfold f; simp only [h, ↓reduceDIte]; exact hle i j h
      · have h' : (f i j).1.val ≤ (f i j).2.val := by unfold f; simp only [h, ↓reduceDIte]; omega
        have hback := hle (f i j).1 (f i j).2 h'
        have hpair : (⟨(f i j).2.val + 1, by have := (f i j).2.isLt; omega⟩,
            ⟨(f i j).1.val, by have := (f i j).2.isLt; omega⟩) = (i, j) := by
          have hf_le : ∀ (x : Fin (q + 2)) (y : Fin (q + 1)) (hxy : x.val ≤ y.val),
              f x y = (⟨y.val + 1, by have := y.isLt; omega⟩, ⟨x.val, by have := y.isLt; omega⟩) := by
            intro x y hxy; dsimp only [f]; simp only [hxy, ↓reduceDIte]
          rw [← hf_le (f i j).1 (f i j).2 h']; exact hff i j
        have h1' : (⟨(f i j).2.val + 1, by have := (f i j).2.isLt; omega⟩ : Fin (q + 2)) = i :=
          congrArg Prod.fst hpair
        have h2' : (⟨(f i j).1.val, by have := (f i j).2.isLt; omega⟩ : Fin (q + 1)) = j :=
          congrArg Prod.snd hpair
        rw [h1', h2'] at hback
        rw [hback, Rat.neg_neg]
    let S := srf fun i : Fin (q + 2) => srf fun j : Fin (q + 1) => g i j
    have hS : S = - S := by
      have hre := sumRatFin_reindex2 f f hff hff g
      have hneg_sum : (srf fun i : Fin (q + 2) => srf fun j : Fin (q + 1) => g (f i j).1 (f i j).2) =
          -1 * S := by
        rw [← srfS]
        apply srfE; intro i
        rw [← srfS]
        apply srfE; intro j
        rw [hneg i j, Rat.neg_mul, Rat.one_mul]
      calc S = srf fun i => srf fun j => g (f i j).1 (f i j).2 := hre.symm
        _ = -1 * S := hneg_sum
        _ = - S := by rw [Rat.neg_mul, Rat.one_mul]
    have h2 : (2 : Rat) * S = 0 := by
      have hadd : S + S = 0 := by
        conv => lhs; arg 2; rw [hS]
        exact Rat.add_neg_cancel S
      have h2eq : (2 : Rat) = 1 + 1 := Rat.natCast_add 1 1
      rw [h2eq, Rat.add_mul, Rat.one_mul, hadd]
    have h2ne : (2 : Rat) ≠ 0 := by decide
    have hmul := congrArg (fun x => (2 : Rat)⁻¹ * x) h2
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ h2ne, Rat.one_mul, Rat.mul_zero] at hmul
    exact hmul
  rw [h]
  funext u; unfold linExt chainZero
  exact foldl_add_eq_zero _ _ (fun _ _ => Rat.mul_zero _)
def aeF {q : Nat} (a0 aq1 : Nat) (f : Fin (q + 2) → Nat) : Fin (q + 2) → Nat :=
  fun j => (if j.val = 0 then a0 else 0) + f j + (if j.val = q + 1 then aq1 else 0)
theorem sumFin_addEndsFun {q : Nat} (a0 aq1 : Nat) (f : Fin (q + 2) → Nat) :
    sumFin (aeF a0 aq1 f) = a0 + sumFin f + aq1 := by
  have hadd : ∀ {m : Nat} (g1 g2 : Fin m → Nat), sumFin (fun j => g1 j + g2 j) = sumFin g1 + sumFin g2 := by
    intro m; induction m with
    | zero => intro _ _; rfl
    | succ m ih =>
      intro g1 g2
      change sumFin (fun j : Fin m => g1 j.castSucc + g2 j.castSucc) + (g1 ⟨m, Nat.lt_succ_self m⟩ + g2 ⟨m, Nat.lt_succ_self m⟩) =
        (sumFin (fun j : Fin m => g1 j.castSucc) + g1 ⟨m, Nat.lt_succ_self m⟩) +
        (sumFin (fun j : Fin m => g2 j.castSucc) + g2 ⟨m, Nat.lt_succ_self m⟩)
      rw [ih]; omega
  unfold aeF
  rw [hadd, hadd]
  have h1 : sumFin (fun j : Fin (q + 2) => if j.val = 0 then a0 else 0) = a0 := by
    rw [sumFin_succ_first]; simp only [↓reduceIte]
    have hrest : sumFin (fun i : Fin (q + 1) => if i.val + 1 = 0 then a0 else 0) = 0 := by
      conv => rhs; rw [← sumFin_zero_fn (q + 1)]
      apply sumFin_ext; intro i; simp
    rw [hrest, Nat.add_zero]
  have h2 : sumFin (fun j : Fin (q + 2) => if j.val = q + 1 then aq1 else 0) = aq1 := by
    change sumFin (fun j : Fin (q + 1) => if j.castSucc.val = q + 1 then aq1 else 0) +
      (if q + 1 = q + 1 then aq1 else 0) = aq1
    simp only [↓reduceIte]
    have hinit : sumFin (fun j : Fin (q + 1) => if j.castSucc.val = q + 1 then aq1 else 0) = 0 := by
      conv => rhs; rw [← sumFin_zero_fn (q + 1)]
      apply sumFin_ext; intro j
      have hne : j.castSucc.val ≠ q + 1 := by have := j.isLt; change j.val ≠ q + 1; omega
      simp only [hne, ↓reduceIte]
    rw [hinit, Nat.zero_add]
  rw [h1, h2]
def aeT {q m : Nat} (a0 aq1 : Nat) (t : Tuple (q + 1) m) : Tuple (q + 1) (a0 + m + aq1) :=
  ⟨aeF a0 aq1 t.1, by rw [sumFin_addEndsFun, t.2]⟩
def mulAe {q m : Nat} (a0 aq1 : Nat) (c : Chain (q + 1) m) : Chain (q + 1) (a0 + m + aq1) :=
  lew (fun t =>
    chainSmul (mulMono a0 (t.1 ⟨0, Nat.zero_lt_succ (q + 1)⟩) *
        mulMono (t.1 ⟨q + 1, Nat.lt_succ_self (q + 1)⟩) aq1)
      (delta (aeT a0 aq1 t))) c
theorem mulAe_zero {q m : Nat} (a0 aq1 : Nat) :
    mulAe a0 aq1 (chainZero : Chain (q + 1) m) = chainZero := lewZ _
theorem mulAe_add {q m : Nat} (a0 aq1 : Nat) (c1 c2 : Chain (q + 1) m) :
    mulAe a0 aq1 (chainAdd c1 c2) = chainAdd (mulAe a0 aq1 c1) (mulAe a0 aq1 c2) :=
  linExtW_add _ c1 c2
theorem mulAe_sub {q m : Nat} (a0 aq1 : Nat) (c1 c2 : Chain (q + 1) m) :
    mulAe a0 aq1 (chainSub c1 c2) = chainSub (mulAe a0 aq1 c1) (mulAe a0 aq1 c2) :=
  linExtW_sub _ c1 c2
theorem mulAe_smul {q m : Nat} (a0 aq1 : Nat) (α : Rat) (c : Chain (q + 1) m) :
    mulAe a0 aq1 (chainSmul α c) = chainSmul α (mulAe a0 aq1 c) :=
  lewS _ α c
theorem bPrime_mulAe {q m : Nat} (a0 aq1 : Nat) (c : Chain (q + 2) m) :
    bp (mulAe a0 aq1 c) = mulAe a0 aq1 (bp c) := by
  unfold bp mulAe
  rw [linExt_eq_linExtW, linExt_eq_linExtW, lewC, lewC]
  apply congrFun (linExtW_eq_of_basis _) c
  intro t
  rw [lewS, lewD]
  unfold bpB
  rw [linExtW_sumChainFin, ← sumChainFin_smul]
  apply sumChainFin_ext; intro i
  rw [lewS, lewD, chainSmul_smul, chainSmul_smul]
  have hface : faceTuple i (aeT a0 aq1 t) = aeT a0 aq1 (faceTuple i t) := by
    apply Subtype.ext; funext j
    unfold faceTuple faceFun aeT aeF
    by_cases hji : j.val < i.val
    · have hjq : j.val ≠ q + 1 := by have := i.isLt; omega
      have hjq2 : j.val ≠ q + 2 := by have := i.isLt; omega
      simp only [hji, hjq, hjq2, ↓reduceDIte, ↓reduceIte, Nat.add_zero]
    · by_cases hje : j.val = i.val
      · simp only [hji, ↓reduceDIte]; simp only [hje, ↓reduceDIte]
        have hi0_1 : i.val + 1 ≠ 0 := Nat.add_one_ne_zero i.val
        have hiq2 : i.val ≠ q + 2 := by have := i.isLt; omega
        simp only [hi0_1, hiq2, ↓reduceIte, Nat.zero_add, Nat.add_zero]
        by_cases hi0 : i.val = 0
        · have hiq : (0 : Nat) ≠ q + 1 := (Nat.add_one_ne_zero q).symm
          have hiq' : (0 : Nat) + 1 ≠ q + 2 := by omega
          simp only [hi0, hiq, hiq', ↓reduceIte, Nat.add_zero]; omega
        · by_cases hiq : i.val = q + 1
          · have hiq' : i.val + 1 = q + 2 := by omega
            simp only [hiq, ↓reduceIte]; omega
          · have hiq' : i.val + 1 ≠ q + 2 := by omega
            simp only [hi0, hiq, hiq', ↓reduceIte, Nat.zero_add, Nat.add_zero]
      · have hj0 : j.val ≠ 0 := by omega
        have hj1 : j.val + 1 ≠ 0 := Nat.add_one_ne_zero j.val
        simp only [hji, hje, hj0, hj1, ↓reduceDIte, ↓reduceIte, Nat.zero_add]
        by_cases hjq : j.val = q + 1
        · have hjq' : j.val + 1 = q + 2 := by omega
          simp only [hjq, ↓reduceIte]
        · have hjq' : j.val + 1 ≠ q + 2 := by omega
          simp only [hjq, hjq', ↓reduceIte]
  have hmul :
      (mulMono a0 (t.1 ⟨0, Nat.zero_lt_succ (q + 2)⟩) * mulMono (t.1 ⟨q + 2, Nat.lt_succ_self (q + 2)⟩) aq1) *
        (sign i.val * mulMono ((aeT a0 aq1 t).1 ⟨i.val, by omega⟩) ((aeT a0 aq1 t).1 ⟨i.val + 1, by omega⟩)) =
      (sign i.val * mulMono (t.1 ⟨i.val, by omega⟩) (t.1 ⟨i.val + 1, by omega⟩)) *
        (mulMono a0 ((faceTuple i t).1 ⟨0, Nat.zero_lt_succ (q + 1)⟩) *
          mulMono ((faceTuple i t).1 ⟨q + 1, Nat.lt_succ_self (q + 1)⟩) aq1) := by
    have hpull : ∀ s x y : Rat, x * (s * y) = s * (x * y) := fun s x y => by
      rw [← Rat.mul_assoc, Rat.mul_comm x s, Rat.mul_assoc]
    rw [hpull, Rat.mul_assoc (sign i.val)]
    congr 1
    by_cases hi0 : i.val = 0
    · have h1 : (aeT a0 aq1 t).1 ⟨i.val, by omega⟩ = a0 + t.1 ⟨0, by omega⟩ := by
        unfold aeT aeF; simp [hi0]
      have h2 : (aeT a0 aq1 t).1 ⟨i.val + 1, by omega⟩ = t.1 ⟨1, by omega⟩ := by
        unfold aeT aeF; simp [hi0]
      have h3 : (faceTuple i t).1 ⟨0, Nat.zero_lt_succ (q + 1)⟩ = t.1 ⟨0, by omega⟩ + t.1 ⟨1, by omega⟩ := by
        unfold faceTuple faceFun; simp [hi0]
      have h4 : (faceTuple i t).1 ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ = t.1 ⟨q + 2, Nat.lt_succ_self (q + 2)⟩ := by
        unfold faceTuple faceFun; simp [hi0]
      rw [h1, h2, h3, h4]
      have hti : t.1 ⟨i.val, by omega⟩ = t.1 ⟨0, by omega⟩ := by apply congrArg t.1; apply Fin.ext; exact hi0
      have hti1 : t.1 ⟨i.val + 1, by omega⟩ = t.1 ⟨1, by omega⟩ := by apply congrArg t.1; apply Fin.ext; dsimp; omega
      rw [hti, hti1]
      rw [Rat.mul_assoc (mulMono a0 (t.1 ⟨0, _⟩)), Rat.mul_comm (mulMono (t.1 ⟨q + 2, _⟩) aq1),
        ← Rat.mul_assoc (mulMono a0 (t.1 ⟨0, _⟩)),
        ← mulMono_3 a0 (t.1 ⟨0, _⟩) (t.1 ⟨1, _⟩),
        Rat.mul_assoc (mulMono (t.1 ⟨0, _⟩) (t.1 ⟨1, _⟩))]
    · by_cases hiq : i.val = q + 1
      · have h1 : (aeT a0 aq1 t).1 ⟨i.val, by omega⟩ = t.1 ⟨q + 1, by omega⟩ := by
          unfold aeT aeF; simp [hiq]
        have h2 : (aeT a0 aq1 t).1 ⟨i.val + 1, by omega⟩ = t.1 ⟨q + 2, by omega⟩ + aq1 := by
          unfold aeT aeF; simp [hiq]
        have h3 : (faceTuple i t).1 ⟨0, Nat.zero_lt_succ (q + 1)⟩ = t.1 ⟨0, by omega⟩ := by
          unfold faceTuple faceFun; simp [hiq]
        have h4 : (faceTuple i t).1 ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ = t.1 ⟨q + 1, by omega⟩ + t.1 ⟨q + 2, by omega⟩ := by
          unfold faceTuple faceFun; simp [hiq]
        rw [h1, h2, h3, h4]
        have hti : t.1 ⟨i.val, by omega⟩ = t.1 ⟨q + 1, by omega⟩ := by apply congrArg t.1; apply Fin.ext; exact hiq
        have hti1 : t.1 ⟨i.val + 1, by omega⟩ = t.1 ⟨q + 2, by omega⟩ := by apply congrArg t.1; apply Fin.ext; dsimp; omega
        rw [hti, hti1]
        rw [Rat.mul_assoc (mulMono a0 _), mulMono_3 (t.1 ⟨q + 1, _⟩) (t.1 ⟨q + 2, _⟩) aq1,
          ← Rat.mul_assoc (mulMono a0 _), Rat.mul_comm (mulMono a0 _),
          Rat.mul_assoc (mulMono (t.1 ⟨q + 1, _⟩) (t.1 ⟨q + 2, _⟩))]
      · have h1 : (aeT a0 aq1 t).1 ⟨i.val, by omega⟩ = t.1 ⟨i.val, by omega⟩ := by
          unfold aeT aeF; simp [hi0, show i.val ≠ q + 2 by omega]
        have h2 : (aeT a0 aq1 t).1 ⟨i.val + 1, by omega⟩ = t.1 ⟨i.val + 1, by omega⟩ := by
          unfold aeT aeF
          have hne : i.val + 1 ≠ q + 1 + 1 := by omega
          have hne0 : i.val + 1 ≠ 0 := Nat.add_one_ne_zero i.val
          simp only [hne, hne0, ↓reduceIte, Nat.zero_add, Nat.add_zero]
        have h3 : (faceTuple i t).1 ⟨0, Nat.zero_lt_succ (q + 1)⟩ = t.1 ⟨0, by omega⟩ := by
          unfold faceTuple faceFun; simp [show 0 < i.val by omega]
        have h4 : (faceTuple i t).1 ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ = t.1 ⟨q + 2, by omega⟩ := by
          unfold faceTuple faceFun
          simp only [show ¬ (q + 1 < i.val) by have := i.isLt; omega, show q + 1 ≠ i.val by omega, ↓reduceDIte]
        rw [h1, h2, h3, h4, Rat.mul_comm]
  rw [hmul, hface]
def seF {q : Nat} (f : Fin (q + 2) → Nat) : Fin (q + 2) → Nat :=
  fun j => if j.val = 0 ∨ j.val = q + 1 then 0 else f j
theorem sumFin_stripEndsFun {q : Nat} (f : Fin (q + 2) → Nat) :
    f ⟨0, Nat.zero_lt_succ (q + 1)⟩ + sumFin (seF f) + f ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ = sumFin f := by
  have h0 : seF f ⟨0, Nat.zero_lt_succ (q + 1)⟩ = 0 := by unfold seF; simp
  have hst : sumFin (seF f) = sumFin (fun i : Fin (q + 1) => seF f ⟨i.val + 1, by omega⟩) := by
    rw [sumFin_succ_first, h0, Nat.zero_add]
  have hf : sumFin f = f ⟨0, Nat.zero_lt_succ (q + 1)⟩ + sumFin (fun i : Fin (q + 1) => f ⟨i.val + 1, by omega⟩) :=
    sumFin_succ_first f
  rw [hst, hf]
  have hL : sumFin (fun i : Fin (q + 1) => seF f ⟨i.val + 1, by omega⟩) =
      sumFin (fun j : Fin q => seF f ⟨j.val + 1, by omega⟩) + seF f ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ := rfl
  have hR : sumFin (fun i : Fin (q + 1) => f ⟨i.val + 1, by omega⟩) =
      sumFin (fun j : Fin q => f ⟨j.val + 1, by omega⟩) + f ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ := rfl
  have hlast : seF f ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ = 0 := by unfold seF; simp
  have hmid : sumFin (fun j : Fin q => seF f ⟨j.val + 1, by omega⟩) =
      sumFin (fun j : Fin q => f ⟨j.val + 1, by omega⟩) := by
    apply sumFin_ext; intro j
    unfold seF
    have h1 : j.val + 1 ≠ 0 := Nat.add_one_ne_zero j.val
    have h2 : j.val ≠ q := by have := j.isLt; omega
    simp [h2]
  have hcomb : sumFin (fun i : Fin (q + 1) => seF f ⟨i.val + 1, by omega⟩) + f ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ =
      sumFin (fun i : Fin (q + 1) => f ⟨i.val + 1, by omega⟩) := by
    rw [hL, hR, hlast, hmid, Nat.add_zero]
  omega
def seT {q n : Nat} (t : Tuple (q + 1) n) :
    Tuple (q + 1) (sumFin (seF t.1)) :=
  ⟨seF t.1, rfl⟩
def cc {q m1 m2 : Nat} (h : m1 = m2) (c : Chain q m1) : Chain q m2 :=
  h ▸ c
theorem castChain_rfl {q m : Nat} (c : Chain q m) : cc rfl c = c := rfl
theorem castChain_tensorA {q m1 m2 : Nat} (h : m1 = m2) (c : Chain (q + 1) m1) :
    tA (cc h c) = cc h (tA c) := by
  subst h; rfl
theorem ccS {q m1 m2 : Nat} (h : m1 = m2) (α : Rat) (c : Chain q m1) :
    cc h (chainSmul α c) = chainSmul α (cc h c) := by
  subst h; rfl
theorem castChain_linExtW {q q' m1 m2 m3 : Nat} (h : m2 = m3)
    (f : Tuple q m1 → Chain q' m2) (c : Chain q m1) :
    cc h (lew f c) = lew (fun t => cc h (f t)) c := by
  subst h; rfl
theorem ccD {q m1 m2 : Nat} (h : m1 = m2) (t : Tuple q m1) :
    cc h (delta t) = delta ⟨t.1, by rw [t.2, h]⟩ := by
  subst h; rfl
theorem tensorA_mulAe_eq {q m n : Nat} (a0 aq1 : Nat) (h1 : a0 + m + aq1 = n) (h2 : (aq1 + a0) + m + 0 = n)
    (c : Chain (q + 1) m) :
    tA (cc h1 (mulAe a0 aq1 c)) =
    chainSmul (mulMono aq1 a0) (tA (cc h2 (mulAe (aq1 + a0) 0 c))) := by
  subst h1
  have hL : tA (mulAe a0 aq1 c) =
      lew (fun t : Tuple (q + 1) m =>
        chainSmul (mulMono a0 (t.1 ⟨0, Nat.zero_lt_succ (q + 1)⟩) *
            mulMono (t.1 ⟨q + 1, Nat.lt_succ_self (q + 1)⟩) aq1 *
            mulMono (t.1 ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ + aq1) (a0 + t.1 ⟨0, Nat.zero_lt_succ (q + 1)⟩))
          (delta (faceLastTuple (aeT a0 aq1 t)))) c := by
    unfold tA mulAe; rw [linExt_eq_linExtW, lewC]
    apply congrFun (linExtW_eq_of_basis _) c; intro t
    rw [lewS, lewD, chainSmul_smul]
    have h0 : (aeT a0 aq1 t).1 ⟨0, Nat.zero_lt_succ (q + 1)⟩ = a0 + t.1 ⟨0, Nat.zero_lt_succ (q + 1)⟩ := by
      unfold aeT aeF; simp
    have hq1 : (aeT a0 aq1 t).1 ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ = t.1 ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ + aq1 := by
      unfold aeT aeF; simp
    rw [h0, hq1]
  rw [castChain_rfl, hL, castChain_tensorA]
  have hR : tA (mulAe (aq1 + a0) 0 c) =
      lew (fun t : Tuple (q + 1) m =>
        chainSmul (mulMono (aq1 + a0) (t.1 ⟨0, Nat.zero_lt_succ (q + 1)⟩) *
            mulMono (t.1 ⟨q + 1, Nat.lt_succ_self (q + 1)⟩) (aq1 + a0 + t.1 ⟨0, Nat.zero_lt_succ (q + 1)⟩))
          (delta (faceLastTuple (aeT (aq1 + a0) 0 t)))) c := by
    unfold tA mulAe; rw [linExt_eq_linExtW, lewC]
    apply congrFun (linExtW_eq_of_basis _) c; intro t
    rw [lewS, lewD, chainSmul_smul]
    have h0 : (aeT (aq1 + a0) 0 t).1 ⟨0, Nat.zero_lt_succ (q + 1)⟩ = (aq1 + a0) + t.1 ⟨0, Nat.zero_lt_succ (q + 1)⟩ := by
      unfold aeT aeF; simp
    have hq1 : (aeT (aq1 + a0) 0 t).1 ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ = t.1 ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ := by
      unfold aeT aeF; simp
    rw [h0, hq1, mulMono_zero_right, Rat.mul_one]
  rw [hR, castChain_linExtW]
  have hsmul_linExtW : ∀ (α : Rat) (f : Tuple (q + 1) m → Chain q (a0 + m + aq1)),
      chainSmul α (lew f c) = lew (fun t => chainSmul α (f t)) c := by
    intro α f; funext v; unfold lew chainSmul
    rw [← foldl_add_smul_left]; apply foldl_add_ext; intro t _
    rw [← Rat.mul_assoc, Rat.mul_comm α (c t), Rat.mul_assoc]
  rw [hsmul_linExtW]
  apply congrFun (linExtW_eq_of_basis _) c
  intro t
  rw [ccS, ccD, chainSmul_smul]
  have hfl : (⟨(faceLastTuple (aeT (aq1 + a0) 0 t)).1,
      by rw [(faceLastTuple (aeT (aq1 + a0) 0 t)).2, h2]⟩ : Tuple q (a0 + m + aq1)) =
      faceLastTuple (aeT a0 aq1 t) := by
    apply Subtype.ext; funext j
    unfold faceLastTuple faceLastFun aeT aeF
    by_cases hj : j.val = 0
    · simp only [hj, ↓reduceDIte, ↓reduceIte, Nat.add_zero]
      have hq : q + 1 ≠ 0 := Nat.add_one_ne_zero q
      have h0q : (0 : Nat) ≠ q + 1 := (Nat.add_one_ne_zero q).symm
      simp only [hq, h0q, ↓reduceIte, Nat.zero_add, Nat.add_zero]; omega
    · simp only [hj, ↓reduceDIte, ↓reduceIte, Nat.zero_add]
      have hjq : j.val ≠ q + 1 := by have := j.isLt; omega
      simp only [hjq, ↓reduceIte, Nat.add_zero]
  rw [hfl]
  congr 1
  let x := t.1 ⟨0, Nat.zero_lt_succ (q + 1)⟩
  let y := t.1 ⟨q + 1, Nat.lt_succ_self (q + 1)⟩
  change mulMono a0 x * mulMono y aq1 * mulMono (y + aq1) (a0 + x) =
    mulMono aq1 a0 * (mulMono (aq1 + a0) x * mulMono y (aq1 + a0 + x))
  unfold mulMono
  rcases (by omega : a0 % 2 = 0 ∨ a0 % 2 = 1) with ha0 | ha0 <;>
  rcases (by omega : x % 2 = 0 ∨ x % 2 = 1) with hx | hx <;>
  rcases (by omega : y % 2 = 0 ∨ y % 2 = 1) with hy | hy <;>
  rcases (by omega : aq1 % 2 = 0 ∨ aq1 % 2 = 1) with haq | haq <;>
    simp [ha0, hx, hy, haq, Nat.add_mod]
theorem rat_sub_zero (x : Rat) : x - 0 = x := by
  rw [Rat.sub_eq_add_neg]; exact Rat.add_zero x
theorem rat_zero_sub (x : Rat) : 0 - x = -x := by
  rw [Rat.sub_eq_add_neg, Rat.zero_add]
theorem bPrime_zero {q n : Nat} : bp (chainZero : Chain (q + 1) n) = chainZero := by
  unfold bp; exact leZ _
theorem bPrime_add {q n : Nat} (c1 c2 : Chain (q + 1) n) :
    bp (chainAdd c1 c2) = chainAdd (bp c1) (bp c2) := by
  unfold bp; exact leA _ c1 c2
theorem bPrime_smul {q n : Nat} (α : Rat) (c : Chain (q + 1) n) :
    bp (chainSmul α c) = chainSmul α (bp c) := by
  unfold bp; exact leS _ α c
theorem bPrime_sumChainFin {q n k : Nat} (g : Fin k → Chain (q + 1) n) :
    bp (sumChainFin g) = sumChainFin (fun i => bp (g i)) := by
  unfold bp; exact leSCF _ g
theorem sumRatFin_swap {m k : Nat} (f : Fin m → Fin k → Rat) :
    srf (fun i : Fin m => srf (fun j : Fin k => f i j)) =
    srf (fun j : Fin k => srf (fun i : Fin m => f i j)) := by
  induction m with
  | zero =>
    symm; exact srfZ _ (fun _ => rfl)
  | succ m ih =>
    change srf (fun i : Fin m => srf (fun j : Fin k => f i.castSucc j)) +
      srf (fun j : Fin k => f ⟨m, Nat.lt_succ_self m⟩ j) = _
    rw [ih (fun i j => f i.castSucc j), ← srfA]
    rfl
def aFB : ∀ {m : Nat}, (Fin m → Bool) → Bool
  | 0, _ => true
  | _ + 1, g => aFB (fun i => g i.castSucc) && g ⟨_, Nat.lt_succ_self _⟩
theorem allFinBool_eq_true_iff : ∀ {m : Nat} (g : Fin m → Bool),
    aFB g = true ↔ ∀ i : Fin m, g i = true
  | 0, _ => ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | m + 1, g => by
    constructor
    · intro h i
      unfold aFB at h
      rw [Bool.and_eq_true] at h
      by_cases hi : i.val < m
      · exact (allFinBool_eq_true_iff (fun j : Fin m => g j.castSucc)).mp h.1 ⟨i.val, hi⟩
      · have heq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
        rw [heq]; exact h.2
    · intro h
      unfold aFB
      rw [Bool.and_eq_true]
      exact ⟨(allFinBool_eq_true_iff _).mpr (fun j => h j.castSucc), h ⟨m, Nat.lt_succ_self m⟩⟩
def aOM {q : Nat} (f : Fin (q + 2) → Nat) : Bool :=
  aFB (fun i : Fin q => decide (f ⟨i.val + 1, by omega⟩ % 2 = 1))
def aOT {q : Nat} (f : Fin (q + 3) → Nat) : Bool :=
  aFB (fun i : Fin q => decide (f ⟨i.val + 2, by omega⟩ % 2 = 1))
theorem allOddMid_iff {q : Nat} (f : Fin (q + 2) → Nat) :
    aOM f = true ↔ ∀ i : Fin q, f ⟨i.val + 1, by omega⟩ % 2 = 1 := by
  unfold aOM
  rw [allFinBool_eq_true_iff]
  constructor
  · intro h i; exact of_decide_eq_true (h i)
  · intro h i; exact decide_eq_true (h i)
theorem allOddTail_iff {q : Nat} (f : Fin (q + 3) → Nat) :
    aOT f = true ↔ ∀ i : Fin q, f ⟨i.val + 2, by omega⟩ % 2 = 1 := by
  unfold aOT
  rw [allFinBool_eq_true_iff]
  constructor
  · intro h i; exact of_decide_eq_true (h i)
  · intro h i; exact decide_eq_true (h i)
theorem allOddMid_succ_iff {q : Nat} (f : Fin (q + 3) → Nat) :
    aOM f = true ↔ (f ⟨1, by omega⟩ % 2 = 1 ∧ aOT f = true) := by
  rw [allOddMid_iff, allOddTail_iff]
  constructor
  · intro h
    exact ⟨h ⟨0, Nat.zero_lt_succ q⟩, fun i => h ⟨i.val + 1, by omega⟩⟩
  · intro ⟨h1, htail⟩ i
    by_cases hi : i.val = 0
    · have : (⟨i.val + 1, by omega⟩ : Fin (q + 3)) = ⟨1, by omega⟩ := Fin.ext (by dsimp; try omega)
      rw [this]; exact h1
    · have : (⟨i.val + 1, by omega⟩ : Fin (q + 3)) = ⟨(i.val - 1) + 2, by omega⟩ := Fin.ext (by dsimp; try omega)
      rw [this]; exact htail ⟨i.val - 1, by have := i.isLt; omega⟩
abbrev PChain := (Nat → Rat) × (Nat → Rat)
def pZero : PChain := (fun _ => 0, fun _ => 0)
def pAdd (p1 p2 : PChain) : PChain := (fun a => p1.1 a + p2.1 a, fun a => p1.2 a + p2.2 a)
def pSmul (α : Rat) (p : PChain) : PChain := (fun a => α * p.1 a, fun a => α * p.2 a)
def dP : Nat → Nat → PChain → PChain
  | 0, _, _ => pZero
  | q + 1, n, p =>
    (fun a =>
      if a + q ≤ n then
        (if a ≥ 1 then mulMono 1 (a - 1) * p.1 (a - 1) else 0) +
        (if a + q + 1 ≤ n then sign (q + 1) * mulMono 1 (n - q - 1 - a) * p.1 a else 0) +
        (if a ≥ 2 then sign q * p.2 (a - 2) else 0) -
        (if a + q + 2 ≤ n then sign q * p.2 a else 0)
      else 0,
     fun a =>
      if q ≥ 1 ∧ a + q + 1 ≤ n then
        (if a ≥ 1 then mulMono 1 (a - 1) * p.2 (a - 1) else 0) +
        (if a + q + 2 ≤ n then sign q * mulMono 1 (n - q - 2 - a) * p.2 a else 0)
      else 0)
def pTB : ∀ {q n : Nat}, Tuple (q + 1) n → PChain
  | 0, _, t =>
    (fun a => if a = t.1 ⟨0, Nat.zero_lt_succ 1⟩ then 1 else 0,
     fun _ => 0)
  | q + 1, _, t =>
    (fun a => if aOM t.1 = true ∧ a = t.1 ⟨0, Nat.zero_lt_succ (q + 2)⟩ then 1 else 0,
     fun a =>
       if aOT t.1 = true ∧
          t.1 ⟨0, Nat.zero_lt_succ (q + 2)⟩ ≤ a ∧
          a + 2 ≤ t.1 ⟨0, Nat.zero_lt_succ (q + 2)⟩ + t.1 ⟨1, by omega⟩ ∧
          (t.1 ⟨0, Nat.zero_lt_succ (q + 2)⟩ + t.1 ⟨1, by omega⟩ - a) % 2 = 0 then
         sign q * mulMono (t.1 ⟨0, Nat.zero_lt_succ (q + 2)⟩) (t.1 ⟨1, by omega⟩)
       else 0)
def pT {q n : Nat} (c : Chain (q + 1) n) : PChain :=
  (fun a => (allTuples (q + 1) n).foldl (fun acc t => acc + c t * (pTB t).1 a) 0,
   fun a => (allTuples (q + 1) n).foldl (fun acc t => acc + c t * (pTB t).2 a) 0)
theorem phiTilde_delta {q n : Nat} (t : Tuple (q + 1) n) :
    pT (delta t) = pTB t := by
  apply Prod.ext
  · funext a; unfold pT delta
    exact foldl_add_single (allTuples (q + 1) n) (allTuples_nodup (q + 1) n) t (allTuples_mem t) _
  · funext a; unfold pT delta
    exact foldl_add_single (allTuples (q + 1) n) (allTuples_nodup (q + 1) n) t (allTuples_mem t) _
theorem phiTilde_zero {q n : Nat} : pT (chainZero : Chain (q + 1) n) = pZero := by
  apply Prod.ext
  · funext a; unfold pT pZero chainZero
    exact foldl_add_eq_zero _ _ (fun _ _ => Rat.zero_mul _)
  · funext a; unfold pT pZero chainZero
    exact foldl_add_eq_zero _ _ (fun _ _ => Rat.zero_mul _)
theorem phiTilde_add {q n : Nat} (c1 c2 : Chain (q + 1) n) :
    pT (chainAdd c1 c2) = pAdd (pT c1) (pT c2) := by
  apply Prod.ext
  · funext a; unfold pT pAdd chainAdd; dsimp only
    rw [← foldl_add_distrib]; apply foldl_add_ext; intro t _; exact Rat.add_mul _ _ _
  · funext a; unfold pT pAdd chainAdd; dsimp only
    rw [← foldl_add_distrib]; apply foldl_add_ext; intro t _; exact Rat.add_mul _ _ _
theorem phiTilde_smul {q n : Nat} (α : Rat) (c : Chain (q + 1) n) :
    pT (chainSmul α c) = pSmul α (pT c) := by
  apply Prod.ext
  · funext a; unfold pT pSmul chainSmul; dsimp only
    rw [← foldl_add_smul_left]; apply foldl_add_ext; intro t _; exact Rat.mul_assoc _ _ _
  · funext a; unfold pT pSmul chainSmul; dsimp only
    rw [← foldl_add_smul_left]; apply foldl_add_ext; intro t _; exact Rat.mul_assoc _ _ _
theorem dP_zero (q n : Nat) : dP q n pZero = pZero := by
  cases q with
  | zero => rfl
  | succ q =>
    apply Prod.ext
    · funext a; unfold dP pZero; dsimp only
      by_cases h0 : a + q ≤ n
      · simp only [h0, ↓reduceIte]
        have h1 : (if 1 ≤ a then mulMono 1 (a - 1) * (0 : Rat) else 0) = 0 := by
          by_cases h : 1 ≤ a <;> simp only [h, ↓reduceIte, Rat.mul_zero]
        have h2 : (if a + q + 1 ≤ n then sign (q + 1) * mulMono 1 (n - q - 1 - a) * (0 : Rat) else 0) = 0 := by
          by_cases h : a + q + 1 ≤ n <;> simp only [h, ↓reduceIte, Rat.mul_zero]
        have h3 : (if 2 ≤ a then sign q * (0 : Rat) else 0) = 0 := by
          by_cases h : 2 ≤ a <;> simp only [h, ↓reduceIte, Rat.mul_zero]
        have h4 : (if a + q + 2 ≤ n then sign q * (0 : Rat) else 0) = 0 := by
          by_cases h : a + q + 2 ≤ n <;> simp only [h, ↓reduceIte, Rat.mul_zero]
        rw [h1, h2, h3, h4, Rat.add_zero, Rat.add_zero, rat_sub_zero]
      · simp only [h0, ↓reduceIte]
    · funext a; unfold dP pZero; dsimp only
      by_cases h0 : q ≥ 1 ∧ a + q + 1 ≤ n
      · simp only [h0, and_self, ↓reduceIte]
        have h1 : (if 1 ≤ a then mulMono 1 (a - 1) * (0 : Rat) else 0) = 0 := by
          by_cases h : 1 ≤ a <;> simp only [h, ↓reduceIte, Rat.mul_zero]
        have h2 : (if a + q + 2 ≤ n then sign q * mulMono 1 (n - q - 2 - a) * (0 : Rat) else 0) = 0 := by
          by_cases h : a + q + 2 ≤ n <;> simp only [h, ↓reduceIte, Rat.mul_zero]
        rw [h1, h2, Rat.add_zero]
      · simp only [h0, ↓reduceIte]
theorem dP_add (q n : Nat) (p1 p2 : PChain) :
    dP q n (pAdd p1 p2) = pAdd (dP q n p1) (dP q n p2) := by
  cases q with
  | zero =>
    apply Prod.ext
    · funext a; unfold dP pAdd pZero; exact (Rat.add_zero 0).symm
    · funext a; unfold dP pAdd pZero; exact (Rat.add_zero 0).symm
  | succ q =>
    apply Prod.ext
    · funext a; unfold dP pAdd; dsimp only
      by_cases h0 : a + q ≤ n
      · simp only [h0, ↓reduceIte]
        have h1 : (if 1 ≤ a then mulMono 1 (a - 1) * (p1.1 (a - 1) + p2.1 (a - 1)) else 0) =
            (if 1 ≤ a then mulMono 1 (a - 1) * p1.1 (a - 1) else 0) +
            (if 1 ≤ a then mulMono 1 (a - 1) * p2.1 (a - 1) else 0) := by
          by_cases h : 1 ≤ a <;> simp only [h, ↓reduceIte, Rat.mul_add, Rat.add_zero]
        have h2 : (if a + q + 1 ≤ n then sign (q + 1) * mulMono 1 (n - q - 1 - a) * (p1.1 a + p2.1 a) else 0) =
            (if a + q + 1 ≤ n then sign (q + 1) * mulMono 1 (n - q - 1 - a) * p1.1 a else 0) +
            (if a + q + 1 ≤ n then sign (q + 1) * mulMono 1 (n - q - 1 - a) * p2.1 a else 0) := by
          by_cases h : a + q + 1 ≤ n <;> simp only [h, ↓reduceIte, Rat.mul_add, Rat.add_zero]
        have h3 : (if 2 ≤ a then sign q * (p1.2 (a - 2) + p2.2 (a - 2)) else 0) =
            (if 2 ≤ a then sign q * p1.2 (a - 2) else 0) +
            (if 2 ≤ a then sign q * p2.2 (a - 2) else 0) := by
          by_cases h : 2 ≤ a <;> simp only [h, ↓reduceIte, Rat.mul_add, Rat.add_zero]
        have h4 : (if a + q + 2 ≤ n then sign q * (p1.2 a + p2.2 a) else 0) =
            (if a + q + 2 ≤ n then sign q * p1.2 a else 0) +
            (if a + q + 2 ≤ n then sign q * p2.2 a else 0) := by
          by_cases h : a + q + 2 ≤ n <;> simp only [h, ↓reduceIte, Rat.mul_add, Rat.add_zero]
        rw [h1, h2, h3, h4]
        have hre : ∀ x1 y1 x2 y2 x3 y3 x4 y4 : Rat,
            (x1 + y1) + (x2 + y2) + (x3 + y3) - (x4 + y4) = (x1 + x2 + x3 - x4) + (y1 + y2 + y3 - y4) := by
          intro x1 y1 x2 y2 x3 y3 x4 y4
          have ha : ∀ a b c d : Rat, (a + b) + (c + d) = (a + c) + (b + d) := fun a b c d => by
            rw [Rat.add_assoc, ← Rat.add_assoc b c d, Rat.add_comm b c, Rat.add_assoc c b d, ← Rat.add_assoc]
          rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add,
            ha x1 y1 x2 y2, ha (x1 + x2) (y1 + y2) x3 y3, ha (x1 + x2 + x3) (y1 + y2 + y3) (-x4) (-y4)]
        exact hre _ _ _ _ _ _ _ _
      · simp only [h0, ↓reduceIte, Rat.add_zero]
    · funext a; unfold dP pAdd; dsimp only
      by_cases h0 : q ≥ 1 ∧ a + q + 1 ≤ n
      · simp only [h0, and_self, ↓reduceIte]
        have h1 : (if 1 ≤ a then mulMono 1 (a - 1) * (p1.2 (a - 1) + p2.2 (a - 1)) else 0) =
            (if 1 ≤ a then mulMono 1 (a - 1) * p1.2 (a - 1) else 0) +
            (if 1 ≤ a then mulMono 1 (a - 1) * p2.2 (a - 1) else 0) := by
          by_cases h : 1 ≤ a <;> simp only [h, ↓reduceIte, Rat.mul_add, Rat.add_zero]
        have h2 : (if a + q + 2 ≤ n then sign q * mulMono 1 (n - q - 2 - a) * (p1.2 a + p2.2 a) else 0) =
            (if a + q + 2 ≤ n then sign q * mulMono 1 (n - q - 2 - a) * p1.2 a else 0) +
            (if a + q + 2 ≤ n then sign q * mulMono 1 (n - q - 2 - a) * p2.2 a else 0) := by
          by_cases h : a + q + 2 ≤ n <;> simp only [h, ↓reduceIte, Rat.mul_add, Rat.add_zero]
        rw [h1, h2]
        have ha : ∀ a b c d : Rat, (a + b) + (c + d) = (a + c) + (b + d) := fun a b c d => by
          rw [Rat.add_assoc, ← Rat.add_assoc b c d, Rat.add_comm b c, Rat.add_assoc c b d, ← Rat.add_assoc]
        exact ha _ _ _ _
      · simp only [h0, ↓reduceIte, Rat.add_zero]
theorem dP_smul (q n : Nat) (α : Rat) (p : PChain) :
    dP q n (pSmul α p) = pSmul α (dP q n p) := by
  cases q with
  | zero =>
    apply Prod.ext
    · funext a; unfold dP pSmul pZero; exact (Rat.mul_zero α).symm
    · funext a; unfold dP pSmul pZero; exact (Rat.mul_zero α).symm
  | succ q =>
    apply Prod.ext
    · funext a; unfold dP pSmul; dsimp only
      by_cases h0 : a + q ≤ n
      · simp only [h0, ↓reduceIte]
        have h1 : (if 1 ≤ a then mulMono 1 (a - 1) * (α * p.1 (a - 1)) else 0) =
            α * (if 1 ≤ a then mulMono 1 (a - 1) * p.1 (a - 1) else 0) := by
          by_cases h : 1 ≤ a
          · simp only [h, ↓reduceIte]; rw [← Rat.mul_assoc, Rat.mul_comm _ α, Rat.mul_assoc]
          · simp only [h, ↓reduceIte, Rat.mul_zero]
        have h2 : (if a + q + 1 ≤ n then sign (q + 1) * mulMono 1 (n - q - 1 - a) * (α * p.1 a) else 0) =
            α * (if a + q + 1 ≤ n then sign (q + 1) * mulMono 1 (n - q - 1 - a) * p.1 a else 0) := by
          by_cases h : a + q + 1 ≤ n
          · simp only [h, ↓reduceIte]; rw [← Rat.mul_assoc, Rat.mul_comm _ α, Rat.mul_assoc]
          · simp only [h, ↓reduceIte, Rat.mul_zero]
        have h3 : (if 2 ≤ a then sign q * (α * p.2 (a - 2)) else 0) =
            α * (if 2 ≤ a then sign q * p.2 (a - 2) else 0) := by
          by_cases h : 2 ≤ a
          · simp only [h, ↓reduceIte]; rw [← Rat.mul_assoc, Rat.mul_comm _ α, Rat.mul_assoc]
          · simp only [h, ↓reduceIte, Rat.mul_zero]
        have h4 : (if a + q + 2 ≤ n then sign q * (α * p.2 a) else 0) =
            α * (if a + q + 2 ≤ n then sign q * p.2 a else 0) := by
          by_cases h : a + q + 2 ≤ n
          · simp only [h, ↓reduceIte]; rw [← Rat.mul_assoc, Rat.mul_comm _ α, Rat.mul_assoc]
          · simp only [h, ↓reduceIte, Rat.mul_zero]
        rw [h1, h2, h3, h4, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, ← Rat.mul_neg, ← Rat.mul_add, ← Rat.mul_add, ← Rat.mul_add]
      · simp only [h0, ↓reduceIte, Rat.mul_zero]
    · funext a; unfold dP pSmul; dsimp only
      by_cases h0 : q ≥ 1 ∧ a + q + 1 ≤ n
      · simp only [h0, and_self, ↓reduceIte]
        have h1 : (if 1 ≤ a then mulMono 1 (a - 1) * (α * p.2 (a - 1)) else 0) =
            α * (if 1 ≤ a then mulMono 1 (a - 1) * p.2 (a - 1) else 0) := by
          by_cases h : 1 ≤ a
          · simp only [h, ↓reduceIte]; rw [← Rat.mul_assoc, Rat.mul_comm _ α, Rat.mul_assoc]
          · simp only [h, ↓reduceIte, Rat.mul_zero]
        have h2 : (if a + q + 2 ≤ n then sign q * mulMono 1 (n - q - 2 - a) * (α * p.2 a) else 0) =
            α * (if a + q + 2 ≤ n then sign q * mulMono 1 (n - q - 2 - a) * p.2 a else 0) := by
          by_cases h : a + q + 2 ≤ n
          · simp only [h, ↓reduceIte]; rw [← Rat.mul_assoc, Rat.mul_comm _ α, Rat.mul_assoc]
          · simp only [h, ↓reduceIte, Rat.mul_zero]
        rw [h1, h2, ← Rat.mul_add]
      · simp only [h0, ↓reduceIte, Rat.mul_zero]
theorem phiTilde_sumChainFin {q n : Nat} : ∀ {k : Nat} (g : Fin k → Chain (q + 1) n),
    (pT (sumChainFin g)).1 = (fun a => srf (fun i => (pT (g i)).1 a)) ∧
    (pT (sumChainFin g)).2 = (fun a => srf (fun i => (pT (g i)).2 a))
  | 0, _ => ⟨by funext a; exact congrFun (congrArg Prod.fst phiTilde_zero) a,
             by funext a; exact congrFun (congrArg Prod.snd phiTilde_zero) a⟩
  | _ + 1, g => by
    have ih := phiTilde_sumChainFin (fun i => g i.castSucc)
    have hadd := phiTilde_add (sumChainFin (fun i => g i.castSucc)) (g ⟨_, Nat.lt_succ_self _⟩)
    constructor
    · funext a
      have h1 := congrFun (congrArg Prod.fst hadd) a
      have h2 := congrFun ih.1 a
      change (pT (chainAdd _ _)).1 a = _
      rw [h1]; unfold pAdd; dsimp only; rw [h2]; rfl
    · funext a
      have h1 := congrFun (congrArg Prod.snd hadd) a
      have h2 := congrFun ih.2 a
      change (pT (chainAdd _ _)).2 a = _
      rw [h1]; unfold pAdd; dsimp only; rw [h2]; rfl
theorem sumFin_ge_of_allOdd {m : Nat} (f : Fin m → Nat) (h : ∀ i : Fin m, f i % 2 = 1) :
    sumFin f ≥ m := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have h1 := ih (fun i : Fin m => f i.castSucc) (fun i => h i.castSucc)
    have h2 : f ⟨m, Nat.lt_succ_self m⟩ ≥ 1 := by have := h ⟨m, Nat.lt_succ_self m⟩; omega
    change sumFin (fun i : Fin m => f i.castSucc) + f ⟨m, Nat.lt_succ_self m⟩ ≥ m + 1
    omega
theorem sumFin_parity_of_allOdd {m : Nat} (g : Fin m → Nat) (hg : ∀ i, g i % 2 = 1) :
    sumFin g % 2 = m % 2 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h1 := ih (fun i : Fin m => g i.castSucc) (fun i => hg i.castSucc)
    have h2 := hg ⟨m, Nat.lt_succ_self m⟩
    change (sumFin (fun i : Fin m => g i.castSucc) + g ⟨m, Nat.lt_succ_self m⟩) % 2 = (m + 1) % 2
    omega
theorem sumFin_parity_of_allOddMid {q n : Nat} (t : Tuple (q + 1) n) (h : aOM t.1 = true) :
    t.1 ⟨0, Nat.zero_lt_succ (q + 1)⟩ + q + t.1 ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ ≤ n ∧
    (n - q - t.1 ⟨0, Nat.zero_lt_succ (q + 1)⟩) % 2 = t.1 ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ % 2 := by
  have hst := sumFin_stripEndsFun t.1
  rw [t.2] at hst
  have hmid_eq : sumFin (seF t.1) = sumFin (fun i : Fin q => t.1 ⟨i.val + 1, by omega⟩) := by
    have h0 : seF t.1 ⟨0, Nat.zero_lt_succ (q + 1)⟩ = 0 := by unfold seF; simp
    rw [sumFin_succ_first, h0, Nat.zero_add]
    change sumFin (fun i : Fin q => seF t.1 ⟨i.val + 1, by omega⟩) +
      seF t.1 ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ = _
    have hlast : seF t.1 ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ = 0 := by unfold seF; simp
    rw [hlast, Nat.add_zero]
    apply sumFin_ext; intro i; unfold seF
    have h1 : i.val + 1 ≠ 0 := Nat.add_one_ne_zero i.val
    have h2 : i.val ≠ q := by have := i.isLt; omega
    simp [h2]
  have hall := (allOddMid_iff t.1).mp h
  have hge := sumFin_ge_of_allOdd (fun i : Fin q => t.1 ⟨i.val + 1, by omega⟩) hall
  have hp := sumFin_parity_of_allOdd (fun i : Fin q => t.1 ⟨i.val + 1, by omega⟩) hall
  rw [hmid_eq] at hst
  omega
theorem sumFin_parity_of_allOddTail {q n : Nat} (t : Tuple (q + 2) n) (h : aOT t.1 = true) :
    t.1 ⟨0, Nat.zero_lt_succ (q + 2)⟩ + t.1 ⟨1, by omega⟩ + q + t.1 ⟨q + 2, Nat.lt_succ_self (q + 2)⟩ ≤ n ∧
    (n - q - t.1 ⟨0, Nat.zero_lt_succ (q + 2)⟩ - t.1 ⟨1, by omega⟩) % 2 = t.1 ⟨q + 2, Nat.lt_succ_self (q + 2)⟩ % 2 := by
  have hst := sumFin_stripEndsFun t.1
  rw [t.2] at hst
  have hmid_eq : sumFin (seF t.1) =
      t.1 ⟨1, by omega⟩ + sumFin (fun i : Fin q => t.1 ⟨i.val + 2, by omega⟩) := by
    have h0 : seF t.1 ⟨0, Nat.zero_lt_succ (q + 2)⟩ = 0 := by unfold seF; simp
    rw [sumFin_succ_first, h0, Nat.zero_add, sumFin_succ_first]
    have h1 : seF t.1 ⟨1, by omega⟩ = t.1 ⟨1, by omega⟩ := by unfold seF; simp
    rw [h1]
    apply congrArg (t.1 ⟨1, by omega⟩ + ·)
    change sumFin (fun i : Fin q => seF t.1 ⟨i.val + 2, by omega⟩) +
      seF t.1 ⟨q + 2, Nat.lt_succ_self (q + 2)⟩ = _
    have hlast : seF t.1 ⟨q + 2, Nat.lt_succ_self (q + 2)⟩ = 0 := by unfold seF; simp
    rw [hlast, Nat.add_zero]
    apply sumFin_ext; intro i; unfold seF
    have ha : i.val + 2 ≠ 0 := by omega
    have hb : i.val + 2 ≠ q + 2 := by have := i.isLt; omega
    simp only [ha, hb, or_self, ↓reduceIte]
  have hall := (allOddTail_iff t.1).mp h
  have hge := sumFin_ge_of_allOdd (fun i : Fin q => t.1 ⟨i.val + 2, by omega⟩) hall
  have hp := sumFin_parity_of_allOdd (fun i : Fin q => t.1 ⟨i.val + 2, by omega⟩) hall
  rw [hmid_eq] at hst
  change t.1 ⟨0, Nat.zero_lt_succ (q + 2)⟩ + (t.1 ⟨1, by omega⟩ + sumFin (fun i : Fin q => t.1 ⟨i.val + 2, by omega⟩)) + t.1 ⟨q + 2, Nat.lt_succ_self (q + 2)⟩ = n at hst
  omega
def firstEvenFin : ∀ {m : Nat}, (Fin m → Nat) → Option (Fin m)
  | 0, _ => none
  | _ + 1, f =>
    match firstEvenFin (fun i => f i.castSucc) with
    | some k => some k.castSucc
    | none => if f ⟨_, Nat.lt_succ_self _⟩ % 2 = 0 then some ⟨_, Nat.lt_succ_self _⟩ else none
theorem firstEvenFin_none_iff : ∀ {m : Nat} (f : Fin m → Nat),
    firstEvenFin f = none ↔ ∀ i : Fin m, f i % 2 = 1
  | 0, _ => ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | m + 1, f => by
    unfold firstEvenFin
    cases h : firstEvenFin (fun i : Fin m => f i.castSucc) with
    | some k =>
      simp only [reduceCtorEq, false_iff]
      intro hall
      have hnone := (firstEvenFin_none_iff (fun i : Fin m => f i.castSucc)).mpr (fun i => hall i.castSucc)
      rw [hnone] at h; cases h
    | none =>
      have ih := (firstEvenFin_none_iff (fun i : Fin m => f i.castSucc)).mp h
      by_cases hlast : f ⟨m, Nat.lt_succ_self m⟩ % 2 = 0
      · simp only [hlast, ↓reduceIte, reduceCtorEq, false_iff]
        intro hall; have := hall ⟨m, Nat.lt_succ_self m⟩; omega
      · simp only [hlast, ↓reduceIte, true_iff]
        intro i
        by_cases hi : i.val < m
        · exact ih ⟨i.val, hi⟩
        · have heq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
          rw [heq]; omega
theorem firstEvenFin_some_prop : ∀ {m : Nat} (f : Fin m → Nat) (k : Fin m),
    firstEvenFin f = some k → f k % 2 = 0 ∧ ∀ i : Fin m, i.val < k.val → f i % 2 = 1
  | 0, _, k, _ => Fin.elim0 k
  | m + 1, f, k, h => by
    unfold firstEvenFin at h
    cases h1 : firstEvenFin (fun i : Fin m => f i.castSucc) with
    | some k0 =>
      rw [h1] at h
      have hk : k = k0.castSucc := (Option.some.inj h).symm
      rw [hk]
      have ih := firstEvenFin_some_prop (fun i : Fin m => f i.castSucc) k0 h1
      refine ⟨ih.1, fun i hi => ?_⟩
      have hilt : i.val < m := by have := k0.isLt; change i.val < k0.val at hi; omega
      exact ih.2 ⟨i.val, hilt⟩ hi
    | none =>
      rw [h1] at h
      by_cases hlast : f ⟨m, Nat.lt_succ_self m⟩ % 2 = 0
      · simp only [hlast, ↓reduceIte] at h
        have hk : k = ⟨m, Nat.lt_succ_self m⟩ := (Option.some.inj h).symm
        rw [hk]
        have hall := (firstEvenFin_none_iff (fun i : Fin m => f i.castSucc)).mp h1
        exact ⟨hlast, fun i hi => hall ⟨i.val, hi⟩⟩
      · simp only [hlast, ↓reduceIte] at h; cases h
theorem phiTildeBasis_u_eq {q n : Nat} (t : Tuple (q + 1) n) (a : Nat) :
    (pTB t).1 a = if aOM t.1 = true ∧ a = t.1 ⟨0, Nat.zero_lt_succ (q + 1)⟩ then 1 else 0 := by
  cases q with
  | zero => unfold pTB aOM aFB; simp
  | succ q => rfl
theorem phiTilde_bPrime_basis_u {q n : Nat} (t : Tuple (q + 2) n) (a : Nat) :
    (dP (q + 1) n (pTB t)).1 a = (pT (bp (delta t))).1 a := by
  unfold bp; rw [leD]; unfold bpB
  have hsum := phiTilde_sumChainFin (fun i : Fin (q + 2) =>
    chainSmul (sign i.val * mulMono (t.1 ⟨i.val, by omega⟩) (t.1 ⟨i.val + 1, by omega⟩)) (delta (faceTuple i t)))
  rw [congrFun hsum.1 a]
  have hterm : ∀ i : Fin (q + 2),
      (pT (chainSmul (sign i.val * mulMono (t.1 ⟨i.val, by omega⟩) (t.1 ⟨i.val + 1, by omega⟩))
        (delta (faceTuple i t)))).1 a =
      sign i.val * mulMono (t.1 ⟨i.val, by omega⟩) (t.1 ⟨i.val + 1, by omega⟩) * (pTB (faceTuple i t)).1 a := by
    intro i; rw [phiTilde_smul, phiTilde_delta]; rfl
  rw [srfE hterm]
  by_cases htail : aOT t.1 = true
  · have htb := sumFin_parity_of_allOddTail t htail
    have hall_tail := (allOddTail_iff t.1).mp htail
    by_cases ha1 : t.1 ⟨1, by omega⟩ % 2 = 1
    · have hmid : aOM t.1 = true := (allOddMid_succ_iff t.1).mpr ⟨ha1, htail⟩
      have hmb := sumFin_parity_of_allOddMid t hmid
      have hne0 : (⟨0, Nat.zero_lt_succ (q + 1)⟩ : Fin (q + 2)) ≠ ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hrhs := sumRatFin_two ⟨0, Nat.zero_lt_succ (q + 1)⟩ ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ hne0
        (fun i : Fin (q + 2) => sign i.val * mulMono (t.1 ⟨i.val, by omega⟩) (t.1 ⟨i.val + 1, by omega⟩) *
          (pTB (faceTuple i t)).1 a)
        (fun i hi0 hiq1 => by
          have h1 : i.val ≥ 1 := by by_contra h; apply hi0; apply Fin.ext; dsimp; omega
          have h2 : i.val ≤ q := by by_contra h; apply hiq1; apply Fin.ext; have := i.isLt; dsimp; omega
          have ho1 : t.1 ⟨i.val, by omega⟩ % 2 = 1 := by
            have := (allOddMid_iff t.1).mp hmid ⟨i.val - 1, by omega⟩
            have heq : (⟨i.val - 1 + 1, by omega⟩ : Fin (q + 3)) = ⟨i.val, by omega⟩ := Fin.ext (by dsimp; try omega)
            rw [← heq]; exact this
          have ho2 : t.1 ⟨i.val + 1, by omega⟩ % 2 = 1 := (allOddMid_iff t.1).mp hmid ⟨i.val, by omega⟩
          rw [mulMono_eq_zero ho1 ho2, Rat.mul_zero, Rat.zero_mul])
      rw [hrhs]
      have hf0_odd : aOM (faceTuple ⟨0, Nat.zero_lt_succ (q + 1)⟩ t).1 = true := by
        rw [allOddMid_iff]; intro j
        unfold faceTuple faceFun; simp only [show ¬ (j.val + 1 < 0) by omega, show j.val + 1 ≠ 0 by omega, ↓reduceDIte]
        exact hall_tail j
      have hf0_0 : (faceTuple ⟨0, Nat.zero_lt_succ (q + 1)⟩ t).1 ⟨0, Nat.zero_lt_succ (q + 1)⟩ =
          t.1 ⟨0, Nat.zero_lt_succ (q + 2)⟩ + t.1 ⟨1, by omega⟩ := by
        unfold faceTuple faceFun; simp
      have hfq_odd : aOM (faceTuple ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ t).1 = true := by
        rw [allOddMid_iff]; intro j
        unfold faceTuple faceFun; simp only [show j.val + 1 < q + 1 by have := j.isLt; omega, ↓reduceDIte]
        exact (allOddMid_iff t.1).mp hmid ⟨j.val, by have := j.isLt; omega⟩
      have hfq_0 : (faceTuple ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ t).1 ⟨0, Nat.zero_lt_succ (q + 1)⟩ =
          t.1 ⟨0, Nat.zero_lt_succ (q + 2)⟩ := by
        unfold faceTuple faceFun; simp
      rw [phiTildeBasis_u_eq, phiTildeBasis_u_eq, hf0_odd, hf0_0, hfq_odd, hfq_0]
      simp only [true_and, sign_zero, Rat.one_mul]
      unfold dP pTB; dsimp only
      simp only [hmid, htail, true_and]
      let a0 := t.1 ⟨0, Nat.zero_lt_succ (q + 2)⟩
      let a1 := t.1 ⟨1, by omega⟩
      let aq := t.1 ⟨q + 2, Nat.lt_succ_self (q + 2)⟩
      have haq_odd : t.1 ⟨q + 1, by omega⟩ % 2 = 1 := (allOddMid_iff t.1).mp hmid ⟨q, Nat.lt_succ_self q⟩
      have hmul_q : mulMono (t.1 ⟨q + 1, by omega⟩) aq = mulMono 1 (n - q - 1 - a0) := by
        unfold mulMono
        have hp : (n - q - 1 - a0) % 2 = aq % 2 := by have := hmb.2; omega
        simp [haq_odd, hp]
      have hmul_0 : mulMono a0 a1 = mulMono 1 a0 := by
        unfold mulMono; dsimp only [a0, a1]
        have h1m : (1 : Nat) % 2 = 1 := rfl
        by_cases h0 : t.1 ⟨0, Nat.zero_lt_succ (q + 2)⟩ % 2 = 1
        · rw [if_pos ⟨h0, ha1⟩, if_pos ⟨h1m, h0⟩]
        · rw [if_neg (fun h => h0 h.1), if_neg (fun h => h0 h.2)]
      have hmb1 : a0 + q + 1 + aq ≤ n := by have := hmb.1; dsimp only [a0, aq]; omega
      have htb1 : a0 + a1 + q + aq ≤ n := by have := htb.1; dsimp only [a0, a1, aq]; omega
      have ha1_1' : a1 % 2 = 1 := ha1
      change (if a + q ≤ n then
          (if 1 ≤ a then mulMono 1 (a - 1) * (if a - 1 = a0 then 1 else 0) else 0) +
          (if a + q + 1 ≤ n then sign (q + 1) * mulMono 1 (n - q - 1 - a) * (if a = a0 then 1 else 0) else 0) +
          (if 2 ≤ a then sign q * (if a0 ≤ a - 2 ∧ a - 2 + 2 ≤ a0 + a1 ∧ (a0 + a1 - (a - 2)) % 2 = 0 then sign q * mulMono a0 a1 else 0) else 0) -
          (if a + q + 2 ≤ n then sign q * (if a0 ≤ a ∧ a + 2 ≤ a0 + a1 ∧ (a0 + a1 - a) % 2 = 0 then sign q * mulMono a0 a1 else 0) else 0)
        else 0) =
        mulMono a0 a1 * (if a = a0 + a1 then 1 else 0) + sign (q + 1) * mulMono (t.1 ⟨q + 1, by omega⟩) aq * (if a = a0 then 1 else 0)
      by_cases ha_eq0 : a = a0
      · subst ha_eq0
        have hle1 : a0 + q ≤ n := by omega
        have hle2 : a0 + q + 1 ≤ n := by omega
        have hne_sum : a0 ≠ a0 + a1 := by omega
        have h1 : (if 1 ≤ a0 then mulMono 1 (a0 - 1) * (if a0 - 1 = a0 then (1 : Rat) else 0) else 0) = 0 := by
          by_cases h : 1 ≤ a0
          · simp only [h, show a0 - 1 ≠ a0 by omega, ↓reduceIte, Rat.mul_zero]
          · simp only [h, ↓reduceIte]
        have h3 : (if 2 ≤ a0 then sign q * (if a0 ≤ a0 - 2 ∧ a0 - 2 + 2 ≤ a0 + a1 ∧ (a0 + a1 - (a0 - 2)) % 2 = 0 then sign q * mulMono a0 a1 else 0) else 0) = 0 := by
          by_cases h : 2 ≤ a0
          · simp only [h, show ¬ (a0 ≤ a0 - 2) by omega, false_and, ↓reduceIte, Rat.mul_zero]
          · simp only [h, ↓reduceIte]
        have h4 : (if a0 + q + 2 ≤ n then sign q * (if a0 ≤ a0 ∧ a0 + 2 ≤ a0 + a1 ∧ (a0 + a1 - a0) % 2 = 0 then sign q * mulMono a0 a1 else 0) else 0) = 0 := by
          have hpar : ¬ ((a0 + a1 - a0) % 2 = 0) := by omega
          by_cases h : a0 + q + 2 ≤ n <;> simp only [h, hpar, and_false, ↓reduceIte, Rat.mul_zero]
        simp only [hle1, hle2, hne_sum, ↓reduceIte, h1, h3, h4, Rat.zero_add, Rat.add_zero, rat_sub_zero, Rat.mul_zero, Rat.mul_one]
        rw [hmul_q]
      · by_cases ha_eq1 : a = a0 + a1
        · subst ha_eq1
          have hle1 : a0 + a1 + q ≤ n := by omega
          have hne0 : a0 + a1 ≠ a0 := by omega
          have h2 : (if a0 + a1 + q + 1 ≤ n then sign (q + 1) * mulMono 1 (n - q - 1 - (a0 + a1)) * (if a0 + a1 = a0 then (1 : Rat) else 0) else 0) = 0 := by
            by_cases h : a0 + a1 + q + 1 ≤ n <;> simp only [h, hne0, ↓reduceIte, Rat.mul_zero]
          have h4 : (if a0 + a1 + q + 2 ≤ n then sign q * (if a0 ≤ a0 + a1 ∧ a0 + a1 + 2 ≤ a0 + a1 ∧ (a0 + a1 - (a0 + a1)) % 2 = 0 then sign q * mulMono a0 a1 else 0) else 0) = 0 := by
            have hlt : ¬ (a0 + a1 + 2 ≤ a0 + a1) := by omega
            by_cases h : a0 + a1 + q + 2 ≤ n <;> simp only [h, hlt, false_and, and_false, ↓reduceIte, Rat.mul_zero]
          simp only [hle1, hne0, ↓reduceIte, h4, Rat.add_zero, rat_sub_zero, Rat.mul_zero, Rat.mul_one]
          by_cases ha1_1 : a1 = 1
          · have hge1 : 1 ≤ a0 + a1 := by omega
            have heq_sub : a0 + a1 - 1 = a0 := by omega
            have h3 : (if 2 ≤ a0 + a1 then sign q * (if a0 ≤ a0 + a1 - 2 ∧ a0 + a1 - 2 + 2 ≤ a0 + a1 ∧ (a0 + a1 - (a0 + a1 - 2)) % 2 = 0 then sign q * mulMono a0 a1 else 0) else 0) = 0 := by
              by_cases h : 2 ≤ a0 + a1
              · have hnl : ¬ (a0 ≤ a0 + a1 - 2) := by omega
                simp only [h, hnl, false_and, ↓reduceIte, Rat.mul_zero]
              · simp only [h, ↓reduceIte]
            have h0z : (if a0 + a1 + q + 1 ≤ n then (0 : Rat) else 0) = 0 := by by_cases h : a0 + a1 + q + 1 ≤ n <;> simp [h]
            simp only [hge1, heq_sub, ↓reduceIte, h3, h0z, Rat.mul_one, Rat.add_zero]
            exact hmul_0.symm
          · have hge2 : 2 ≤ a0 + a1 := by omega
            have hne_sub : a0 + a1 - 1 ≠ a0 := by omega
            have h1 : (if 1 ≤ a0 + a1 then mulMono 1 (a0 + a1 - 1) * (if a0 + a1 - 1 = a0 then (1 : Rat) else 0) else 0) = 0 := by
              by_cases h : 1 ≤ a0 + a1 <;> simp only [h, hne_sub, ↓reduceIte, Rat.mul_zero]
            have hcond : a0 ≤ a0 + a1 - 2 ∧ a0 + a1 - 2 + 2 ≤ a0 + a1 ∧ (a0 + a1 - (a0 + a1 - 2)) % 2 = 0 := by omega
            have h0z : (if a0 + a1 + q + 1 ≤ n then (0 : Rat) else 0) = 0 := by by_cases h : a0 + a1 + q + 1 ≤ n <;> simp [h]
            simp only [h1, h0z, hge2, hcond, and_self, ↓reduceIte, Rat.zero_add, Rat.add_zero, ← Rat.mul_assoc, sign_mul_self, Rat.one_mul]
        · simp only [ha_eq0, ha_eq1, ↓reduceIte, Rat.mul_zero, Rat.add_zero]
          by_cases hle1 : a + q ≤ n
          · simp only [hle1, ↓reduceIte]
            have h2 : (if a + q + 1 ≤ n then (0 : Rat) else 0) = 0 := by
              by_cases h : a + q + 1 ≤ n <;> simp [h]
            rw [h2, Rat.add_zero]
            by_cases ha_eq1' : a = a0 + 1
            · subst ha_eq1'
              have hge1 : 1 ≤ a0 + 1 := by omega
              have hsub1 : a0 + 1 - 1 = a0 := by omega
              have h3 : (if 2 ≤ a0 + 1 then sign q * (if a0 ≤ a0 + 1 - 2 ∧ a0 + 1 - 2 + 2 ≤ a0 + a1 ∧ (a0 + a1 - (a0 + 1 - 2)) % 2 = 0 then sign q * mulMono a0 a1 else 0) else 0) = 0 := by
                by_cases h : 2 ≤ a0 + 1
                · have hnl : ¬ (a0 ≤ a0 + 1 - 2) := by omega
                  simp only [h, hnl, false_and, ↓reduceIte, Rat.mul_zero]
                · simp only [h, ↓reduceIte]
              have hle4 : a0 + 1 + q + 2 ≤ n := by omega
              have hcond4 : a0 ≤ a0 + 1 ∧ a0 + 1 + 2 ≤ a0 + a1 ∧ (a0 + a1 - (a0 + 1)) % 2 = 0 := by omega
              simp only [hge1, hsub1, h3, hle4, hcond4, and_self, ↓reduceIte, Rat.mul_one, Rat.add_zero,
                ← Rat.mul_assoc, sign_mul_self, Rat.one_mul]
              rw [hmul_0, Rat.sub_self]
            · have h1 : (if 1 ≤ a then mulMono 1 (a - 1) * (if a - 1 = a0 then (1 : Rat) else 0) else 0) = 0 := by
                have hne : a - 1 ≠ a0 := by omega
                by_cases h : 1 ≤ a <;> simp only [h, hne, ↓reduceIte, Rat.mul_zero]
              rw [h1, Rat.zero_add]
              by_cases hwin : a0 + 3 ≤ a ∧ a + 2 ≤ a0 + a1 ∧ (a0 + a1 - a) % 2 = 0
              · have hge2 : 2 ≤ a := by omega
                have hc3 : a0 ≤ a - 2 ∧ a - 2 + 2 ≤ a0 + a1 ∧ (a0 + a1 - (a - 2)) % 2 = 0 := by omega
                have hle4 : a + q + 2 ≤ n := by omega
                have hc4 : a0 ≤ a ∧ a + 2 ≤ a0 + a1 ∧ (a0 + a1 - a) % 2 = 0 := by omega
                simp only [hge2, hc3, hle4, hc4, and_self, ↓reduceIte, Rat.sub_self]
              · have h3 : (if 2 ≤ a then sign q * (if a0 ≤ a - 2 ∧ a - 2 + 2 ≤ a0 + a1 ∧ (a0 + a1 - (a - 2)) % 2 = 0 then sign q * mulMono a0 a1 else 0) else 0) = 0 := by
                  by_cases h : 2 ≤ a
                  · have hnc : ¬ (a0 ≤ a - 2 ∧ a - 2 + 2 ≤ a0 + a1 ∧ (a0 + a1 - (a - 2)) % 2 = 0) := by omega
                    simp only [h, hnc, ↓reduceIte, Rat.mul_zero]
                  · simp only [h, ↓reduceIte]
                have h4 : (if a + q + 2 ≤ n then sign q * (if a0 ≤ a ∧ a + 2 ≤ a0 + a1 ∧ (a0 + a1 - a) % 2 = 0 then sign q * mulMono a0 a1 else 0) else 0) = 0 := by
                  by_cases h : a + q + 2 ≤ n
                  · have hnc : ¬ (a0 ≤ a ∧ a + 2 ≤ a0 + a1 ∧ (a0 + a1 - a) % 2 = 0) := by omega
                    simp only [h, hnc, ↓reduceIte, Rat.mul_zero]
                  · simp only [h, ↓reduceIte]
                rw [h3, h4, Rat.sub_self]
          · simp only [hle1, ↓reduceIte]
    ·
      have ha1_even : t.1 ⟨1, by omega⟩ % 2 = 0 := by omega
      have hmid_false : aOM t.1 = false := by
        by_contra h
        have ht : aOM t.1 = true := by cases h' : aOM t.1 <;> simp_all
        exact ha1 ((allOddMid_succ_iff t.1).mp ht).1
      have hne01 : (⟨0, Nat.zero_lt_succ (q + 1)⟩ : Fin (q + 2)) ≠ ⟨1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hrhs := sumRatFin_two ⟨0, Nat.zero_lt_succ (q + 1)⟩ ⟨1, by omega⟩ hne01
        (fun i : Fin (q + 2) => sign i.val * mulMono (t.1 ⟨i.val, by omega⟩) (t.1 ⟨i.val + 1, by omega⟩) *
          (pTB (faceTuple i t)).1 a)
        (fun i hi0 hi1 => by
          have hi2 : i.val ≥ 2 := by
            by_contra h
            have : i.val = 0 ∨ i.val = 1 := by omega
            rcases this with h0 | h1
            · exact hi0 (Fin.ext h0)
            · exact hi1 (Fin.ext h1)
          have hnf : aOM (faceTuple i t).1 = false := by
            by_contra h
            have ht : aOM (faceTuple i t).1 = true := by cases h' : aOM (faceTuple i t).1 <;> simp_all
            have h1 := (allOddMid_iff (faceTuple i t).1).mp ht ⟨0, by have := i.isLt; omega⟩
            unfold faceTuple faceFun at h1
            simp only [show 0 + 1 < i.val by omega, ↓reduceDIte] at h1
            have heq : (⟨0 + 1, by omega⟩ : Fin (q + 3)) = ⟨1, by omega⟩ := rfl
            rw [heq] at h1; omega
          rw [phiTildeBasis_u_eq, hnf]; simp [Rat.mul_zero])
      rw [hrhs]
      have hf0_odd : aOM (faceTuple ⟨0, Nat.zero_lt_succ (q + 1)⟩ t).1 = true := by
        rw [allOddMid_iff]; intro j
        unfold faceTuple faceFun; simp only [show ¬ (j.val + 1 < 0) by omega, show j.val + 1 ≠ 0 by omega, ↓reduceDIte]
        exact hall_tail j
      have hf0_0 : (faceTuple ⟨0, Nat.zero_lt_succ (q + 1)⟩ t).1 ⟨0, Nat.zero_lt_succ (q + 1)⟩ =
          t.1 ⟨0, Nat.zero_lt_succ (q + 2)⟩ + t.1 ⟨1, by omega⟩ := by
        unfold faceTuple faceFun; simp
      have hf1_odd : aOM (faceTuple ⟨1, by omega⟩ t).1 = true := by
        rw [allOddMid_iff]; intro j
        unfold faceTuple faceFun
        by_cases hj : j.val = 0
        · simp only [hj, show ¬ (0 + 1 < 1) by omega, ↓reduceDIte]
          have ho2 : t.1 ⟨2, by omega⟩ % 2 = 1 := hall_tail ⟨0, by have := j.isLt; omega⟩
          have hne_lt : ¬ (0 + 1 < 1) := by omega
          have heq1 : (⟨0 + 1, by omega⟩ : Fin (q + 3)) = ⟨1, by omega⟩ := rfl
          have heq2 : (⟨0 + 1 + 1, by omega⟩ : Fin (q + 3)) = ⟨2, by omega⟩ := rfl
          simp only [heq1, heq2]; omega
        · simp only [show ¬ (j.val + 1 < 1) by omega, show j.val + 1 ≠ 1 by omega, ↓reduceDIte]
          exact hall_tail ⟨j.val, by have := j.isLt; omega⟩
      have hf1_0 : (faceTuple ⟨1, by omega⟩ t).1 ⟨0, Nat.zero_lt_succ (q + 1)⟩ =
          t.1 ⟨0, Nat.zero_lt_succ (q + 2)⟩ := by
        unfold faceTuple faceFun; simp
      rw [phiTildeBasis_u_eq, phiTildeBasis_u_eq, hf0_odd, hf0_0, hf1_odd, hf1_0]
      simp only [true_and, sign_zero, Rat.one_mul]
      have hm0 : mulMono (t.1 ⟨0, Nat.zero_lt_succ (q + 2)⟩) (t.1 ⟨1, by omega⟩) = 1 :=
        mulMono_eq_one (by omega)
      have hm1 : mulMono (t.1 ⟨1, by omega⟩) (t.1 ⟨2, by omega⟩) = 1 :=
        mulMono_eq_one (by omega)
      have hs1 : sign 1 = -1 := rfl
      rw [hm0, hm1, hs1, Rat.one_mul, Rat.mul_one]
      unfold dP pTB; dsimp only
      simp only [hmid_false, htail, Bool.false_eq_true, false_and, ↓reduceIte, Rat.mul_zero,
        true_and, hm0, Rat.mul_one]
      let a0 := t.1 ⟨0, Nat.zero_lt_succ (q + 2)⟩
      let a1 := t.1 ⟨1, by omega⟩
      have htb1 : a0 + a1 + q ≤ n := by have := htb.1; dsimp only [a0, a1]; omega
      have ha1_ev' : a1 % 2 = 0 := ha1_even
      change (if a + q ≤ n then
          (if 1 ≤ a then (0 : Rat) else 0) +
          (if a + q + 1 ≤ n then (0 : Rat) else 0) +
          (if 2 ≤ a then sign q * (if a0 ≤ a - 2 ∧ a - 2 + 2 ≤ a0 + a1 ∧ (a0 + a1 - (a - 2)) % 2 = 0 then sign q else 0) else 0) -
          (if a + q + 2 ≤ n then sign q * (if a0 ≤ a ∧ a + 2 ≤ a0 + a1 ∧ (a0 + a1 - a) % 2 = 0 then sign q else 0) else 0)
        else 0) =
        (if a = a0 + a1 then (1 : Rat) else 0) + -1 * (if a = a0 then (1 : Rat) else 0)
      have h00 : (if 1 ≤ a then (0 : Rat) else 0) = 0 := by by_cases h : 1 ≤ a <;> simp [h]
      have h01 : (if a + q + 1 ≤ n then (0 : Rat) else 0) = 0 := by by_cases h : a + q + 1 ≤ n <;> simp [h]
      simp only [h00, h01, Rat.zero_add]
      by_cases ha1_0 : a1 = 0
      · have h3 : (if 2 ≤ a then sign q * (if a0 ≤ a - 2 ∧ a - 2 + 2 ≤ a0 + a1 ∧ (a0 + a1 - (a - 2)) % 2 = 0 then sign q else 0) else 0) = 0 := by
          have hnc : ¬ (a0 ≤ a - 2 ∧ a - 2 + 2 ≤ a0 + a1) := by omega
          by_cases h : 2 ≤ a
          · simp only [h, ↓reduceIte]
            have hnc2 : ¬ (a0 ≤ a - 2 ∧ a - 2 + 2 ≤ a0 + a1 ∧ (a0 + a1 - (a - 2)) % 2 = 0) := fun hc => hnc ⟨hc.1, hc.2.1⟩
            simp only [hnc2, ↓reduceIte, Rat.mul_zero]
          · simp only [h, ↓reduceIte]
        have h4 : (if a + q + 2 ≤ n then sign q * (if a0 ≤ a ∧ a + 2 ≤ a0 + a1 ∧ (a0 + a1 - a) % 2 = 0 then sign q else 0) else 0) = 0 := by
          have hnc : ¬ (a0 ≤ a ∧ a + 2 ≤ a0 + a1) := by omega
          by_cases h : a + q + 2 ≤ n
          · simp only [h, ↓reduceIte]
            have hnc2 : ¬ (a0 ≤ a ∧ a + 2 ≤ a0 + a1 ∧ (a0 + a1 - a) % 2 = 0) := fun hc => hnc ⟨hc.1, hc.2.1⟩
            simp only [hnc2, ↓reduceIte, Rat.mul_zero]
          · simp only [h, ↓reduceIte]
        have ha0_eq : a0 + a1 = a0 := by omega
        rw [ha0_eq] at h3 h4 ⊢
        have hr0 : (if a = a0 then (1 : Rat) else 0) + -1 * (if a = a0 then (1 : Rat) else 0) = 0 := by
          by_cases hae : a = a0
          · simp only [hae, ↓reduceIte, Rat.neg_mul, Rat.one_mul, Rat.add_neg_cancel]
          · simp only [hae, ↓reduceIte, Rat.mul_zero, Rat.add_zero]
        rw [hr0]
        by_cases hle : a + q ≤ n
        · rw [if_pos hle, h3, h4, Rat.sub_self]
        · simp only [hle, ↓reduceIte]
      · by_cases ha_eq0 : a = a0
        · subst ha_eq0
          have hle1 : a0 + q ≤ n := by omega
          have hle4 : a0 + q + 2 ≤ n := by omega
          have hne : a0 ≠ a0 + a1 := by omega
          have h3 : (if 2 ≤ a0 then sign q * (if a0 ≤ a0 - 2 ∧ a0 - 2 + 2 ≤ a0 + a1 ∧ (a0 + a1 - (a0 - 2)) % 2 = 0 then sign q else 0) else 0) = 0 := by
            by_cases h : 2 ≤ a0
            · have hnl : ¬ (a0 ≤ a0 - 2) := by omega
              simp only [h, hnl, false_and, ↓reduceIte, Rat.mul_zero]
            · simp only [h, ↓reduceIte]
          have hc4 : a0 ≤ a0 ∧ a0 + 2 ≤ a0 + a1 ∧ (a0 + a1 - a0) % 2 = 0 := by omega
          simp only [hle1, hle4, hne, h3, hc4, and_self, ↓reduceIte, sign_mul_self, rat_zero_sub, Rat.zero_add, Rat.mul_one]
        · by_cases ha_eq1 : a = a0 + a1
          · subst ha_eq1
            have hle1 : a0 + a1 + q ≤ n := by omega
            have hge2 : 2 ≤ a0 + a1 := by omega
            have hne : a0 + a1 ≠ a0 := by omega
            have hc3 : a0 ≤ a0 + a1 - 2 ∧ a0 + a1 - 2 + 2 ≤ a0 + a1 ∧ (a0 + a1 - (a0 + a1 - 2)) % 2 = 0 := by omega
            have h4 : (if a0 + a1 + q + 2 ≤ n then sign q * (if a0 ≤ a0 + a1 ∧ a0 + a1 + 2 ≤ a0 + a1 ∧ (a0 + a1 - (a0 + a1)) % 2 = 0 then sign q else 0) else 0) = 0 := by
              have hnl : ¬ (a0 + a1 + 2 ≤ a0 + a1) := by omega
              by_cases h : a0 + a1 + q + 2 ≤ n <;> simp only [h, hnl, false_and, and_false, ↓reduceIte, Rat.mul_zero]
            simp only [hle1, hge2, hne, hc3, h4, and_self, ↓reduceIte, sign_mul_self, rat_sub_zero, Rat.mul_zero, Rat.add_zero]
          · simp only [ha_eq0, ha_eq1, ↓reduceIte, Rat.mul_zero, Rat.add_zero]
            by_cases hle1 : a + q ≤ n
            · simp only [hle1, ↓reduceIte]
              by_cases hwin : a0 + 2 ≤ a ∧ a + 2 ≤ a0 + a1 ∧ (a0 + a1 - a) % 2 = 0
              · have hge2 : 2 ≤ a := by omega
                have hc3 : a0 ≤ a - 2 ∧ a - 2 + 2 ≤ a0 + a1 ∧ (a0 + a1 - (a - 2)) % 2 = 0 := by omega
                have hle4 : a + q + 2 ≤ n := by omega
                have hc4 : a0 ≤ a ∧ a + 2 ≤ a0 + a1 ∧ (a0 + a1 - a) % 2 = 0 := by omega
                simp only [hge2, hc3, hle4, hc4, and_self, ↓reduceIte, Rat.sub_self]
              · have h3 : (if 2 ≤ a then sign q * (if a0 ≤ a - 2 ∧ a - 2 + 2 ≤ a0 + a1 ∧ (a0 + a1 - (a - 2)) % 2 = 0 then sign q else 0) else 0) = 0 := by
                  by_cases h : 2 ≤ a
                  · have hnc : ¬ (a0 ≤ a - 2 ∧ a - 2 + 2 ≤ a0 + a1 ∧ (a0 + a1 - (a - 2)) % 2 = 0) := by omega
                    simp only [h, hnc, ↓reduceIte, Rat.mul_zero]
                  · simp only [h, ↓reduceIte]
                have h4 : (if a + q + 2 ≤ n then sign q * (if a0 ≤ a ∧ a + 2 ≤ a0 + a1 ∧ (a0 + a1 - a) % 2 = 0 then sign q else 0) else 0) = 0 := by
                  by_cases h : a + q + 2 ≤ n
                  · have hnc : ¬ (a0 ≤ a ∧ a + 2 ≤ a0 + a1 ∧ (a0 + a1 - a) % 2 = 0) := by omega
                    simp only [h, hnc, ↓reduceIte, Rat.mul_zero]
                  · simp only [h, ↓reduceIte]
                rw [h3, h4, Rat.sub_self]
            · simp only [hle1, ↓reduceIte]
  ·
    have htail_f : aOT t.1 = false := by cases h' : aOT t.1 <;> simp_all
    have hmid_f : aOM t.1 = false := by
      by_contra h
      have ht : aOM t.1 = true := by cases h' : aOM t.1 <;> simp_all
      exact htail ((allOddMid_succ_iff t.1).mp ht).2
    have hL0 : (dP (q + 1) n (pTB t)).1 a = 0 := by
      unfold dP pTB; dsimp only
      by_cases h0 : a + q ≤ n
      · simp only [h0, hmid_f, htail_f, Bool.false_eq_true, false_and, ↓reduceIte, Rat.mul_zero]
        have h00 : (if 1 ≤ a then (0 : Rat) else 0) = 0 := by by_cases h : 1 ≤ a <;> simp [h]
        have h01 : (if a + q + 1 ≤ n then (0 : Rat) else 0) = 0 := by by_cases h : a + q + 1 ≤ n <;> simp [h]
        have h02 : (if 2 ≤ a then (0 : Rat) else 0) = 0 := by by_cases h : 2 ≤ a <;> simp [h]
        have h03 : (if a + q + 2 ≤ n then (0 : Rat) else 0) = 0 := by by_cases h : a + q + 2 ≤ n <;> simp [h]
        rw [h00, h01, h02, h03, Rat.add_zero, Rat.add_zero, Rat.sub_self]
      · simp only [h0, ↓reduceIte]
    rw [hL0]; symm
    cases hk : firstEvenFin (fun j : Fin q => t.1 ⟨j.val + 2, by omega⟩) with
    | none =>
      exfalso; exact htail ((allOddTail_iff t.1).mpr ((firstEvenFin_none_iff _).mp hk))
    | some k0 =>
      have hkprop := firstEvenFin_some_prop (fun j : Fin q => t.1 ⟨j.val + 2, by omega⟩) k0 hk
      have hk0_ev : t.1 ⟨k0.val + 2, by omega⟩ % 2 = 0 := hkprop.1
      by_cases hall_other : (t.1 ⟨1, by omega⟩ % 2 = 1) ∧ (∀ j : Fin q, j ≠ k0 → t.1 ⟨j.val + 2, by omega⟩ % 2 = 1)
      · let i1 : Fin (q + 2) := ⟨k0.val + 1, by have := k0.isLt; omega⟩
        let i2 : Fin (q + 2) := ⟨k0.val + 2, by have := k0.isLt; omega⟩
        have hne12 : i1 ≠ i2 := by intro h; have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
        rw [sumRatFin_two i1 i2 hne12 _ (fun i hi1 hi2 => by
          have hnf : aOM (faceTuple i t).1 = false := by
            by_contra h
            have ht : aOM (faceTuple i t).1 = true := by cases h' : aOM (faceTuple i t).1 <;> simp_all
            have hall := (allOddMid_iff (faceTuple i t).1).mp ht
            by_cases hilt : i.val < k0.val + 1
            · have h1 := hall ⟨k0.val, k0.isLt⟩
              unfold faceTuple faceFun at h1
              simp only [show ¬ (k0.val + 1 < i.val) by omega, show k0.val + 1 ≠ i.val by omega, ↓reduceDIte] at h1
              have heq : (⟨k0.val + 1 + 1, by omega⟩ : Fin (q + 3)) = ⟨k0.val + 2, by omega⟩ := Fin.ext (by dsimp; try omega)
              rw [heq] at h1; omega
            · have higt : i.val > k0.val + 2 := by
                have h1 : i.val ≠ k0.val + 1 := fun heq => hi1 (Fin.ext heq)
                have h2 : i.val ≠ k0.val + 2 := fun heq => hi2 (Fin.ext heq)
                omega
              have h1 := hall ⟨k0.val + 1, by have := k0.isLt; have := i.isLt; omega⟩
              unfold faceTuple faceFun at h1
              simp only [show k0.val + 1 + 1 < i.val by omega, ↓reduceDIte] at h1
              have heq : (⟨k0.val + 1 + 1, by omega⟩ : Fin (q + 3)) = ⟨k0.val + 2, by omega⟩ := Fin.ext (by dsimp; try omega)
              rw [heq] at h1; omega
          rw [phiTildeBasis_u_eq, hnf]; simp [Rat.mul_zero])]
        have hm1 : mulMono (t.1 ⟨i1.val, by omega⟩) (t.1 ⟨i1.val + 1, by omega⟩) = 1 :=
          mulMono_eq_one (by
            have heq : (⟨i1.val + 1, by omega⟩ : Fin (q + 3)) = ⟨k0.val + 2, by omega⟩ := Fin.ext (by dsimp [i1])
            rw [heq]; omega)
        have hm2 : mulMono (t.1 ⟨i2.val, by omega⟩) (t.1 ⟨i2.val + 1, by omega⟩) = 1 :=
          mulMono_eq_one (by
            have heq : (⟨i2.val, by omega⟩ : Fin (q + 3)) = ⟨k0.val + 2, by omega⟩ := Fin.ext (by dsimp [i2])
            rw [heq]; omega)
        have ho1 : aOM (faceTuple i1 t).1 = true := by
          rw [allOddMid_iff]; intro j
          unfold faceTuple faceFun; dsimp only [i1]
          by_cases hjk : j.val < k0.val
          · simp only [show j.val + 1 < k0.val + 1 by omega, ↓reduceDIte]
            by_cases hj0 : j.val = 0
            · have : (⟨j.val + 1, by omega⟩ : Fin (q + 3)) = ⟨1, by omega⟩ := Fin.ext (by dsimp; try omega)
              rw [this]; exact hall_other.1
            · have heq : (⟨j.val + 1, by omega⟩ : Fin (q + 3)) = ⟨(j.val - 1) + 2, by omega⟩ := Fin.ext (by dsimp; try omega)
              rw [heq]; exact hall_other.2 ⟨j.val - 1, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
          · by_cases hje : j.val = k0.val
            · simp only [show j.val + 1 = k0.val + 1 by omega, Nat.lt_irrefl, ↓reduceDIte]
              have hprev : t.1 ⟨k0.val + 1, by omega⟩ % 2 = 1 := by
                by_cases hk0 : k0.val = 0
                · have : (⟨k0.val + 1, by omega⟩ : Fin (q + 3)) = ⟨1, by omega⟩ := Fin.ext (by dsimp; try omega)
                  rw [this]; exact hall_other.1
                · have heq : (⟨k0.val + 1, by omega⟩ : Fin (q + 3)) = ⟨(k0.val - 1) + 2, by omega⟩ := Fin.ext (by dsimp; try omega)
                  rw [heq]; exact hall_other.2 ⟨k0.val - 1, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
              have heq2 : (⟨k0.val + 1 + 1, by omega⟩ : Fin (q + 3)) = ⟨k0.val + 2, by omega⟩ := Fin.ext (by dsimp; try omega)
              rw [heq2]; omega
            · simp only [show ¬ (j.val + 1 < k0.val + 1) by omega, show j.val + 1 ≠ k0.val + 1 by omega, ↓reduceDIte]
              have heq : (⟨j.val + 1 + 1, by omega⟩ : Fin (q + 3)) = ⟨j.val + 2, by omega⟩ := Fin.ext (by dsimp; try omega)
              rw [heq]; exact hall_other.2 j (by intro h; exact hje (congrArg Fin.val h))
        have ho2 : aOM (faceTuple i2 t).1 = true := by
          rw [allOddMid_iff]; intro j
          unfold faceTuple faceFun; dsimp only [i2]
          by_cases hjk : j.val ≤ k0.val
          · simp only [show j.val + 1 < k0.val + 2 by omega, ↓reduceDIte]
            by_cases hj0 : j.val = 0
            · have : (⟨j.val + 1, by omega⟩ : Fin (q + 3)) = ⟨1, by omega⟩ := Fin.ext (by dsimp; try omega)
              rw [this]; exact hall_other.1
            · have heq : (⟨j.val + 1, by omega⟩ : Fin (q + 3)) = ⟨(j.val - 1) + 2, by omega⟩ := Fin.ext (by dsimp; try omega)
              rw [heq]; exact hall_other.2 ⟨j.val - 1, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
          · by_cases hje : j.val = k0.val + 1
            · simp only [show j.val + 1 = k0.val + 2 by omega, Nat.lt_irrefl, ↓reduceDIte]
              have hnext : t.1 ⟨k0.val + 3, by omega⟩ % 2 = 1 :=
                hall_other.2 ⟨k0.val + 1, by have := j.isLt; omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
              have heq2 : (⟨k0.val + 2 + 1, by omega⟩ : Fin (q + 3)) = ⟨k0.val + 3, by omega⟩ := Fin.ext (by dsimp; try omega)
              rw [heq2]; omega
            · simp only [show ¬ (j.val + 1 < k0.val + 2) by omega, show j.val + 1 ≠ k0.val + 2 by omega, ↓reduceDIte]
              have heq : (⟨j.val + 1 + 1, by omega⟩ : Fin (q + 3)) = ⟨j.val + 2, by omega⟩ := Fin.ext (by dsimp; try omega)
              rw [heq]; exact hall_other.2 j (by intro h; have := congrArg Fin.val h; omega)
        have h0_1 : (faceTuple i1 t).1 ⟨0, Nat.zero_lt_succ (q + 1)⟩ = t.1 ⟨0, Nat.zero_lt_succ (q + 2)⟩ := by
          unfold faceTuple faceFun; simp [i1]
        have h0_2 : (faceTuple i2 t).1 ⟨0, Nat.zero_lt_succ (q + 1)⟩ = t.1 ⟨0, Nat.zero_lt_succ (q + 2)⟩ := by
          unfold faceTuple faceFun; simp [i2]
        rw [phiTildeBasis_u_eq, phiTildeBasis_u_eq, hm1, hm2, ho1, ho2, h0_1, h0_2]
        have hs2 : sign i2.val = - sign i1.val := sign_succ (k0.val + 1)
        rw [hs2, Rat.mul_one, Rat.mul_one, Rat.neg_mul, Rat.add_neg_cancel]
      · apply srfZ; intro i
        have hnf : aOM (faceTuple i t).1 = false := by
          by_contra h
          have ht : aOM (faceTuple i t).1 = true := by cases h' : aOM (faceTuple i t).1 <;> simp_all
          have hall := (allOddMid_iff (faceTuple i t).1).mp ht
          have hi_k : i.val = k0.val + 1 ∨ i.val = k0.val + 2 := by
            by_contra hnot
            by_cases hilt : i.val < k0.val + 1
            · have h1 := hall ⟨k0.val, k0.isLt⟩
              unfold faceTuple faceFun at h1
              simp only [show ¬ (k0.val + 1 < i.val) by omega, show k0.val + 1 ≠ i.val by omega, ↓reduceDIte] at h1
              have heq : (⟨k0.val + 1 + 1, by omega⟩ : Fin (q + 3)) = ⟨k0.val + 2, by omega⟩ := Fin.ext (by dsimp; try omega)
              rw [heq] at h1; omega
            · have h1 := hall ⟨k0.val + 1, by have := k0.isLt; have := i.isLt; omega⟩
              unfold faceTuple faceFun at h1
              simp only [show k0.val + 1 + 1 < i.val by omega, ↓reduceDIte] at h1
              have heq : (⟨k0.val + 1 + 1, by omega⟩ : Fin (q + 3)) = ⟨k0.val + 2, by omega⟩ := Fin.ext (by dsimp; try omega)
              rw [heq] at h1; omega
          by_cases h1odd : t.1 ⟨1, by omega⟩ % 2 = 1
          · have hex : ∃ j : Fin q, j ≠ k0 ∧ t.1 ⟨j.val + 2, by omega⟩ % 2 = 0 := by
              by_contra hno
              apply hall_other; refine ⟨h1odd, fun j hj => ?_⟩
              by_contra ho; apply hno; exact ⟨j, hj, by omega⟩
            rcases hex with ⟨j, hjk, hjev⟩
            have hjgt : j.val > k0.val := by
              by_contra hle
              have hjlt : j.val < k0.val := by
                have : j.val ≠ k0.val := fun heq => hjk (Fin.ext heq)
                omega
              have := hkprop.2 j hjlt; omega
            by_cases hmerge : j.val = k0.val + 1 ∧ i.val = k0.val + 2
            · have h1 := hall ⟨k0.val + 1, by omega⟩
              unfold faceTuple faceFun at h1
              simp only [show k0.val + 1 + 1 = i.val by omega, Nat.lt_irrefl, ↓reduceDIte] at h1
              have heq1 : (⟨i.val, by omega⟩ : Fin (q + 3)) = ⟨k0.val + 2, by omega⟩ := Fin.ext (by dsimp; try omega)
              have heq2 : (⟨i.val + 1, by omega⟩ : Fin (q + 3)) = ⟨j.val + 2, by omega⟩ := Fin.ext (by dsimp; try omega)
              rw [heq1, heq2] at h1; omega
            · have h1 := hall j
              unfold faceTuple faceFun at h1
              simp only [show ¬ (j.val + 1 < i.val) by omega, show j.val + 1 ≠ i.val by omega, ↓reduceDIte] at h1
              have heq : (⟨j.val + 1 + 1, by omega⟩ : Fin (q + 3)) = ⟨j.val + 2, by omega⟩ := Fin.ext (by dsimp; try omega)
              rw [heq] at h1; omega
          · by_cases hmerge : k0.val = 0 ∧ i.val = 1
            · have h1 := hall ⟨0, by have := k0.isLt; omega⟩
              unfold faceTuple faceFun at h1
              simp only [show 0 + 1 = i.val by omega, Nat.lt_irrefl, ↓reduceDIte] at h1
              have heq1 : (⟨i.val, by omega⟩ : Fin (q + 3)) = ⟨1, by omega⟩ := Fin.ext (by dsimp; try omega)
              have heq2 : (⟨i.val + 1, by omega⟩ : Fin (q + 3)) = ⟨k0.val + 2, by omega⟩ := Fin.ext (by dsimp; try omega)
              rw [heq1, heq2] at h1; omega
            · have h1 := hall ⟨0, by have := k0.isLt; omega⟩
              unfold faceTuple faceFun at h1
              simp only [show 0 + 1 < i.val by omega, ↓reduceDIte] at h1
              have heq1 : (⟨0 + 1, by omega⟩ : Fin (q + 3)) = ⟨1, by omega⟩ := Fin.ext (by dsimp; try omega)
              rw [heq1] at h1; omega
        rw [phiTildeBasis_u_eq, hnf]; simp [Rat.mul_zero]
theorem phiTilde_bPrime_basis_v {q n : Nat} (t : Tuple (q + 2) n) (a : Nat) :
    (dP (q + 1) n (pTB t)).2 a = (pT (bp (delta t))).2 a := by
  unfold bp; rw [leD]; unfold bpB
  have hsum := phiTilde_sumChainFin (fun i : Fin (q + 2) =>
    chainSmul (sign i.val * mulMono (t.1 ⟨i.val, by omega⟩) (t.1 ⟨i.val + 1, by omega⟩)) (delta (faceTuple i t)))
  rw [congrFun hsum.2 a]
  cases q with
  | zero =>
    have hL : (dP 1 n (pTB t)).2 a = 0 := by unfold dP; simp
    rw [hL]; symm
    apply srfZ; intro i
    rw [phiTilde_smul, phiTilde_delta]; unfold pSmul pTB; simp [Rat.mul_zero]
  | succ q' =>
    have hterm : ∀ i : Fin (q' + 3),
        (pT (chainSmul (sign i.val * mulMono (t.1 ⟨i.val, by omega⟩) (t.1 ⟨i.val + 1, by omega⟩))
          (delta (faceTuple i t)))).2 a =
        sign i.val * mulMono (t.1 ⟨i.val, by omega⟩) (t.1 ⟨i.val + 1, by omega⟩) * (pTB (faceTuple i t)).2 a := by
      intro i; rw [phiTilde_smul, phiTilde_delta]; rfl
    rw [srfE hterm]
    by_cases htail : aOT t.1 = true
    · have htb := sumFin_parity_of_allOddTail t htail
      have hall_tail := (allOddTail_iff t.1).mp htail
      have hne01 : (⟨0, by omega⟩ : Fin (q' + 3)) ≠ ⟨1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hne0q : (⟨0, by omega⟩ : Fin (q' + 3)) ≠ ⟨q' + 2, Nat.lt_succ_self (q' + 2)⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hne1q : (⟨1, by omega⟩ : Fin (q' + 3)) ≠ ⟨q' + 2, Nat.lt_succ_self (q' + 2)⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      rw [sumRatFin_three ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨q' + 2, Nat.lt_succ_self (q' + 2)⟩ hne01 hne0q hne1q _
        (fun i hi0 hi1 hiq => by
          have h1 : i.val ≥ 2 := by
            by_contra h
            have : i.val = 0 ∨ i.val = 1 := by omega
            rcases this with h0 | h1'
            · exact hi0 (Fin.ext h0)
            · exact hi1 (Fin.ext h1')
          have h2 : i.val ≤ q' + 1 := by
            by_contra h; apply hiq; apply Fin.ext; have := i.isLt; dsimp; omega
          have ho1 : t.1 ⟨i.val, by omega⟩ % 2 = 1 := by
            have := hall_tail ⟨i.val - 2, by omega⟩
            have heq : (⟨i.val - 2 + 2, by omega⟩ : Fin (q' + 4)) = ⟨i.val, by omega⟩ := Fin.ext (by dsimp; try omega)
            rw [← heq]; exact this
          have ho2 : t.1 ⟨i.val + 1, by omega⟩ % 2 = 1 := by
            have := hall_tail ⟨i.val - 1, by omega⟩
            have heq : (⟨i.val - 1 + 2, by omega⟩ : Fin (q' + 4)) = ⟨i.val + 1, by omega⟩ := Fin.ext (by dsimp; try omega)
            rw [← heq]; exact this
          rw [mulMono_eq_zero ho1 ho2, Rat.mul_zero, Rat.zero_mul])]
      let a0 := t.1 ⟨0, by omega⟩
      let a1 := t.1 ⟨1, by omega⟩
      let a2 := t.1 ⟨2, by omega⟩
      let aq := t.1 ⟨q' + 3, Nat.lt_succ_self (q' + 3)⟩
      have ha2_odd : a2 % 2 = 1 := hall_tail ⟨0, Nat.zero_lt_succ q'⟩
      have haq1_odd : t.1 ⟨q' + 2, by omega⟩ % 2 = 1 := hall_tail ⟨q', Nat.lt_succ_self q'⟩
      have ht0 : aOT (faceTuple ⟨0, by omega⟩ t).1 = true := by
        rw [allOddTail_iff]; intro j
        unfold faceTuple faceFun; simp only [show ¬ (j.val + 2 < 0) by omega, show j.val + 2 ≠ 0 by omega, ↓reduceDIte]
        exact hall_tail ⟨j.val + 1, by have := j.isLt; omega⟩
      have ht1 : aOT (faceTuple ⟨1, by omega⟩ t).1 = true := by
        rw [allOddTail_iff]; intro j
        unfold faceTuple faceFun; simp only [show ¬ (j.val + 2 < 1) by omega, show j.val + 2 ≠ 1 by omega, ↓reduceDIte]
        exact hall_tail ⟨j.val + 1, by have := j.isLt; omega⟩
      have htq : aOT (faceTuple ⟨q' + 2, Nat.lt_succ_self (q' + 2)⟩ t).1 = true := by
        rw [allOddTail_iff]; intro j
        unfold faceTuple faceFun; simp only [show j.val + 2 < q' + 2 by have := j.isLt; omega, ↓reduceDIte]
        exact hall_tail ⟨j.val, by have := j.isLt; omega⟩
      have hf0_0 : (faceTuple ⟨0, by omega⟩ t).1 ⟨0, by omega⟩ = a0 + a1 := by unfold faceTuple faceFun; simp [a0, a1]
      have hf0_1 : (faceTuple ⟨0, by omega⟩ t).1 ⟨1, by omega⟩ = a2 := by unfold faceTuple faceFun; simp [a2]
      have hf1_0 : (faceTuple ⟨1, by omega⟩ t).1 ⟨0, by omega⟩ = a0 := by unfold faceTuple faceFun; simp [a0]
      have hf1_1 : (faceTuple ⟨1, by omega⟩ t).1 ⟨1, by omega⟩ = a1 + a2 := by unfold faceTuple faceFun; simp [a1, a2]
      have hfq_0 : (faceTuple ⟨q' + 2, Nat.lt_succ_self (q' + 2)⟩ t).1 ⟨0, by omega⟩ = a0 := by unfold faceTuple faceFun; simp [a0]
      have hfq_1 : (faceTuple ⟨q' + 2, Nat.lt_succ_self (q' + 2)⟩ t).1 ⟨1, by omega⟩ = a1 := by unfold faceTuple faceFun; simp [a1]
      unfold dP pTB; dsimp only
      rw [ht0, ht1, htq, hf0_0, hf0_1, hf1_0, hf1_1, hfq_0, hfq_1]
      simp only [htail, true_and, sign_zero, Rat.one_mul]
      have hm012 : mulMono a0 a1 * mulMono (a0 + a1) a2 = mulMono a1 a2 * mulMono a0 (a1 + a2) :=
        (mulMono_3 a0 a1 a2).symm
      have hsq1 : sign (q' + 1) = - sign q' := sign_succ q'
      have hsq2 : sign (q' + 2) = sign q' := by rw [sign_succ, sign_succ, Rat.neg_neg]
      have hs1 : sign 1 = -1 := rfl
      by_cases hbound : a + (q' + 1) + 1 ≤ n
      · have hge1_q : q' + 1 ≥ 1 := Nat.succ_le_succ (Nat.zero_le q')
        simp only [hge1_q, hbound, and_self, ↓reduceIte]
        have hL1_eq :
            (if 1 ≤ a then mulMono 1 (a - 1) *
              (if a0 ≤ a - 1 ∧ a - 1 + 2 ≤ a0 + a1 ∧ (a0 + a1 - (a - 1)) % 2 = 0 then sign (q' + 1) * mulMono a0 a1 else 0) else 0) =
            mulMono a0 a1 * (if a0 + a1 ≤ a ∧ a + 2 ≤ a0 + a1 + a2 ∧ (a0 + a1 + a2 - a) % 2 = 0 then sign q' * mulMono (a0 + a1) a2 else 0) +
            sign 1 * mulMono a1 a2 * (if a0 ≤ a ∧ a + 2 ≤ a0 + (a1 + a2) ∧ (a0 + (a1 + a2) - a) % 2 = 0 then sign q' * mulMono a0 (a1 + a2) else 0) := by
          by_cases hcL : 1 ≤ a ∧ a0 ≤ a - 1 ∧ a - 1 + 2 ≤ a0 + a1 ∧ (a0 + a1 - (a - 1)) % 2 = 0
          · have hc0 : ¬ (a0 + a1 ≤ a ∧ a + 2 ≤ a0 + a1 + a2 ∧ (a0 + a1 + a2 - a) % 2 = 0) := by omega
            have hc1 : a0 ≤ a ∧ a + 2 ≤ a0 + (a1 + a2) ∧ (a0 + (a1 + a2) - a) % 2 = 0 := by omega
            simp only [hcL.1, hcL.2.1, hcL.2.2.1, hcL.2.2.2, and_self, hc0, hc1, ↓reduceIte, Rat.mul_zero, Rat.zero_add]
            rw [hsq1, hs1]
            have hmul_eq : mulMono 1 (a - 1) * mulMono a0 a1 = mulMono a1 a2 * mulMono a0 (a1 + a2) := by
              have hpar : (a - 1) % 2 = (a0 + a1) % 2 := by omega
              have h1 : mulMono 1 (a - 1) = mulMono (a0 + a1) a2 := by
                unfold mulMono
                rcases (by omega : (a0 + a1) % 2 = 0 ∨ (a0 + a1) % 2 = 1) with hp | hp <;> simp [ha2_odd, hpar, hp]
              rw [h1, Rat.mul_comm, hm012]
            have hpull : ∀ x y z : Rat, x * (y * z) = y * (x * z) := fun x y z => by
              rw [← Rat.mul_assoc, Rat.mul_comm x y, Rat.mul_assoc]
            rw [hpull (mulMono 1 (a - 1)) (-sign q') (mulMono a0 a1), hmul_eq,
              Rat.neg_mul, Rat.neg_mul, Rat.one_mul, hpull (-(mulMono a1 a2)) (sign q') (mulMono a0 (a1 + a2)),
              Rat.neg_mul, Rat.mul_neg]
          · have hLzero :
                (if 1 ≤ a then mulMono 1 (a - 1) *
                  (if a0 ≤ a - 1 ∧ a - 1 + 2 ≤ a0 + a1 ∧ (a0 + a1 - (a - 1)) % 2 = 0 then sign (q' + 1) * mulMono a0 a1 else 0) else 0) = 0 := by
              by_cases h1 : 1 ≤ a
              · have h2 : ¬ (a0 ≤ a - 1 ∧ a - 1 + 2 ≤ a0 + a1 ∧ (a0 + a1 - (a - 1)) % 2 = 0) := fun h => hcL ⟨h1, h⟩
                simp only [h1, h2, ↓reduceIte, Rat.mul_zero]
              · simp only [h1, ↓reduceIte]
            rw [hLzero]
            by_cases hc0 : a0 + a1 ≤ a ∧ a + 2 ≤ a0 + a1 + a2 ∧ (a0 + a1 + a2 - a) % 2 = 0
            · have hc1 : a0 ≤ a ∧ a + 2 ≤ a0 + (a1 + a2) ∧ (a0 + (a1 + a2) - a) % 2 = 0 := by omega
              simp only [hc0, hc1, and_self, ↓reduceIte, hs1, Rat.neg_mul, Rat.one_mul]
              have hpull : ∀ x y z : Rat, x * (y * z) = y * (x * z) := fun x y z => by
                rw [← Rat.mul_assoc, Rat.mul_comm x y, Rat.mul_assoc]
              rw [hpull (mulMono a0 a1) (sign q') (mulMono (a0 + a1) a2), hm012,
                hpull (mulMono a1 a2) (sign q') (mulMono a0 (a1 + a2)), Rat.add_neg_cancel]
            · simp only [hc0, ↓reduceIte, Rat.mul_zero, Rat.zero_add]
              by_cases hc1 : a0 ≤ a ∧ a + 2 ≤ a0 + (a1 + a2) ∧ (a0 + (a1 + a2) - a) % 2 = 0
              · have ha1_odd : a1 % 2 = 1 := by omega
                rw [mulMono_eq_zero ha1_odd ha2_odd, Rat.mul_zero, Rat.zero_mul]
              · simp only [hc1, ↓reduceIte, Rat.mul_zero]
        have hL2_eq :
            (if a + (q' + 1) + 2 ≤ n then sign (q' + 1) * mulMono 1 (n - (q' + 1) - 2 - a) *
              (if a0 ≤ a ∧ a + 2 ≤ a0 + a1 ∧ (a0 + a1 - a) % 2 = 0 then sign (q' + 1) * mulMono a0 a1 else 0) else 0) =
            sign (q' + 2) * mulMono (t.1 ⟨q' + 2, by omega⟩) aq *
              (if a0 ≤ a ∧ a + 2 ≤ a0 + a1 ∧ (a0 + a1 - a) % 2 = 0 then sign q' * mulMono a0 a1 else 0) := by
          by_cases hc : a0 ≤ a ∧ a + 2 ≤ a0 + a1 ∧ (a0 + a1 - a) % 2 = 0
          · have hle2 : a + (q' + 1) + 2 ≤ n := by omega
            simp only [hc, hle2, and_self, ↓reduceIte]
            have hmul_q : mulMono 1 (n - (q' + 1) - 2 - a) = mulMono (t.1 ⟨q' + 2, by omega⟩) aq := by
              unfold mulMono
              have hp : (n - (q' + 1) - 2 - a) % 2 = aq % 2 := by
                rcases hc with ⟨hc1, hc2, hc3⟩
                have h1 : a0 + a1 + (q' + 1) + aq ≤ n := htb.1
                have h2 : (n - (q' + 1) - a0 - a1) % 2 = aq % 2 := htb.2
                omega
              simp [haq1_odd, hp]
            rw [hmul_q, hsq2, hsq1, Rat.neg_mul, Rat.neg_mul, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
          · by_cases hle2 : a + (q' + 1) + 2 ≤ n <;> simp only [hc, hle2, ↓reduceIte, Rat.mul_zero]
        rw [hL1_eq, hL2_eq]
      · have hnb : ¬ (q' + 1 ≥ 1 ∧ a + (q' + 1) + 1 ≤ n) := fun h => hbound h.2
        simp only [hnb, ↓reduceIte]
        have hsum_le : a0 + a1 + a2 + q' ≤ n := by
          have hst := sumFin_stripEndsFun t.1
          rw [t.2] at hst
          have hmid_eq : sumFin (seF t.1) =
              a1 + a2 + sumFin (fun i : Fin q' => t.1 ⟨i.val + 3, by omega⟩) := by
            have h0 : seF t.1 ⟨0, by omega⟩ = 0 := by unfold seF; simp
            rw [sumFin_succ_first, h0, Nat.zero_add, sumFin_succ_first]
            have h1 : seF t.1 ⟨1, by omega⟩ = a1 := by unfold seF; simp [a1]
            rw [h1, sumFin_succ_first]
            have h2 : seF t.1 ⟨2, by omega⟩ = a2 := by unfold seF; simp [a2]
            rw [h2, ← Nat.add_assoc]; apply congrArg (a1 + a2 + ·)
            change sumFin (fun i : Fin q' => seF t.1 ⟨i.val + 3, by omega⟩) +
              seF t.1 ⟨q' + 3, Nat.lt_succ_self (q' + 3)⟩ = _
            have hlast : seF t.1 ⟨q' + 3, Nat.lt_succ_self (q' + 3)⟩ = 0 := by unfold seF; simp
            rw [hlast, Nat.add_zero]
            apply sumFin_ext; intro i; unfold seF
            have ha : i.val + 3 ≠ 0 := by omega
            have hb : i.val + 3 ≠ q' + 3 := by have := i.isLt; omega
            simp only [ha, hb, or_self, ↓reduceIte]
          have hge := sumFin_ge_of_allOdd (fun i : Fin q' => t.1 ⟨i.val + 3, by omega⟩)
            (fun i => hall_tail ⟨i.val + 1, by have := i.isLt; omega⟩)
          rw [hmid_eq] at hst; omega
        have hc0 : ¬ (a0 + a1 ≤ a ∧ a + 2 ≤ a0 + a1 + a2 ∧ (a0 + a1 + a2 - a) % 2 = 0) := by omega
        have hc1 : ¬ (a0 ≤ a ∧ a + 2 ≤ a0 + (a1 + a2) ∧ (a0 + (a1 + a2) - a) % 2 = 0) := by omega
        have hcq : ¬ (a0 ≤ a ∧ a + 2 ≤ a0 + a1 ∧ (a0 + a1 - a) % 2 = 0) := by omega
        simp only [hc0, hc1, hcq, ↓reduceIte, Rat.mul_zero, Rat.add_zero]
    · have htail_f : aOT t.1 = false := by cases h' : aOT t.1 <;> simp_all
      have hL0 : (dP (q' + 2) n (pTB t)).2 a = 0 := by
        unfold dP pTB; dsimp only
        by_cases h0 : q' + 1 ≥ 1 ∧ a + (q' + 1) + 1 ≤ n
        · rw [if_pos h0]
          simp only [htail_f, Bool.false_eq_true, false_and, ↓reduceIte, Rat.mul_zero]
          have h00 : (if 1 ≤ a then (0 : Rat) else 0) = 0 := by by_cases h : 1 ≤ a <;> simp [h]
          have h01 : (if a + (q' + 1) + 2 ≤ n then (0 : Rat) else 0) = 0 := by by_cases h : a + (q' + 1) + 2 ≤ n <;> simp [h]
          rw [h00, h01, Rat.add_zero]
        · rw [if_neg h0]
      rw [hL0]; symm
      cases hk : firstEvenFin (fun j : Fin (q' + 1) => t.1 ⟨j.val + 2, by omega⟩) with
      | none =>
        exfalso; exact htail ((allOddTail_iff t.1).mpr ((firstEvenFin_none_iff _).mp hk))
      | some k0 =>
        have hkprop := firstEvenFin_some_prop (fun j : Fin (q' + 1) => t.1 ⟨j.val + 2, by omega⟩) k0 hk
        have hk0_ev : t.1 ⟨k0.val + 2, by omega⟩ % 2 = 0 := hkprop.1
        by_cases hall_other : ∀ j : Fin (q' + 1), j ≠ k0 → t.1 ⟨j.val + 2, by omega⟩ % 2 = 1
        · by_cases hk0 : k0.val = 0
          · have hne01 : (⟨0, by omega⟩ : Fin (q' + 3)) ≠ ⟨1, by omega⟩ := by
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            have hne02 : (⟨0, by omega⟩ : Fin (q' + 3)) ≠ ⟨2, by omega⟩ := by
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            have hne12 : (⟨1, by omega⟩ : Fin (q' + 3)) ≠ ⟨2, by omega⟩ := by
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            have ha2_ev : t.1 ⟨2, by omega⟩ % 2 = 0 := by
              have heq : (⟨k0.val + 2, by omega⟩ : Fin (q' + 4)) = ⟨2, by omega⟩ := Fin.ext (by dsimp; try omega)
              rw [← heq]; exact hk0_ev
            rw [sumRatFin_three ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ hne01 hne02 hne12 _
              (fun i hi0 hi1 hi2 => by
                have hge3 : i.val ≥ 3 := by
                  by_contra h
                  have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
                  rcases this with h0 | h1 | h2
                  · exact hi0 (Fin.ext h0)
                  · exact hi1 (Fin.ext h1)
                  · exact hi2 (Fin.ext h2)
                have hnf : aOT (faceTuple i t).1 = false := by
                  by_contra h
                  have ht : aOT (faceTuple i t).1 = true := by cases h' : aOT (faceTuple i t).1 <;> simp_all
                  have h2 := (allOddTail_iff (faceTuple i t).1).mp ht ⟨0, by have := i.isLt; omega⟩
                  unfold faceTuple faceFun at h2
                  simp only [show 0 + 2 < i.val by omega, ↓reduceDIte] at h2
                  have heq : (⟨0 + 2, by omega⟩ : Fin (q' + 4)) = ⟨2, by omega⟩ := Fin.ext (by dsimp; try omega)
                  rw [heq] at h2; omega
                unfold pTB; dsimp only; rw [hnf]; simp [Rat.mul_zero])]
            let a0 := t.1 ⟨0, by omega⟩
            let a1 := t.1 ⟨1, by omega⟩
            let a2 := t.1 ⟨2, by omega⟩
            have ht0 : aOT (faceTuple ⟨0, by omega⟩ t).1 = true := by
              rw [allOddTail_iff]; intro j
              unfold faceTuple faceFun; simp only [show ¬ (j.val + 2 < 0) by omega, show j.val + 2 ≠ 0 by omega, ↓reduceDIte]
              exact hall_other ⟨j.val + 1, by have := j.isLt; omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
            have ht1 : aOT (faceTuple ⟨1, by omega⟩ t).1 = true := by
              rw [allOddTail_iff]; intro j
              unfold faceTuple faceFun; simp only [show ¬ (j.val + 2 < 1) by omega, show j.val + 2 ≠ 1 by omega, ↓reduceDIte]
              exact hall_other ⟨j.val + 1, by have := j.isLt; omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
            have ht2 : aOT (faceTuple ⟨2, by omega⟩ t).1 = true := by
              rw [allOddTail_iff]; intro j
              unfold faceTuple faceFun
              by_cases hj : j.val = 0
              · simp only [hj, show ¬ (0 + 2 < 2) by omega, ↓reduceDIte]
                have ho3 := hall_other ⟨1, by have := j.isLt; omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
                dsimp only at ho3
                have heq2 : (⟨2 + 1, by omega⟩ : Fin (q' + 4)) = ⟨1 + 2, by omega⟩ := rfl
                simp only [heq2]; omega
              · simp only [show ¬ (j.val + 2 < 2) by omega, show j.val + 2 ≠ 2 by omega, ↓reduceDIte]
                exact hall_other ⟨j.val + 1, by have := j.isLt; omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
            have hf0_0 : (faceTuple ⟨0, by omega⟩ t).1 ⟨0, by omega⟩ = a0 + a1 := by unfold faceTuple faceFun; simp [a0, a1]
            have hf0_1 : (faceTuple ⟨0, by omega⟩ t).1 ⟨1, by omega⟩ = a2 := by unfold faceTuple faceFun; simp [a2]
            have hf1_0 : (faceTuple ⟨1, by omega⟩ t).1 ⟨0, by omega⟩ = a0 := by unfold faceTuple faceFun; simp [a0]
            have hf1_1 : (faceTuple ⟨1, by omega⟩ t).1 ⟨1, by omega⟩ = a1 + a2 := by unfold faceTuple faceFun; simp [a1, a2]
            have hf2_0 : (faceTuple ⟨2, by omega⟩ t).1 ⟨0, by omega⟩ = a0 := by unfold faceTuple faceFun; simp [a0]
            have hf2_1 : (faceTuple ⟨2, by omega⟩ t).1 ⟨1, by omega⟩ = a1 := by unfold faceTuple faceFun; simp [a1]
            unfold pTB; dsimp only
            rw [ht0, ht1, ht2, hf0_0, hf0_1, hf1_0, hf1_1, hf2_0, hf2_1]
            simp only [true_and, sign_zero, Rat.one_mul]
            have hm_a2_1 : mulMono (a0 + a1) a2 = 1 := mulMono_eq_one (by dsimp only [a0, a1, a2]; omega)
            have hm_a2_2 : mulMono a1 a2 = 1 := mulMono_eq_one (by dsimp only [a0, a1, a2]; omega)
            have hm_a2_3 : mulMono a2 (t.1 ⟨3, by omega⟩) = 1 := mulMono_eq_one (by dsimp only [a2]; omega)
            have hm_a12 : mulMono a0 (a1 + a2) = mulMono a0 a1 := by
              unfold mulMono; dsimp only [a0, a1, a2]
              have heq : (t.1 ⟨1, by omega⟩ + t.1 ⟨2, by omega⟩) % 2 = t.1 ⟨1, by omega⟩ % 2 := by omega
              rw [heq]
            have hs1 : sign 1 = -1 := rfl
            have hs2 : sign 2 = 1 := rfl
            rw [hm_a2_1, hm_a2_2, hm_a2_3, hm_a12, hs1, hs2, Rat.one_mul, Rat.mul_one, Rat.mul_one, Rat.neg_mul, Rat.one_mul]
            by_cases hc2 : a0 ≤ a ∧ a + 2 ≤ a0 + a1 ∧ (a0 + a1 - a) % 2 = 0
            · have hc0 : ¬ (a0 + a1 ≤ a ∧ a + 2 ≤ a0 + a1 + a2 ∧ (a0 + a1 + a2 - a) % 2 = 0) := by omega
              have hc1 : a0 ≤ a ∧ a + 2 ≤ a0 + (a1 + a2) ∧ (a0 + (a1 + a2) - a) % 2 = 0 := by omega
              simp only [hc0, hc1, hc2, and_self, ↓reduceIte, Rat.mul_zero, Rat.zero_add, Rat.one_mul]
              rw [Rat.add_comm (- _), Rat.add_neg_cancel]
            · by_cases hc0 : a0 + a1 ≤ a ∧ a + 2 ≤ a0 + a1 + a2 ∧ (a0 + a1 + a2 - a) % 2 = 0
              · have hc1 : a0 ≤ a ∧ a + 2 ≤ a0 + (a1 + a2) ∧ (a0 + (a1 + a2) - a) % 2 = 0 := by omega
                rw [if_pos hc0, if_pos hc1, if_neg hc2, Rat.mul_zero, Rat.add_zero, Rat.mul_comm (mulMono a0 a1), Rat.add_neg_cancel]
              · have hc1 : ¬ (a0 ≤ a ∧ a + 2 ≤ a0 + (a1 + a2) ∧ (a0 + (a1 + a2) - a) % 2 = 0) := by omega
                rw [if_neg hc0, if_neg hc1, if_neg hc2, Rat.mul_zero, Rat.mul_zero, Rat.neg_zero, Rat.add_zero, Rat.add_zero]
          · let i1 : Fin (q' + 3) := ⟨k0.val + 1, by have := k0.isLt; omega⟩
            let i2 : Fin (q' + 3) := ⟨k0.val + 2, by have := k0.isLt; omega⟩
            have hne12 : i1 ≠ i2 := by intro h; have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
            rw [sumRatFin_two i1 i2 hne12 _ (fun i hi1 hi2 => by
              have hnf : aOT (faceTuple i t).1 = false := by
                by_contra h
                have ht : aOT (faceTuple i t).1 = true := by cases h' : aOT (faceTuple i t).1 <;> simp_all
                have hall := (allOddTail_iff (faceTuple i t).1).mp ht
                by_cases hilt : i.val < k0.val + 1
                · have h1 := hall ⟨k0.val - 1, by have := k0.isLt; omega⟩
                  unfold faceTuple faceFun at h1
                  simp only [show ¬ (k0.val - 1 + 2 < i.val) by omega, show k0.val - 1 + 2 ≠ i.val by omega, ↓reduceDIte] at h1
                  have heq : (⟨k0.val - 1 + 2 + 1, by omega⟩ : Fin (q' + 4)) = ⟨k0.val + 2, by omega⟩ := Fin.ext (by dsimp; try omega)
                  rw [heq] at h1; omega
                · have higt : i.val > k0.val + 2 := by
                    have h1 : i.val ≠ k0.val + 1 := fun heq => hi1 (Fin.ext heq)
                    have h2 : i.val ≠ k0.val + 2 := fun heq => hi2 (Fin.ext heq)
                    omega
                  have h1 := hall ⟨k0.val, by have := k0.isLt; have := i.isLt; omega⟩
                  unfold faceTuple faceFun at h1
                  simp only [show k0.val + 2 < i.val by omega, ↓reduceDIte] at h1
                  omega
              unfold pTB; dsimp only; rw [hnf]; simp [Rat.mul_zero])]
            have hm1 : mulMono (t.1 ⟨i1.val, by omega⟩) (t.1 ⟨i1.val + 1, by omega⟩) = 1 :=
              mulMono_eq_one (by
                have heq : (⟨i1.val + 1, by omega⟩ : Fin (q' + 4)) = ⟨k0.val + 2, by omega⟩ := Fin.ext (by dsimp [i1])
                rw [heq]; omega)
            have hm2 : mulMono (t.1 ⟨i2.val, by omega⟩) (t.1 ⟨i2.val + 1, by omega⟩) = 1 :=
              mulMono_eq_one (by
                have heq : (⟨i2.val, by omega⟩ : Fin (q' + 4)) = ⟨k0.val + 2, by omega⟩ := Fin.ext (by dsimp [i2])
                rw [heq]; omega)
            have ho1 : aOT (faceTuple i1 t).1 = true := by
              rw [allOddTail_iff]; intro j
              unfold faceTuple faceFun; dsimp only [i1]
              by_cases hjk : j.val + 1 < k0.val
              · simp only [show j.val + 2 < k0.val + 1 by omega, ↓reduceDIte]
                exact hall_other ⟨j.val, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
              · by_cases hje : j.val + 1 = k0.val
                · have hje' : j.val + 2 = k0.val + 1 := by omega
                  simp only [hje', Nat.lt_irrefl, ↓reduceDIte]
                  have hprev := hall_other ⟨k0.val - 1, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
                  dsimp only at hprev
                  have heq1 : (⟨k0.val + 1, by omega⟩ : Fin (q' + 4)) = ⟨k0.val - 1 + 2, by omega⟩ := Fin.ext (by dsimp; try omega)
                  have heq2 : (⟨k0.val + 1 + 1, by omega⟩ : Fin (q' + 4)) = ⟨k0.val + 2, by omega⟩ := Fin.ext (by dsimp; try omega)
                  rw [heq1, heq2]; omega
                · simp only [show ¬ (j.val + 2 < k0.val + 1) by omega, show j.val + 2 ≠ k0.val + 1 by omega, ↓reduceDIte]
                  have heq : (⟨j.val + 2 + 1, by omega⟩ : Fin (q' + 4)) = ⟨j.val + 1 + 2, by omega⟩ := Fin.ext (by dsimp; try omega)
                  rw [heq]; exact hall_other ⟨j.val + 1, by have := j.isLt; omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
            have ho2 : aOT (faceTuple i2 t).1 = true := by
              rw [allOddTail_iff]; intro j
              unfold faceTuple faceFun; dsimp only [i2]
              by_cases hjk : j.val < k0.val
              · simp only [show j.val + 2 < k0.val + 2 by omega, ↓reduceDIte]
                exact hall_other ⟨j.val, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
              · by_cases hje : j.val = k0.val
                · have hje' : j.val + 2 = k0.val + 2 := by omega
                  simp only [hje', Nat.lt_irrefl, ↓reduceDIte]
                  have hnext := hall_other ⟨k0.val + 1, by have := j.isLt; omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
                  dsimp only at hnext
                  have heq2 : (⟨k0.val + 2 + 1, by omega⟩ : Fin (q' + 4)) = ⟨k0.val + 1 + 2, by omega⟩ := Fin.ext (by dsimp; try omega)
                  rw [heq2]; omega
                · simp only [show ¬ (j.val + 2 < k0.val + 2) by omega, show j.val + 2 ≠ k0.val + 2 by omega, ↓reduceDIte]
                  have heq : (⟨j.val + 2 + 1, by omega⟩ : Fin (q' + 4)) = ⟨j.val + 1 + 2, by omega⟩ := Fin.ext (by dsimp; try omega)
                  rw [heq]; exact hall_other ⟨j.val + 1, by have := j.isLt; omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
            have h0_1 : (faceTuple i1 t).1 ⟨0, by omega⟩ = t.1 ⟨0, by omega⟩ := by unfold faceTuple faceFun; simp [i1]
            have h1_1 : (faceTuple i1 t).1 ⟨1, by omega⟩ = t.1 ⟨1, by omega⟩ := by unfold faceTuple faceFun; simp [i1, show 1 < k0.val + 1 by omega]
            have h0_2 : (faceTuple i2 t).1 ⟨0, by omega⟩ = t.1 ⟨0, by omega⟩ := by unfold faceTuple faceFun; simp [i2]
            have h1_2 : (faceTuple i2 t).1 ⟨1, by omega⟩ = t.1 ⟨1, by omega⟩ := by unfold faceTuple faceFun; simp [i2, show 1 < k0.val + 2 by omega]
            unfold pTB; dsimp only
            rw [hm1, hm2, ho1, ho2, h0_1, h1_1, h0_2, h1_2]
            have hs2 : sign i2.val = - sign i1.val := sign_succ (k0.val + 1)
            rw [hs2, Rat.mul_one, Rat.mul_one, Rat.neg_mul, Rat.add_neg_cancel]
        · apply srfZ; intro i
          have hex : ∃ j : Fin (q' + 1), j ≠ k0 ∧ t.1 ⟨j.val + 2, by omega⟩ % 2 = 0 := by
            by_contra hno
            apply hall_other; intro j hj
            by_contra ho; apply hno; exact ⟨j, hj, by omega⟩
          rcases hex with ⟨j, hjk, hjev⟩
          have hjgt : j.val > k0.val := by
            by_contra hle
            have hjlt : j.val < k0.val := by
              have : j.val ≠ k0.val := fun heq => hjk (Fin.ext heq)
              omega
            have := hkprop.2 j hjlt; omega
          have hnf : aOT (faceTuple i t).1 = false := by
            by_contra h
            have ht : aOT (faceTuple i t).1 = true := by cases h' : aOT (faceTuple i t).1 <;> simp_all
            have hall := (allOddTail_iff (faceTuple i t).1).mp ht
            have hi_j : i.val = j.val + 1 ∨ i.val = j.val + 2 := by
              by_contra hnot
              by_cases hilt : i.val < j.val + 1
              · have h1 := hall ⟨j.val - 1, by have := j.isLt; omega⟩
                unfold faceTuple faceFun at h1
                simp only [show ¬ (j.val - 1 + 2 < i.val) by omega, show j.val - 1 + 2 ≠ i.val by omega, ↓reduceDIte] at h1
                have heq : (⟨j.val - 1 + 2 + 1, by omega⟩ : Fin (q' + 4)) = ⟨j.val + 2, by omega⟩ := Fin.ext (by dsimp; try omega)
                rw [heq] at h1; omega
              · have h1 := hall ⟨j.val, by have := j.isLt; have := i.isLt; omega⟩
                unfold faceTuple faceFun at h1
                simp only [show j.val + 2 < i.val by omega, ↓reduceDIte] at h1
                omega
            by_cases hmerge : j.val = k0.val + 1 ∧ i.val = k0.val + 2
            · have h1 := hall ⟨k0.val, by omega⟩
              unfold faceTuple faceFun at h1
              simp only [show k0.val + 2 = i.val by omega, Nat.lt_irrefl, ↓reduceDIte] at h1
              have heq1 : (⟨i.val, by omega⟩ : Fin (q' + 4)) = ⟨k0.val + 2, by omega⟩ := Fin.ext (by dsimp; try omega)
              have heq2 : (⟨i.val + 1, by omega⟩ : Fin (q' + 4)) = ⟨j.val + 2, by omega⟩ := Fin.ext (by dsimp; try omega)
              rw [heq1, heq2] at h1; omega
            · have h1 := hall ⟨k0.val, by omega⟩
              unfold faceTuple faceFun at h1
              simp only [show k0.val + 2 < i.val by omega, ↓reduceDIte] at h1
              omega
          unfold pTB; dsimp only; rw [hnf]; simp [Rat.mul_zero]
theorem phiTilde_bPrime {q n : Nat} (c : Chain (q + 2) n) :
    dP (q + 1) n (pT c) = pT (bp c) := by
  have hlin : ∀ (F G : Chain (q + 2) n → PChain),
      (F chainZero = pZero) → (∀ c1 c2, F (chainAdd c1 c2) = pAdd (F c1) (F c2)) →
      (∀ α c, F (chainSmul α c) = pSmul α (F c)) →
      (G chainZero = pZero) → (∀ c1 c2, G (chainAdd c1 c2) = pAdd (G c1) (G c2)) →
      (∀ α c, G (chainSmul α c) = pSmul α (G c)) →
      (∀ t, F (delta t) = G (delta t)) → F c = G c := by
    intro F G hF0 hFa hFs hG0 hGa hGs hbase
    have hfold_eq : ∀ (l : List (Tuple (q + 2) n)) (acc : Chain (q + 2) n),
        F acc = G acc →
        F (l.foldl (fun a t => chainAdd a (chainSmul (c t) (delta t))) acc) =
        G (l.foldl (fun a t => chainAdd a (chainSmul (c t) (delta t))) acc) := by
      intro l; induction l with
      | nil => intro acc h; exact h
      | cons x xs ih =>
        intro acc h
        apply ih
        rw [hFa, hGa, hFs, hGs, h, hbase x]
    have hc : c = (allTuples (q + 2) n).foldl (fun a t => chainAdd a (chainSmul (c t) (delta t))) chainZero := by
      funext u
      have hfold : ∀ (l : List (Tuple (q + 2) n)) (acc : Chain (q + 2) n),
          l.foldl (fun a t => chainAdd a (chainSmul (c t) (delta t))) acc u =
          l.foldl (fun a t => a + c t * delta t u) (acc u) := by
        intro l; induction l with
        | nil => intro acc; rfl
        | cons x xs ih => intro acc; exact ih (chainAdd acc (chainSmul (c x) (delta x)))
      rw [hfold]
      exact (congrFun (linExt_delta_id c) u).symm
    rw [hc]; exact hfold_eq _ chainZero (by rw [hF0, hG0])
  apply hlin (fun x => dP (q + 1) n (pT x)) (fun x => pT (bp x))
  · rw [phiTilde_zero, dP_zero]
  · intro c1 c2; rw [phiTilde_add, dP_add]
  · intro α x; rw [phiTilde_smul, dP_smul]
  · rw [bPrime_zero, phiTilde_zero]
  · intro c1 c2; rw [bPrime_add, phiTilde_add]
  · intro α x; rw [bPrime_smul, phiTilde_smul]
  intro t
  rw [phiTilde_delta]
  apply Prod.ext
  · funext a; exact phiTilde_bPrime_basis_u t a
  · funext a; exact phiTilde_bPrime_basis_v t a
def sUF (q n a : Nat) : Fin (q + 2) → Nat := fun j =>
  if j.val = 0 then a else if j.val = q + 1 then n - q - a else 1
theorem sumFin_psiUFun (q n a : Nat) (h : a + q ≤ n) : sumFin (sUF q n a) = n := by
  have h0 : sUF q n a ⟨0, Nat.zero_lt_succ (q + 1)⟩ = a := by unfold sUF; simp
  rw [sumFin_succ_first, h0]
  change a + (sumFin (fun i : Fin q => sUF q n a ⟨i.val + 1, by omega⟩) +
    sUF q n a ⟨q + 1, Nat.lt_succ_self (q + 1)⟩) = n
  have hlast : sUF q n a ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ = n - q - a := by
    unfold sUF; simp
  have hmid : sumFin (fun i : Fin q => sUF q n a ⟨i.val + 1, by omega⟩) = q := by
    have h1 : (fun i : Fin q => sUF q n a ⟨i.val + 1, by omega⟩) = fun _ => 1 := by
      funext i; unfold sUF
      have ha : i.val + 1 ≠ 0 := Nat.add_one_ne_zero i.val
      have hb : i.val + 1 ≠ q + 1 := by have := i.isLt; omega
      simp only [ha, hb, ↓reduceIte]
    rw [h1]
    clear h1 hlast h0 h
    induction q with
    | zero => rfl
    | succ m ih => change sumFin (fun _ : Fin m => 1) + 1 = m + 1; rw [ih]
  rw [hlast, hmid]; omega
def sUT (q n a : Nat) (h : a + q ≤ n) : Tuple (q + 1) n :=
  ⟨sUF q n a, sumFin_psiUFun q n a h⟩
def sVF (q' n a : Nat) (i : Fin (q' + 1)) : Fin (q' + 3) → Nat := fun j =>
  if j.val = 0 then a
  else if j.val = q' + 2 then n - q' - 2 - a
  else if j.val = i.val + 1 then 2
  else 1
theorem sumFin_psiVFun (q' n a : Nat) (i : Fin (q' + 1)) (h : a + q' + 2 ≤ n) :
    sumFin (sVF q' n a i) = n := by
  have h0 : sVF q' n a i ⟨0, Nat.zero_lt_succ (q' + 2)⟩ = a := by unfold sVF; simp
  rw [sumFin_succ_first, h0]
  change a + (sumFin (fun j : Fin (q' + 1) => sVF q' n a i ⟨j.val + 1, by omega⟩) +
    sVF q' n a i ⟨q' + 2, Nat.lt_succ_self (q' + 2)⟩) = n
  have hlast : sVF q' n a i ⟨q' + 2, Nat.lt_succ_self (q' + 2)⟩ = n - q' - 2 - a := by
    unfold sVF; simp
  have hmid : sumFin (fun j : Fin (q' + 1) => sVF q' n a i ⟨j.val + 1, by omega⟩) = q' + 2 := by
    have h1 : ∀ j : Fin (q' + 1), sVF q' n a i ⟨j.val + 1, by omega⟩ = if j = i then 2 else 1 := by
      intro j; unfold sVF
      have ha : j.val + 1 ≠ 0 := Nat.add_one_ne_zero j.val
      have hb : j.val + 1 ≠ q' + 2 := by have := j.isLt; omega
      simp only [ha, hb, ↓reduceIte]
      by_cases hji : j = i
      · subst hji; simp
      · have hv : j.val + 1 ≠ i.val + 1 := fun heq => hji (Fin.ext (by omega))
        simp only [hji, hv, ↓reduceIte]
    rw [sumFin_ext h1]
    have hsum_ind : ∀ {m : Nat} (k : Fin m), sumFin (fun j : Fin m => if j = k then 2 else 1) = m + 1 := by
      intro m; induction m with
      | zero => intro k; exact Fin.elim0 k
      | succ m ih =>
        intro k
        change sumFin (fun j : Fin m => if j.castSucc = k then 2 else 1) +
          (if (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = k then 2 else 1) = m + 2
        by_cases hk : k.val < m
        · have hne : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ k := fun heq => by
            have := congrArg Fin.val heq; dsimp at this; omega
          have hcast : (fun j : Fin m => if j.castSucc = k then 2 else 1) =
              (fun j : Fin m => if j = ⟨k.val, hk⟩ then 2 else 1) := by
            funext j; by_cases hj : j.val = k.val
            · have h1 : j.castSucc = k := Fin.ext hj
              have h2 : j = ⟨k.val, hk⟩ := Fin.ext hj
              simp [h2]
            · have h1 : j.castSucc ≠ k := fun heq => hj (congrArg Fin.val heq)
              have h2 : j ≠ ⟨k.val, hk⟩ := fun heq => hj (congrArg Fin.val heq)
              simp [h1, h2]
          rw [hcast, ih ⟨k.val, hk⟩, if_neg hne]
        · have heq : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = k := Fin.ext (by have := k.isLt; dsimp; omega)
          have hones : (fun j : Fin m => if j.castSucc = k then 2 else 1) = fun _ => 1 := by
            funext j
            have hne : j.castSucc ≠ k := fun h => by
              have h1 : j.val = k.val := congrArg Fin.val h
              have := j.isLt; omega
            rw [if_neg hne]
          have hsum1 : ∀ l : Nat, sumFin (fun _ : Fin l => 1) = l := by
            intro l; induction l with
            | zero => rfl
            | succ l ihl => change sumFin (fun _ : Fin l => 1) + 1 = l + 1; rw [ihl]
          rw [hones, hsum1 m, if_pos heq]
    exact hsum_ind i
  rw [hlast, hmid]; omega
def sVT (q' n a : Nat) (i : Fin (q' + 1)) (h : a + q' + 2 ≤ n) : Tuple (q' + 2) n :=
  ⟨sVF q' n a i, sumFin_psiVFun q' n a i h⟩
def sVC (q' n a : Nat) (h : a + q' + 2 ≤ n) : Chain (q' + 2) n :=
  sumChainFin (fun i : Fin (q' + 1) => chainSmul (sign (q' + i.val)) (delta (sVT q' n a i h)))
def sT : (q n : Nat) → PChain → Chain (q + 1) n
  | 0, n, p =>
    sumChainFin (fun a : Fin (n + 1) => chainSmul (p.1 a.val) (delta (sUT 0 n a.val (by omega))))
  | q' + 1, n, p =>
    chainAdd
      (if h1 : q' + 1 ≤ n then
        sumChainFin (fun a : Fin (n - q') => chainSmul (p.1 a.val) (delta (sUT (q' + 1) n a.val (by have := a.isLt; omega))))
       else chainZero)
      (if h2 : q' + 2 ≤ n then
        sumChainFin (fun a : Fin (n - q' - 1) => chainSmul (p.2 a.val) (sVC q' n a.val (by have := a.isLt; omega)))
       else chainZero)
theorem bPrime_psiUTuple (q n a : Nat) (h : a + (q + 1) ≤ n) :
    bp (delta (sUT (q + 1) n a h)) =
      chainAdd
        (chainSmul (mulMono 1 a) (delta (sUT q n (a + 1) (by omega))))
        (chainSmul (sign (q + 1) * mulMono 1 (n - q - 1 - a)) (delta (sUT q n a (by omega)))) := by
  unfold bp; rw [leD]; unfold bpB
  funext u; rw [scfA]
  have hne0 : (⟨0, Nat.zero_lt_succ (q + 1)⟩ : Fin (q + 2)) ≠ ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ := by
    intro heq; have := congrArg Fin.val heq; dsimp at this; omega
  rw [sumRatFin_two ⟨0, Nat.zero_lt_succ (q + 1)⟩ ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ hne0 _ (fun i hi0 hiq => by
    have h1 : i.val ≥ 1 := by by_contra hc; apply hi0; exact Fin.ext (by dsimp; omega)
    have h2 : i.val ≤ q := by by_contra hc; apply hiq; exact Fin.ext (by have := i.isLt; dsimp; omega)
    have he1 : (sUT (q + 1) n a h).1 ⟨i.val, by omega⟩ = 1 := by
      unfold sUT sUF; dsimp only
      have ha : i.val ≠ 0 := by omega
      have hb : i.val ≠ q + 2 := by omega
      simp only [ha, hb, ↓reduceIte]
    have he2 : (sUT (q + 1) n a h).1 ⟨i.val + 1, by omega⟩ = 1 := by
      unfold sUT sUF; dsimp only
      have ha : i.val + 1 ≠ 0 := by omega
      have hb : i.val + 1 ≠ q + 2 := by omega
      simp only [ha, hb, ↓reduceIte]
    change sign i.val * mulMono _ _ * delta _ u = 0
    rw [he1, he2, mulMono_eq_zero (by rfl) (by rfl), Rat.mul_zero, Rat.zero_mul])]
  have hf0 : faceTuple ⟨0, Nat.zero_lt_succ (q + 1)⟩ (sUT (q + 1) n a h) = sUT q n (a + 1) (by omega) := by
    apply Subtype.ext; funext j; unfold faceTuple faceFun sUT sUF; dsimp only
    by_cases hj0 : j.val = 0
    · simp only [hj0, Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (1 : Nat) ≠ q + 2 by omega]
    · simp only [hj0, show ¬ (j.val < 0) by omega, ↓reduceDIte, ↓reduceIte]
      by_cases hjq : j.val = q + 1
      · simp only [hjq, show q + 1 + 1 ≠ 0 by omega, ↓reduceIte]; omega
      · simp only [hjq, show j.val + 1 ≠ 0 by omega, show j.val + 1 ≠ q + 2 by omega, ↓reduceIte]
  have hfq : faceTuple ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ (sUT (q + 1) n a h) = sUT q n a (by omega) := by
    apply Subtype.ext; funext j; unfold faceTuple faceFun sUT sUF; dsimp only
    by_cases hjq : j.val < q + 1
    · simp only [hjq, ↓reduceDIte]
      by_cases hj0 : j.val = 0
      · simp [hj0]
      · simp [hj0, show j.val ≠ q + 2 by omega, show j.val ≠ q + 1 by omega]
    · have hj_eq : j.val = q + 1 := by have := j.isLt; omega
      simp only [hj_eq, Nat.lt_irrefl, ↓reduceDIte, show q + 1 ≠ 0 by omega, show q + 1 ≠ q + 2 by omega,
        show q + 1 + 1 ≠ 0 by omega, ↓reduceIte]
      omega
  have hm0 : mulMono ((sUT (q + 1) n a h).1 ⟨0, by omega⟩) ((sUT (q + 1) n a h).1 ⟨1, by omega⟩) = mulMono 1 a := by
    unfold sUT sUF; dsimp only
    simp only [↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (1 : Nat) ≠ q + 2 by omega]
    exact mulMono_comm a 1
  have hmq : mulMono ((sUT (q + 1) n a h).1 ⟨q + 1, by omega⟩) ((sUT (q + 1) n a h).1 ⟨q + 2, by omega⟩) = mulMono 1 (n - q - 1 - a) := by
    unfold sUT sUF; dsimp only
    simp only [show q + 1 ≠ 0 by omega, show q + 1 ≠ q + 2 by omega, show q + 2 ≠ 0 by omega, ↓reduceIte]
    have heq : n - (q + 1) - a = n - q - 1 - a := by omega
    rw [heq]
  change sign 0 * mulMono _ _ * delta _ u + sign (q + 1) * mulMono _ _ * delta _ u = _
  rw [hf0, hfq, hm0, hmq, sign_zero, Rat.one_mul]; rfl
theorem bPrime_psiVChain (q' n a : Nat) (h : a + q' + 2 ≤ n) :
    bp (sVC q' n a h) =
      chainAdd
        (chainAdd
          (chainSmul (sign q') (delta (sUT q' n (a + 2) (by omega))))
          (chainSmul (- sign q') (delta (sUT q' n a (by omega)))))
        (match q', h with
         | 0, _ => chainZero
         | q'' + 1, h' =>
           chainAdd
             (chainSmul (mulMono 1 a) (sVC q'' n (a + 1) (by omega)))
             (chainSmul (sign (q'' + 1) * mulMono 1 (n - q'' - 3 - a)) (sVC q'' n a (by omega)))) := by
  unfold sVC
  funext u
  rw [bPrime_sumChainFin]
  have hsimp : (sumChainFin fun i : Fin (q' + 1) =>
      bp (chainSmul (sign (q' + i.val)) (delta (sVT q' n a i h)))) u =
      srf fun i : Fin (q' + 1) =>
        srf fun j : Fin (q' + 2) =>
          sign (q' + i.val) * (sign j.val * mulMono ((sVT q' n a i h).1 ⟨j.val, by omega⟩)
            ((sVT q' n a i h).1 ⟨j.val + 1, by omega⟩)) *
          delta (faceTuple j (sVT q' n a i h)) u := by
    rw [scfA]; apply srfE; intro i
    rw [bPrime_smul]; unfold bp; rw [leD]; unfold bpB
    change sign (q' + i.val) * sumChainFin _ u = _
    rw [scfA, ← srfS]
    apply srfE; intro j; unfold chainSmul; rw [← Rat.mul_assoc]
  rw [hsimp]
  cases q' with
  | zero =>
    change (0 + (0 +
      sign (0 + 0) * (sign 0 * mulMono ((sVT 0 n a ⟨0, by omega⟩ h).1 ⟨0, by omega⟩)
        ((sVT 0 n a ⟨0, by omega⟩ h).1 ⟨1, by omega⟩)) *
        delta (faceTuple ⟨0, by omega⟩ (sVT 0 n a ⟨0, by omega⟩ h)) u +
      sign (0 + 0) * (sign 1 * mulMono ((sVT 0 n a ⟨0, by omega⟩ h).1 ⟨1, by omega⟩)
        ((sVT 0 n a ⟨0, by omega⟩ h).1 ⟨2, by omega⟩)) *
        delta (faceTuple ⟨1, by omega⟩ (sVT 0 n a ⟨0, by omega⟩ h)) u)) = _
    rw [Rat.zero_add, Rat.zero_add]
    have hf0 : faceTuple ⟨0, by omega⟩ (sVT 0 n a ⟨0, by omega⟩ h) = sUT 0 n (a + 2) (by omega) := by
      apply Subtype.ext; funext k; unfold faceTuple faceFun sVT sVF sUT sUF; dsimp only
      by_cases hk : k.val = 0
      · simp [hk]
      · have hk1 : k.val = 1 := by have := k.isLt; omega
        simp [hk1]; omega
    have hf1 : faceTuple ⟨1, by omega⟩ (sVT 0 n a ⟨0, by omega⟩ h) = sUT 0 n a (by omega) := by
      apply Subtype.ext; funext k; unfold faceTuple faceFun sVT sVF sUT sUF; dsimp only
      by_cases hk : k.val = 0
      · simp [hk]
      · have hk1 : k.val = 1 := by have := k.isLt; omega
        simp [hk1]; omega
    have hm0 : mulMono ((sVT 0 n a ⟨0, by omega⟩ h).1 ⟨0, by omega⟩)
        ((sVT 0 n a ⟨0, by omega⟩ h).1 ⟨1, by omega⟩) = 1 := by
      unfold sVT sVF; dsimp only; simp only [show (1 : Nat) ≠ 0 by omega, show (1 : Nat) ≠ 2 by omega, ↓reduceIte]
      exact mulMono_eq_one (by omega)
    have hm1 : mulMono ((sVT 0 n a ⟨0, by omega⟩ h).1 ⟨1, by omega⟩)
        ((sVT 0 n a ⟨0, by omega⟩ h).1 ⟨2, by omega⟩) = 1 := by
      unfold sVT sVF; dsimp only; simp only [show (1 : Nat) ≠ 0 by omega, show (1 : Nat) ≠ 2 by omega, ↓reduceIte]
      exact mulMono_eq_one (by omega)
    rw [hf0, hf1, hm0, hm1]
    have hs0 : sign 0 = 1 := rfl
    have hs1 : sign 1 = -1 := rfl
    unfold chainAdd chainSmul chainZero
    simp only [Nat.add_zero, hs0, hs1, Rat.one_mul, Rat.mul_one, Rat.add_zero]
  | succ q'' =>
    let F : Fin (q'' + 2) → Fin (q'' + 3) → Rat := fun i j =>
      sign (q'' + 1 + i.val) * (sign j.val * mulMono ((sVT (q'' + 1) n a i h).1 ⟨j.val, by omega⟩)
        ((sVT (q'' + 1) n a i h).1 ⟨j.val + 1, by omega⟩)) *
      delta (faceTuple j (sVT (q'' + 1) n a i h)) u
    change srf (fun i => srf (F i)) = _
    have hsplit_j : ∀ i : Fin (q'' + 2),
        srf (F i) = (F i ⟨0, by omega⟩ + F i ⟨q'' + 2, by omega⟩) +
          srf (fun k : Fin (q'' + 1) => F i ⟨k.val + 1, by omega⟩) := by
      intro i
      change srf (fun j : Fin (q'' + 2) => F i j.castSucc) + F i ⟨q'' + 2, by omega⟩ = _
      rw [srfSF]
      change F i ⟨0, by omega⟩ + srf (fun k : Fin (q'' + 1) => F i ⟨k.val + 1, by omega⟩) + F i ⟨q'' + 2, by omega⟩ = _
      rw [Rat.add_assoc, Rat.add_comm (srf _) (F i ⟨q'' + 2, by omega⟩), ← Rat.add_assoc]
    rw [srfE hsplit_j, srfA, srfA]
    have hint_zero : srf (fun i : Fin (q'' + 2) =>
        srf (fun k : Fin (q'' + 1) => F i ⟨k.val + 1, by omega⟩)) = 0 := by
      rw [sumRatFin_swap]
      apply srfZ; intro k
      let i1 : Fin (q'' + 2) := ⟨k.val, by have := k.isLt; omega⟩
      let i2 : Fin (q'' + 2) := ⟨k.val + 1, by have := k.isLt; omega⟩
      have hne : i1 ≠ i2 := fun heq => by have := congrArg Fin.val heq; dsimp [i1, i2] at this; omega
      rw [sumRatFin_two i1 i2 hne _ (fun i hi1 hi2 => by
        unfold F; dsimp only
        have h1 : (sVT (q'' + 1) n a i h).1 ⟨k.val + 1, by omega⟩ = 1 := by
          unfold sVT sVF; dsimp only
          have ha : k.val + 1 ≠ 0 := by omega
          have hb : k.val + 1 ≠ q'' + 3 := by have := k.isLt; omega
          have hc : k.val + 1 ≠ i.val + 1 := fun heq => hi1 (Fin.ext (by dsimp [i1]; omega))
          simp only [ha, hb, hc, ↓reduceIte]
        have h2 : (sVT (q'' + 1) n a i h).1 ⟨k.val + 2, by omega⟩ = 1 := by
          unfold sVT sVF; dsimp only
          have ha : k.val + 2 ≠ 0 := by omega
          have hb : k.val + 2 ≠ q'' + 3 := by have := k.isLt; omega
          have hc : k.val + 2 ≠ i.val + 1 := fun heq => hi2 (Fin.ext (by dsimp [i2]; omega))
          simp only [ha, hb, hc, ↓reduceIte]
        rw [h1, h2, mulMono_eq_zero (by rfl) (by rfl), Rat.mul_zero, Rat.mul_zero, Rat.zero_mul])]
      unfold F; dsimp only [i1, i2]
      have hft : faceTuple ⟨k.val + 1, by omega⟩ (sVT (q'' + 1) n a i1 h) =
          faceTuple ⟨k.val + 1, by omega⟩ (sVT (q'' + 1) n a i2 h) := by
        apply Subtype.ext; funext m; unfold faceTuple faceFun sVT sVF; dsimp only [i1, i2]
        by_cases hm1 : m.val < k.val + 1
        · simp only [hm1, ↓reduceDIte]
          have hc1 : m.val ≠ k.val + 1 := by omega
          have hc2 : m.val ≠ k.val + 1 + 1 := by omega
          simp only [hc1, hc2, ↓reduceIte]
        · by_cases hm2 : m.val = k.val + 1
          · simp only [hm2, Nat.lt_irrefl, ↓reduceDIte]
            have ha1 : k.val + 1 ≠ 0 := by omega
            have hb1 : k.val + 1 ≠ q'' + 3 := by have := k.isLt; omega
            have ha2 : k.val + 1 + 1 ≠ 0 := by omega
            have hb2 : k.val + 1 + 1 ≠ q'' + 3 := by have := k.isLt; omega
            have hc1 : k.val + 1 ≠ k.val + 1 + 1 := by omega
            have hc2 : k.val + 1 + 1 ≠ k.val + 1 := by omega
            simp only [ha1, hb1, ha2, hb2, hc1, hc2, ↓reduceIte]
          · simp only [hm1, hm2, ↓reduceDIte]
            have hc1 : m.val + 1 ≠ k.val + 1 := by omega
            have hc2 : m.val + 1 ≠ k.val + 1 + 1 := by omega
            simp only [hc1, hc2, ↓reduceIte]
      have hm1 : mulMono ((sVT (q'' + 1) n a i1 h).1 ⟨k.val + 1, by omega⟩)
          ((sVT (q'' + 1) n a i1 h).1 ⟨k.val + 2, by omega⟩) = 1 := by
        unfold sVT sVF; dsimp only [i1]
        have ha : k.val + 1 ≠ 0 := by omega
        have hb : k.val + 1 ≠ q'' + 3 := by have := k.isLt; omega
        simp only [ha, hb, ↓reduceIte]; exact mulMono_eq_one (by omega)
      have hm2 : mulMono ((sVT (q'' + 1) n a i2 h).1 ⟨k.val + 1, by omega⟩)
          ((sVT (q'' + 1) n a i2 h).1 ⟨k.val + 2, by omega⟩) = 1 := by
        unfold sVT sVF; dsimp only [i2]
        have ha : k.val + 2 ≠ 0 := by omega
        have hb : k.val + 2 ≠ q'' + 3 := by have := k.isLt; omega
        simp only [ha, hb, show k.val + 2 = k.val + 1 + 1 by omega, ↓reduceIte]; exact mulMono_eq_one (by omega)
      dsimp only [i1, i2] at hft hm1 hm2
      rw [hft, hm1, hm2]; simp only [Rat.mul_one]
      have hs : sign (q'' + 1 + (k.val + 1)) = - sign (q'' + 1 + k.val) := by
        have heq : q'' + 1 + (k.val + 1) = (q'' + 1 + k.val) + 1 := by omega
        rw [heq, sign_succ]
      rw [hs, Rat.neg_mul, Rat.neg_mul, Rat.add_neg_cancel]
    rw [hint_zero, Rat.add_zero]
    have hj0_eq : srf (fun i : Fin (q'' + 2) => F i ⟨0, by omega⟩) =
        sign (q'' + 1) * delta (sUT (q'' + 1) n (a + 2) (by omega)) u +
        mulMono 1 a * sVC q'' n (a + 1) (by omega) u := by
      rw [srfSF]
      congr 1
      · unfold F; dsimp only
        have hf : faceTuple ⟨0, by omega⟩ (sVT (q'' + 1) n a ⟨0, by omega⟩ h) =
            sUT (q'' + 1) n (a + 2) (by omega) := by
          apply Subtype.ext; funext m; unfold faceTuple faceFun sVT sVF sUT sUF; dsimp only
          by_cases hm0 : m.val = 0
          · simp [hm0]
          · simp only [hm0, show ¬ (m.val < 0) by omega, ↓reduceDIte, ↓reduceIte]
            by_cases hmq : m.val = q'' + 2
            · simp only [hmq, show q'' + 2 + 1 ≠ 0 by omega, ↓reduceIte]; omega
            · simp only [hmq, show m.val + 1 ≠ 0 by omega, show m.val + 1 ≠ q'' + 3 by omega, show m.val + 1 ≠ 0 + 1 by omega, ↓reduceIte]
        have hm : mulMono ((sVT (q'' + 1) n a ⟨0, by omega⟩ h).1 ⟨0, by omega⟩)
            ((sVT (q'' + 1) n a ⟨0, by omega⟩ h).1 ⟨1, by omega⟩) = 1 := by
          unfold sVT sVF; dsimp only
          simp only [show (1 : Nat) ≠ 0 by omega, show (1 : Nat) ≠ q'' + 3 by omega, Nat.zero_add, ↓reduceIte]
          exact mulMono_eq_one (by omega)
        have hs0' : sign (q'' + 1 + 0) = sign (q'' + 1) := rfl
        rw [hf, hm, sign_zero, Rat.one_mul, Rat.mul_one, hs0']
      · unfold sVC; rw [scfA, ← srfS]
        apply srfE; intro k; unfold F chainSmul; dsimp only
        have hf : faceTuple ⟨0, by omega⟩ (sVT (q'' + 1) n a ⟨k.val + 1, by omega⟩ h) =
            sVT q'' n (a + 1) k (by omega) := by
          apply Subtype.ext; funext m; unfold faceTuple faceFun sVT sVF; dsimp only
          by_cases hm0 : m.val = 0
          · simp [hm0]
          · simp only [hm0, show ¬ (m.val < 0) by omega, ↓reduceDIte, ↓reduceIte]
            by_cases hmq : m.val = q'' + 2
            · simp only [hmq, show q'' + 2 + 1 ≠ 0 by omega, ↓reduceIte]; omega
            · simp only [hmq, show m.val + 1 ≠ 0 by omega, show m.val + 1 ≠ q'' + 3 by omega, ↓reduceIte]
              by_cases hmk : m.val = k.val + 1
              · simp [hmk]
              · simp [hmk]
        have hm : mulMono ((sVT (q'' + 1) n a ⟨k.val + 1, by omega⟩ h).1 ⟨0, by omega⟩)
            ((sVT (q'' + 1) n a ⟨k.val + 1, by omega⟩ h).1 ⟨1, by omega⟩) = mulMono 1 a := by
          unfold sVT sVF; dsimp only
          simp only [↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (1 : Nat) ≠ q'' + 3 by omega,
            show (1 : Nat) ≠ k.val + 1 + 1 by omega]
          exact mulMono_comm a 1
        have hs : sign (q'' + 1 + (k.val + 1)) = sign (q'' + k.val) := by
          have heq : q'' + 1 + (k.val + 1) = (q'' + k.val) + 2 := by omega
          rw [heq, sign_succ, sign_succ, Rat.neg_neg]
        rw [hf, hm, hs, sign_zero, Rat.one_mul, Rat.mul_comm (sign (q'' + k.val)) (mulMono 1 a), Rat.mul_assoc]
    have hjq_eq : srf (fun i : Fin (q'' + 2) => F i ⟨q'' + 2, by omega⟩) =
        sign (q'' + 1) * mulMono 1 (n - q'' - 3 - a) * sVC q'' n a (by omega) u +
        (- sign (q'' + 1)) * delta (sUT (q'' + 1) n a (by omega)) u := by
      change srf (fun k : Fin (q'' + 1) => F k.castSucc ⟨q'' + 2, by omega⟩) +
        F ⟨q'' + 1, by omega⟩ ⟨q'' + 2, by omega⟩ = _
      congr 1
      · unfold sVC; rw [scfA, ← srfS]
        apply srfE; intro k; unfold F chainSmul; dsimp only
        have hf : faceTuple ⟨q'' + 2, by omega⟩ (sVT (q'' + 1) n a k.castSucc h) =
            sVT q'' n a k (by omega) := by
          apply Subtype.ext; funext m; unfold faceTuple faceFun sVT sVF; dsimp only
          by_cases hmq : m.val < q'' + 2
          · simp only [hmq, ↓reduceDIte]
            have hne1 : m.val ≠ q'' + 2 := by omega
            have hne2 : m.val ≠ q'' + 3 := by omega
            by_cases hm0 : m.val = 0
            · simp [hm0]
            · simp [hm0, hne1, hne2]
          · have hme : m.val = q'' + 2 := by have := m.isLt; omega
            simp only [hme, Nat.lt_irrefl, ↓reduceDIte, show q'' + 2 ≠ 0 by omega,
              show q'' + 2 ≠ q'' + 3 by omega, show q'' + 2 ≠ k.castSucc.val + 1 by have := k.isLt; change q'' + 2 ≠ k.val + 1; omega,
              show q'' + 2 + 1 ≠ 0 by omega, ↓reduceIte]
            omega
        have hm : mulMono ((sVT (q'' + 1) n a k.castSucc h).1 ⟨q'' + 2, by omega⟩)
            ((sVT (q'' + 1) n a k.castSucc h).1 ⟨q'' + 3, by omega⟩) = mulMono 1 (n - q'' - 3 - a) := by
          unfold sVT sVF; dsimp only
          have hne_k : q'' + 2 ≠ k.castSucc.val + 1 := by have := k.isLt; change q'' + 2 ≠ k.val + 1; omega
          simp only [show q'' + 2 ≠ 0 by omega, show q'' + 2 ≠ q'' + 3 by omega,
            hne_k, show q'' + 3 ≠ 0 by omega, ↓reduceIte]
          have heq : n - (q'' + 1) - 2 - a = n - q'' - 3 - a := by omega
          rw [heq]
        have hs : sign (q'' + 1 + k.val) * sign (q'' + 2) = sign (q'' + 1) * sign (q'' + k.val) := by
          have heq1 : q'' + 1 + k.val = (q'' + k.val) + 1 := by omega
          rw [heq1, sign_succ, sign_succ, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, Rat.mul_comm]
        change sign (q'' + 1 + k.val) * (sign (q'' + 2) * mulMono _ _) * delta _ u = _
        rw [hf, hm, ← Rat.mul_assoc (sign (q'' + 1 + k.val)), hs]
        rw [Rat.mul_assoc (sign (q'' + 1)), Rat.mul_comm (sign (q'' + k.val)) (mulMono 1 (n - q'' - 3 - a)),
          ← Rat.mul_assoc (sign (q'' + 1)), Rat.mul_assoc]
      · unfold F; dsimp only
        have hf : faceTuple ⟨q'' + 2, by omega⟩ (sVT (q'' + 1) n a ⟨q'' + 1, by omega⟩ h) =
            sUT (q'' + 1) n a (by omega) := by
          apply Subtype.ext; funext m; unfold faceTuple faceFun sVT sVF sUT sUF; dsimp only
          by_cases hmq : m.val < q'' + 2
          · simp only [hmq, ↓reduceDIte]
            by_cases hm0 : m.val = 0
            · simp [hm0]
            · simp [hm0, show m.val ≠ q'' + 3 by omega, show m.val ≠ q'' + 2 by omega]
          · have hme : m.val = q'' + 2 := by have := m.isLt; omega
            simp only [hme, Nat.lt_irrefl, ↓reduceDIte, show q'' + 2 ≠ 0 by omega,
              show q'' + 2 ≠ q'' + 3 by omega, show q'' + 2 + 1 ≠ 0 by omega, ↓reduceIte]
            omega
        have hm : mulMono ((sVT (q'' + 1) n a ⟨q'' + 1, by omega⟩ h).1 ⟨q'' + 2, by omega⟩)
            ((sVT (q'' + 1) n a ⟨q'' + 1, by omega⟩ h).1 ⟨q'' + 3, by omega⟩) = 1 := by
          unfold sVT sVF; dsimp only
          simp only [show q'' + 2 ≠ 0 by omega, show q'' + 2 ≠ q'' + 3 by omega,
            show q'' + 3 ≠ 0 by omega, ↓reduceIte]
          exact mulMono_eq_one (by omega)
        have hs : sign (q'' + 1 + (q'' + 1)) * sign (q'' + 2) = - sign (q'' + 1) := by
          rw [sign_add, sign_mul_self, Rat.one_mul, sign_succ]
        rw [hf, hm, Rat.mul_one, hs]
    rw [hj0_eq, hjq_eq]
    unfold chainAdd chainSmul; dsimp only
    have hre : ∀ x1 y1 x2 y2 : Rat, (x1 + y1) + (x2 + y2) = (x1 + y2) + (y1 + x2) := fun x1 y1 x2 y2 => by
      rw [Rat.add_assoc, ← Rat.add_assoc y1 x2 y2, Rat.add_comm (y1 + x2) y2, ← Rat.add_assoc]
    exact hre _ _ _ _
theorem bPrime_psiTilde (q n : Nat) (p : PChain) :
    bp (sT (q + 1) n p) = sT q n (dP (q + 1) n p) := by
  funext u
  have hshift1 : ∀ (m : Nat) (f : Nat → Rat),
      srf (fun a : Fin m => f a.val) =
      srf (fun a : Fin (m + 1) => if a.val ≥ 1 then f (a.val - 1) else 0) := by
    intro m f
    rw [srfSF]; simp only [show ¬ (0 ≥ 1) by omega, ↓reduceIte, Rat.zero_add]
    apply srfE; intro a; simp only [show a.val + 1 ≥ 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
  have hshift2 : ∀ (m : Nat) (f : Nat → Rat),
      srf (fun a : Fin m => f a.val) =
      srf (fun a : Fin (m + 2) => if a.val ≥ 2 then f (a.val - 2) else 0) := by
    intro m f
    rw [srfSF]; simp only [show ¬ (0 ≥ 2) by omega, ↓reduceIte, Rat.zero_add]
    rw [srfSF]; simp only [show ¬ (1 ≥ 2) by omega, ↓reduceIte, Rat.zero_add]
    apply srfE; intro a; simp only [show a.val + 1 + 1 ≥ 2 by omega, ↓reduceIte]
    have heq : a.val + 1 + 1 - 2 = a.val := by omega
    rw [heq]
  have hpad : ∀ (m k : Nat) (f : Nat → Rat),
      srf (fun a : Fin m => f a.val) =
      srf (fun a : Fin (m + k) => if a.val < m then f a.val else 0) := by
    intro m k f
    induction k with
    | zero =>
      apply srfE; intro a; rw [if_pos a.isLt]
    | succ k ih =>
      rw [ih]
      change srf (fun a : Fin (m + k) => if a.val < m then f a.val else 0) =
        srf (fun a : Fin (m + k) => if a.val < m then f a.val else 0) +
        (if m + k < m then f (m + k) else 0)
      rw [if_neg (by omega), Rat.add_zero]
  unfold sT
  rw [bPrime_add]
  have hU_lhs : (bp (if h1 : q + 1 ≤ n then
      sumChainFin (fun a : Fin (n - q) => chainSmul (p.1 a.val) (delta (sUT (q + 1) n a.val (by have := a.isLt; omega))))
      else chainZero)) u =
      if h1 : q ≤ n then
        srf (fun a : Fin (n - q + 1) =>
          ((if a.val ≥ 1 then mulMono 1 (a.val - 1) * p.1 (a.val - 1) else 0) +
           (if a.val + q + 1 ≤ n then sign (q + 1) * mulMono 1 (n - q - 1 - a.val) * p.1 a.val else 0)) *
          delta (sUT q n a.val (by have := a.isLt; omega)) u)
      else 0 := by
    by_cases h1 : q + 1 ≤ n
    · have h0 : q ≤ n := by omega
      rw [dif_pos h1, dif_pos h0, bPrime_sumChainFin, scfA]
      have hterm : ∀ a : Fin (n - q),
          bp (chainSmul (p.1 a.val) (delta (sUT (q + 1) n a.val (by have := a.isLt; omega)))) u =
          p.1 a.val * mulMono 1 a.val * delta (sUT q n (a.val + 1) (by have := a.isLt; omega)) u +
          p.1 a.val * (sign (q + 1) * mulMono 1 (n - q - 1 - a.val)) * delta (sUT q n a.val (by have := a.isLt; omega)) u := by
        intro a
        rw [bPrime_smul, bPrime_psiUTuple]
        unfold chainSmul chainAdd
        rw [Rat.mul_add, ← Rat.mul_assoc, ← Rat.mul_assoc]
      rw [srfE hterm, srfA]
      have hlen1 : n - q + 1 = n - q + 1 := rfl
      have hs1 := hshift1 (n - q) (fun b =>
        if hb : b + q + 1 ≤ n then p.1 b * mulMono 1 b * delta (sUT q n (b + 1) (by omega)) u else 0)
      have hs2 := hpad (n - q) 1 (fun b =>
        if hb : b + q + 1 ≤ n then p.1 b * (sign (q + 1) * mulMono 1 (n - q - 1 - b)) * delta (sUT q n b (by omega)) u else 0)
      have heq1 : srf (fun a : Fin (n - q) =>
          p.1 a.val * mulMono 1 a.val * delta (sUT q n (a.val + 1) (by have := a.isLt; omega)) u) =
          srf (fun a : Fin (n - q + 1) =>
            (if a.val ≥ 1 then mulMono 1 (a.val - 1) * p.1 (a.val - 1) else 0) *
            delta (sUT q n a.val (by have := a.isLt; omega)) u) := by
        have h' : srf (fun a : Fin (n - q) =>
            p.1 a.val * mulMono 1 a.val * delta (sUT q n (a.val + 1) (by have := a.isLt; omega)) u) =
            srf (fun a : Fin (n - q) =>
              if hb : a.val + q + 1 ≤ n then p.1 a.val * mulMono 1 a.val * delta (sUT q n (a.val + 1) (by omega)) u else 0) := by
          apply srfE; intro a; rw [dif_pos (by have := a.isLt; omega)]
        rw [h', hs1]; apply srfE; intro a
        by_cases ha : a.val ≥ 1
        · rw [if_pos ha, if_pos ha, dif_pos (by have := a.isLt; omega)]
          have ht : sUT q n (a.val - 1 + 1) (by have := a.isLt; omega) = sUT q n a.val (by have := a.isLt; omega) := by
            apply Subtype.ext; funext j; unfold sUT sUF; dsimp only
            by_cases hj : j.val = 0
            · simp [hj]; omega
            · by_cases hjq : j.val = q + 1
              · simp [hjq]; omega
              · simp [hj, hjq]
          rw [ht, Rat.mul_comm (p.1 (a.val - 1)) (mulMono 1 (a.val - 1))]
        · rw [if_neg ha, if_neg ha, Rat.zero_mul]
      have heq2 : srf (fun a : Fin (n - q) =>
          p.1 a.val * (sign (q + 1) * mulMono 1 (n - q - 1 - a.val)) * delta (sUT q n a.val (by have := a.isLt; omega)) u) =
          srf (fun a : Fin (n - q + 1) =>
            (if a.val + q + 1 ≤ n then sign (q + 1) * mulMono 1 (n - q - 1 - a.val) * p.1 a.val else 0) *
            delta (sUT q n a.val (by have := a.isLt; omega)) u) := by
        have h' : srf (fun a : Fin (n - q) =>
            p.1 a.val * (sign (q + 1) * mulMono 1 (n - q - 1 - a.val)) * delta (sUT q n a.val (by have := a.isLt; omega)) u) =
            srf (fun a : Fin (n - q) =>
              if hb : a.val + q + 1 ≤ n then p.1 a.val * (sign (q + 1) * mulMono 1 (n - q - 1 - a.val)) * delta (sUT q n a.val (by omega)) u else 0) := by
          apply srfE; intro a; rw [dif_pos (by have := a.isLt; omega)]
        rw [h', hs2]; apply srfE; intro a
        by_cases ha : a.val < n - q
        · rw [if_pos ha, dif_pos (by omega), if_pos (by omega), Rat.mul_comm (p.1 a.val)]
        · rw [if_neg ha, if_neg (by omega), Rat.zero_mul]
      rw [heq1, heq2, ← srfA]
      apply srfE; intro a; exact (Rat.add_mul _ _ _).symm
    · rw [dif_neg h1, bPrime_zero]
      by_cases h0 : q ≤ n
      · rw [dif_pos h0]
        symm; apply srfZ; intro a
        have ha0 : a.val = 0 := by have := a.isLt; omega
        rw [if_neg (by omega), if_neg (by omega), Rat.add_zero, Rat.zero_mul]
      · rw [dif_neg h0]; rfl
  cases q with
  | zero =>
    unfold chainAdd
    dsimp only at hU_lhs ⊢
    rw [hU_lhs, dif_pos (Nat.zero_le n)]
    have hV_lhs : (bp (if h2 : 0 + 2 ≤ n then
        sumChainFin (fun a : Fin (n - 0 - 1) => chainSmul (p.2 a.val) (sVC 0 n a.val (by have := a.isLt; omega)))
        else chainZero)) u =
        srf (fun a : Fin (n + 1) =>
          ((if a.val ≥ 2 then sign 0 * p.2 (a.val - 2) else 0) -
           (if a.val + 2 ≤ n then sign 0 * p.2 a.val else 0)) *
          delta (sUT 0 n a.val (by have := a.isLt; omega)) u) := by
      by_cases h2 : 0 + 2 ≤ n
      · rw [dif_pos h2, bPrime_sumChainFin, scfA]
        have hterm : ∀ a : Fin (n - 0 - 1),
            bp (chainSmul (p.2 a.val) (sVC 0 n a.val (by have := a.isLt; omega))) u =
            p.2 a.val * sign 0 * delta (sUT 0 n (a.val + 2) (by have := a.isLt; omega)) u +
            -(p.2 a.val * sign 0 * delta (sUT 0 n a.val (by have := a.isLt; omega)) u) := by
          intro a
          rw [bPrime_smul, bPrime_psiVChain]
          unfold chainSmul chainAdd chainZero; dsimp only
          rw [Rat.add_zero, Rat.mul_add, ← Rat.mul_assoc, ← Rat.mul_assoc, Rat.mul_neg, Rat.neg_mul]
        rw [srfE hterm, srfA]
        have hlen : (n - 0 - 1) + 2 = n + 1 := by omega
        have hs1 := hshift2 (n - 0 - 1) (fun b =>
          if hb : b + 2 ≤ n then p.2 b * sign 0 * delta (sUT 0 n (b + 2) (by omega)) u else 0)
        have hs2 := hpad (n - 0 - 1) 2 (fun b =>
          if hb : b + 2 ≤ n then -(p.2 b * sign 0 * delta (sUT 0 n b (by omega)) u) else 0)
        have hcast_sum : ∀ {m1 m2 : Nat} (hm : m1 = m2) (g : Nat → Rat),
            srf (fun a : Fin m1 => g a.val) = srf (fun a : Fin m2 => g a.val) := by
          intro m1 m2 hm g; subst hm; rfl
        have heq1 : srf (fun a : Fin (n - 0 - 1) =>
            p.2 a.val * sign 0 * delta (sUT 0 n (a.val + 2) (by have := a.isLt; omega)) u) =
            srf (fun a : Fin (n + 1) =>
              (if a.val ≥ 2 then sign 0 * p.2 (a.val - 2) else 0) *
              delta (sUT 0 n a.val (by have := a.isLt; omega)) u) := by
          have h' : srf (fun a : Fin (n - 0 - 1) =>
              p.2 a.val * sign 0 * delta (sUT 0 n (a.val + 2) (by have := a.isLt; omega)) u) =
              srf (fun a : Fin (n - 0 - 1) =>
                if hb : a.val + 2 ≤ n then p.2 a.val * sign 0 * delta (sUT 0 n (a.val + 2) (by omega)) u else 0) := by
            apply srfE; intro a; rw [dif_pos (by have := a.isLt; omega)]
          rw [h', hs1]; refine (hcast_sum hlen (fun a => if a ≥ 2 then if hb : a - 2 + 2 ≤ n then p.2 (a - 2) * sign 0 * delta (sUT 0 n (a - 2 + 2) (by omega)) u else 0 else 0)).trans ?_
          apply srfE; intro a
          by_cases ha : a.val ≥ 2
          · rw [if_pos ha, if_pos ha, dif_pos (by have := a.isLt; omega)]
            have ht : sUT 0 n (a.val - 2 + 2) (by have := a.isLt; omega) = sUT 0 n a.val (by have := a.isLt; omega) := by
              apply Subtype.ext; funext j; unfold sUT sUF; dsimp only
              by_cases hj : j.val = 0
              · simp [hj]; omega
              · by_cases hj1 : j.val = 1
                · simp [hj1]; omega
                · simp [hj, hj1]
            rw [ht, Rat.mul_comm (p.2 (a.val - 2)) (sign 0)]
          · rw [if_neg ha, if_neg ha, Rat.zero_mul]
        have heq2 : srf (fun a : Fin (n - 0 - 1) =>
            -(p.2 a.val * sign 0 * delta (sUT 0 n a.val (by have := a.isLt; omega)) u)) =
            srf (fun a : Fin (n + 1) =>
              -(if a.val + 2 ≤ n then sign 0 * p.2 a.val else 0) *
              delta (sUT 0 n a.val (by have := a.isLt; omega)) u) := by
          have h' : srf (fun a : Fin (n - 0 - 1) =>
              -(p.2 a.val * sign 0 * delta (sUT 0 n a.val (by have := a.isLt; omega)) u)) =
              srf (fun a : Fin (n - 0 - 1) =>
                if hb : a.val + 2 ≤ n then -(p.2 a.val * sign 0 * delta (sUT 0 n a.val (by omega)) u) else 0) := by
            apply srfE; intro a; rw [dif_pos (by have := a.isLt; omega)]
          rw [h', hs2]; refine (hcast_sum hlen (fun a => if a < n - 0 - 1 then if hb : a + 2 ≤ n then -(p.2 a * sign 0 * delta (sUT 0 n a (by omega)) u) else 0 else 0)).trans ?_
          apply srfE; intro a
          by_cases ha : a.val < n - 0 - 1
          · rw [if_pos ha, dif_pos (by omega), if_pos (by omega), Rat.mul_comm (p.2 a.val) (sign 0), Rat.neg_mul]
          · rw [if_neg ha, if_neg (by omega), Rat.neg_zero, Rat.zero_mul]
        rw [heq1, heq2, ← srfA]
        apply srfE; intro a
        rw [Rat.sub_eq_add_neg, Rat.add_mul]
      · rw [dif_neg h2, bPrime_zero]
        symm; apply srfZ; intro a
        have ha : ¬ (a.val ≥ 2) := by have := a.isLt; omega
        have hb : ¬ (a.val + 2 ≤ n) := by omega
        rw [if_neg ha, if_neg hb, Rat.sub_self, Rat.zero_mul]
    rw [hV_lhs, ← srfA]
    rw [scfA]
    apply srfE; intro a
    unfold chainSmul dP; dsimp only
    have ha_le : a.val + 0 ≤ n := by have := a.isLt; omega
    rw [if_pos ha_le, ← Rat.add_mul, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, ← Rat.add_assoc]
  | succ q'' =>
    unfold chainAdd
    dsimp only at hU_lhs ⊢
    rw [hU_lhs]
    have hV_split : (bp (if h2 : q'' + 1 + 2 ≤ n then
        sumChainFin (fun a : Fin (n - (q'' + 1) - 1) => chainSmul (p.2 a.val) (sVC (q'' + 1) n a.val (by have := a.isLt; omega)))
        else chainZero)) u =
        (if h0 : q'' + 1 ≤ n then
          srf (fun a : Fin (n - q'') =>
            ((if a.val ≥ 2 then sign (q'' + 1) * p.2 (a.val - 2) else 0) -
             (if a.val + (q'' + 1) + 2 ≤ n then sign (q'' + 1) * p.2 a.val else 0)) *
            delta (sUT (q'' + 1) n a.val (by have := a.isLt; omega)) u)
         else 0) +
        (if h1 : q'' + 2 ≤ n then
          srf (fun a : Fin (n - q'' - 1) =>
            ((if a.val ≥ 1 then mulMono 1 (a.val - 1) * p.2 (a.val - 1) else 0) +
             (if a.val + (q'' + 1) + 2 ≤ n then sign (q'' + 1) * mulMono 1 (n - (q'' + 1) - 2 - a.val) * p.2 a.val else 0)) *
            sVC q'' n a.val (by have := a.isLt; omega) u)
         else 0) := by
      have hcast_sum : ∀ {m1 m2 : Nat} (hm : m1 = m2) (g : Nat → Rat),
          srf (fun a : Fin m1 => g a.val) = srf (fun a : Fin m2 => g a.val) := by
        intro m1 m2 hm g; subst hm; rfl
      by_cases h2 : q'' + 1 + 2 ≤ n
      · have h0 : q'' + 1 ≤ n := by omega
        have h1 : q'' + 2 ≤ n := by omega
        rw [dif_pos h2, dif_pos h0, dif_pos h1, bPrime_sumChainFin, scfA]
        have hterm : ∀ a : Fin (n - (q'' + 1) - 1),
            bp (chainSmul (p.2 a.val) (sVC (q'' + 1) n a.val (by have := a.isLt; omega))) u =
            (p.2 a.val * sign (q'' + 1) * delta (sUT (q'' + 1) n (a.val + 2) (by have := a.isLt; omega)) u +
             -(p.2 a.val * sign (q'' + 1) * delta (sUT (q'' + 1) n a.val (by have := a.isLt; omega)) u)) +
            (p.2 a.val * mulMono 1 a.val * sVC q'' n (a.val + 1) (by have := a.isLt; omega) u +
             p.2 a.val * (sign (q'' + 1) * mulMono 1 (n - q'' - 3 - a.val)) * sVC q'' n a.val (by have := a.isLt; omega) u) := by
          intro a
          rw [bPrime_smul, bPrime_psiVChain]
          unfold chainSmul chainAdd; dsimp only
          rw [Rat.mul_add, Rat.mul_add, Rat.mul_add,
            ← Rat.mul_assoc, ← Rat.mul_assoc, ← Rat.mul_assoc, ← Rat.mul_assoc, Rat.mul_neg, Rat.neg_mul]
        rw [srfE hterm, srfA, srfA, srfA]
        congr 1
        ·
          have hlenU : (n - (q'' + 1) - 1) + 2 = n - q'' := by omega
          have hs1 := hshift2 (n - (q'' + 1) - 1) (fun b =>
            if hb : b + q'' + 3 ≤ n then p.2 b * sign (q'' + 1) * delta (sUT (q'' + 1) n (b + 2) (by omega)) u else 0)
          have hs2 := hpad (n - (q'' + 1) - 1) 2 (fun b =>
            if hb : b + q'' + 3 ≤ n then -(p.2 b * sign (q'' + 1) * delta (sUT (q'' + 1) n b (by omega)) u) else 0)
          have heq1 : srf (fun a : Fin (n - (q'' + 1) - 1) =>
              p.2 a.val * sign (q'' + 1) * delta (sUT (q'' + 1) n (a.val + 2) (by have := a.isLt; omega)) u) =
              srf (fun a : Fin (n - q'') =>
                (if a.val ≥ 2 then sign (q'' + 1) * p.2 (a.val - 2) else 0) *
                delta (sUT (q'' + 1) n a.val (by have := a.isLt; omega)) u) := by
            have h' : srf (fun a : Fin (n - (q'' + 1) - 1) =>
                p.2 a.val * sign (q'' + 1) * delta (sUT (q'' + 1) n (a.val + 2) (by have := a.isLt; omega)) u) =
                srf (fun a : Fin (n - (q'' + 1) - 1) =>
                  if hb : a.val + q'' + 3 ≤ n then p.2 a.val * sign (q'' + 1) * delta (sUT (q'' + 1) n (a.val + 2) (by omega)) u else 0) := by
              apply srfE; intro a; rw [dif_pos (by have := a.isLt; omega)]
            rw [h', hs1]; refine (hcast_sum hlenU (fun a => if a ≥ 2 then if hb : a - 2 + q'' + 3 ≤ n then p.2 (a - 2) * sign (q'' + 1) * delta (sUT (q'' + 1) n (a - 2 + 2) (by omega)) u else 0 else 0)).trans ?_; apply srfE; intro a
            by_cases ha : a.val ≥ 2
            · rw [if_pos ha, if_pos ha, dif_pos (by have := a.isLt; omega)]
              have ht : sUT (q'' + 1) n (a.val - 2 + 2) (by have := a.isLt; omega) =
                  sUT (q'' + 1) n a.val (by have := a.isLt; omega) := by
                apply Subtype.ext; funext j; unfold sUT sUF; dsimp only
                by_cases hj : j.val = 0
                · simp [hj]; omega
                · by_cases hjq : j.val = q'' + 2
                  · simp [hjq]; omega
                  · simp [hj, hjq]
              rw [ht, Rat.mul_comm (p.2 (a.val - 2)) (sign (q'' + 1))]
            · rw [if_neg ha, if_neg ha, Rat.zero_mul]
          have heq2 : srf (fun a : Fin (n - (q'' + 1) - 1) =>
              -(p.2 a.val * sign (q'' + 1) * delta (sUT (q'' + 1) n a.val (by have := a.isLt; omega)) u)) =
              srf (fun a : Fin (n - q'') =>
                -(if a.val + (q'' + 1) + 2 ≤ n then sign (q'' + 1) * p.2 a.val else 0) *
                delta (sUT (q'' + 1) n a.val (by have := a.isLt; omega)) u) := by
            have h' : srf (fun a : Fin (n - (q'' + 1) - 1) =>
                -(p.2 a.val * sign (q'' + 1) * delta (sUT (q'' + 1) n a.val (by have := a.isLt; omega)) u)) =
                srf (fun a : Fin (n - (q'' + 1) - 1) =>
                  if hb : a.val + q'' + 3 ≤ n then -(p.2 a.val * sign (q'' + 1) * delta (sUT (q'' + 1) n a.val (by omega)) u) else 0) := by
              apply srfE; intro a; rw [dif_pos (by have := a.isLt; omega)]
            rw [h', hs2]; refine (hcast_sum hlenU (fun a => if a < n - (q'' + 1) - 1 then if hb : a + q'' + 3 ≤ n then -(p.2 a * sign (q'' + 1) * delta (sUT (q'' + 1) n a (by omega)) u) else 0 else 0)).trans ?_; apply srfE; intro a
            by_cases ha : a.val < n - (q'' + 1) - 1
            · rw [if_pos ha, dif_pos (by omega), if_pos (by omega), Rat.mul_comm (p.2 a.val) (sign (q'' + 1)), Rat.neg_mul]
            · rw [if_neg ha, if_neg (by omega), Rat.neg_zero, Rat.zero_mul]
          rw [heq1, heq2, ← srfA]
          apply srfE; intro a; rw [Rat.sub_eq_add_neg, Rat.add_mul]
        ·
          have hlenV : (n - (q'' + 1) - 1) + 1 = n - q'' - 1 := by omega
          have hs1 := hshift1 (n - (q'' + 1) - 1) (fun b =>
            if hb : b + q'' + 3 ≤ n then p.2 b * mulMono 1 b * sVC q'' n (b + 1) (by omega) u else 0)
          have hs2 := hpad (n - (q'' + 1) - 1) 1 (fun b =>
            if hb : b + q'' + 3 ≤ n then p.2 b * (sign (q'' + 1) * mulMono 1 (n - q'' - 3 - b)) * sVC q'' n b (by omega) u else 0)
          have heq1 : srf (fun a : Fin (n - (q'' + 1) - 1) =>
              p.2 a.val * mulMono 1 a.val * sVC q'' n (a.val + 1) (by have := a.isLt; omega) u) =
              srf (fun a : Fin (n - q'' - 1) =>
                (if a.val ≥ 1 then mulMono 1 (a.val - 1) * p.2 (a.val - 1) else 0) *
                sVC q'' n a.val (by have := a.isLt; omega) u) := by
            have h' : srf (fun a : Fin (n - (q'' + 1) - 1) =>
                p.2 a.val * mulMono 1 a.val * sVC q'' n (a.val + 1) (by have := a.isLt; omega) u) =
                srf (fun a : Fin (n - (q'' + 1) - 1) =>
                  if hb : a.val + q'' + 3 ≤ n then p.2 a.val * mulMono 1 a.val * sVC q'' n (a.val + 1) (by omega) u else 0) := by
              apply srfE; intro a; rw [dif_pos (by have := a.isLt; omega)]
            rw [h', hs1]; refine (hcast_sum hlenV (fun a => if a ≥ 1 then if hb : a - 1 + q'' + 3 ≤ n then p.2 (a - 1) * mulMono 1 (a - 1) * sVC q'' n (a - 1 + 1) (by omega) u else 0 else 0)).trans ?_; apply srfE; intro a
            by_cases ha : a.val ≥ 1
            · rw [if_pos ha, if_pos ha, dif_pos (by have := a.isLt; omega)]
              have ht : sVC q'' n (a.val - 1 + 1) (by have := a.isLt; omega) =
                  sVC q'' n a.val (by have := a.isLt; omega) := by
                unfold sVC; congr 1; funext i; congr 1; congr 1
                apply Subtype.ext; funext j; unfold sVT sVF; dsimp only
                by_cases hj0 : j.val = 0
                · simp [hj0]; omega
                · by_cases hjq : j.val = q'' + 2
                  · simp [hjq]; omega
                  · simp [hj0, hjq]
              rw [ht, Rat.mul_comm (p.2 (a.val - 1)) (mulMono 1 (a.val - 1))]
            · rw [if_neg ha, if_neg ha, Rat.zero_mul]
          have heq2 : srf (fun a : Fin (n - (q'' + 1) - 1) =>
              p.2 a.val * (sign (q'' + 1) * mulMono 1 (n - q'' - 3 - a.val)) * sVC q'' n a.val (by have := a.isLt; omega) u) =
              srf (fun a : Fin (n - q'' - 1) =>
                (if a.val + (q'' + 1) + 2 ≤ n then sign (q'' + 1) * mulMono 1 (n - (q'' + 1) - 2 - a.val) * p.2 a.val else 0) *
                sVC q'' n a.val (by have := a.isLt; omega) u) := by
            have h' : srf (fun a : Fin (n - (q'' + 1) - 1) =>
                p.2 a.val * (sign (q'' + 1) * mulMono 1 (n - q'' - 3 - a.val)) * sVC q'' n a.val (by have := a.isLt; omega) u) =
                srf (fun a : Fin (n - (q'' + 1) - 1) =>
                  if hb : a.val + q'' + 3 ≤ n then p.2 a.val * (sign (q'' + 1) * mulMono 1 (n - q'' - 3 - a.val)) * sVC q'' n a.val (by omega) u else 0) := by
              apply srfE; intro a; rw [dif_pos (by have := a.isLt; omega)]
            rw [h', hs2]; refine (hcast_sum hlenV (fun a => if a < n - (q'' + 1) - 1 then if hb : a + q'' + 3 ≤ n then p.2 a * (sign (q'' + 1) * mulMono 1 (n - q'' - 3 - a)) * sVC q'' n a (by omega) u else 0 else 0)).trans ?_; apply srfE; intro a
            by_cases ha : a.val < n - (q'' + 1) - 1
            · rw [if_pos ha, dif_pos (by omega), if_pos (by omega)]
              have heq_sub : n - (q'' + 1) - 2 - a.val = n - q'' - 3 - a.val := by omega
              rw [heq_sub, Rat.mul_comm (p.2 a.val)]
            · rw [if_neg ha, if_neg (by omega), Rat.zero_mul]
          rw [heq1, heq2, ← srfA]
          apply srfE; intro a; exact (Rat.add_mul _ _ _).symm
      · rw [dif_neg h2, bPrime_zero]
        have hU0 : (if h0 : q'' + 1 ≤ n then
            srf (fun a : Fin (n - q'') =>
              ((if a.val ≥ 2 then sign (q'' + 1) * p.2 (a.val - 2) else 0) -
               (if a.val + (q'' + 1) + 2 ≤ n then sign (q'' + 1) * p.2 a.val else 0)) *
              delta (sUT (q'' + 1) n a.val (by have := a.isLt; omega)) u)
           else 0) = 0 := by
          by_cases h0 : q'' + 1 ≤ n
          · rw [dif_pos h0]; apply srfZ; intro a
            rw [if_neg (by have := a.isLt; omega), if_neg (by omega), Rat.sub_self, Rat.zero_mul]
          · rw [dif_neg h0]
        have hV0 : (if h1 : q'' + 2 ≤ n then
            srf (fun a : Fin (n - q'' - 1) =>
              ((if a.val ≥ 1 then mulMono 1 (a.val - 1) * p.2 (a.val - 1) else 0) +
               (if a.val + (q'' + 1) + 2 ≤ n then sign (q'' + 1) * mulMono 1 (n - (q'' + 1) - 2 - a.val) * p.2 a.val else 0)) *
              sVC q'' n a.val (by have := a.isLt; omega) u)
           else 0) = 0 := by
          by_cases h1 : q'' + 2 ≤ n
          · rw [dif_pos h1]; apply srfZ; intro a
            rw [if_neg (by have := a.isLt; omega), if_neg (by omega), Rat.add_zero, Rat.zero_mul]
          · rw [dif_neg h1]
        rw [hU0, hV0, Rat.add_zero]; rfl
    rw [hV_split, ← Rat.add_assoc]
    congr 1
    · by_cases h0 : q'' + 1 ≤ n
      · rw [dif_pos h0, dif_pos h0, dif_pos h0, scfA]
        have hlen : n - (q'' + 1) + 1 = n - q'' := by omega
        have hcast_u : srf (fun a : Fin (n - (q'' + 1) + 1) =>
            ((if a.val ≥ 1 then mulMono 1 (a.val - 1) * p.1 (a.val - 1) else 0) +
             (if a.val + (q'' + 1) + 1 ≤ n then sign (q'' + 1 + 1) * mulMono 1 (n - (q'' + 1) - 1 - a.val) * p.1 a.val else 0)) *
            delta (sUT (q'' + 1) n a.val (by have := a.isLt; omega)) u) =
            srf (fun a : Fin (n - q'') =>
              ((if a.val ≥ 1 then mulMono 1 (a.val - 1) * p.1 (a.val - 1) else 0) +
               (if a.val + (q'' + 1) + 1 ≤ n then sign (q'' + 1 + 1) * mulMono 1 (n - (q'' + 1) - 1 - a.val) * p.1 a.val else 0)) *
              delta (sUT (q'' + 1) n a.val (by have := a.isLt; omega)) u) := by
          have hgen : ∀ {m1 m2 : Nat} (hm : m1 = m2) (g : (a : Nat) → a + (q'' + 1) ≤ n → Rat),
              (h1 : ∀ a : Fin m1, a.val + (q'' + 1) ≤ n) →
              (h2 : ∀ a : Fin m2, a.val + (q'' + 1) ≤ n) →
              srf (fun a : Fin m1 => g a.val (h1 a)) = srf (fun a : Fin m2 => g a.val (h2 a)) := by
            intro m1 m2 hm g h1 h2; subst hm; rfl
          exact hgen hlen (fun a ha =>
            ((if a ≥ 1 then mulMono 1 (a - 1) * p.1 (a - 1) else 0) +
             (if a + (q'' + 1) + 1 ≤ n then sign (q'' + 1 + 1) * mulMono 1 (n - (q'' + 1) - 1 - a) * p.1 a else 0)) *
            delta (sUT (q'' + 1) n a ha) u)
            (fun a => by have := a.isLt; omega) (fun a => by have := a.isLt; omega)
        rw [hcast_u, ← srfA]
        apply srfE; intro a
        unfold chainSmul dP; dsimp only
        have hale : a.val + (q'' + 1) ≤ n := by have := a.isLt; omega
        rw [if_pos hale, ← Rat.add_mul, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, ← Rat.add_assoc]
      · rw [dif_neg h0, dif_neg h0, dif_neg h0, Rat.add_zero]; rfl
    · by_cases h1 : q'' + 2 ≤ n
      · rw [dif_pos h1, dif_pos h1, scfA]
        apply srfE; intro a
        unfold chainSmul dP; dsimp only
        have hale : q'' + 1 ≥ 1 ∧ a.val + (q'' + 1) + 1 ≤ n := by have := a.isLt; omega
        rw [if_pos hale]
      · rw [dif_neg h1, dif_neg h1]; rfl
theorem psiTilde_phiTilde_zero {n : Nat} (c : Chain 1 n) :
    sT 0 n (pT c) = c := by
  funext u
  unfold sT; dsimp only
  rw [scfA]
  have hsum_u : u.1 ⟨0, Nat.zero_lt_succ 1⟩ + u.1 ⟨1, Nat.lt_succ_self 1⟩ = n := by
    have h := u.2; rw [sumFin_succ_first, sumFin_succ_first] at h
    change u.1 ⟨0, Nat.zero_lt_succ 1⟩ + (u.1 ⟨1, Nat.lt_succ_self 1⟩ + 0) = n at h; omega
  have hu : u = sUT 0 n (u.1 ⟨0, Nat.zero_lt_succ 1⟩) (by omega) := by
    apply Subtype.ext; funext j; unfold sUT sUF; dsimp only
    by_cases hj : j.val = 0
    · have h0 : j = ⟨0, Nat.zero_lt_succ 1⟩ := Fin.ext hj
      rw [h0]; simp
    · have h1 : j = ⟨1, Nat.lt_succ_self 1⟩ := Fin.ext (by have := j.isLt; dsimp; omega)
      rw [h1]; simp only [show (1 : Nat) ≠ 0 by omega, Nat.zero_add, ↓reduceIte]; omega
  have hu0_lt : u.1 ⟨0, Nat.zero_lt_succ 1⟩ < n + 1 := by omega
  rw [srf1 ⟨u.1 ⟨0, Nat.zero_lt_succ 1⟩, hu0_lt⟩ _ (fun a ha => by
    unfold chainSmul delta
    have hne : u ≠ sUT 0 n a.val (by have := a.isLt; omega) := by
      intro heq
      have h0 : u.1 ⟨0, Nat.zero_lt_succ 1⟩ = (sUT 0 n a.val (by have := a.isLt; omega)).1 ⟨0, Nat.zero_lt_succ 1⟩ :=
        congrArg (fun x : Tuple 1 n => x.1 ⟨0, Nat.zero_lt_succ 1⟩) heq
      unfold sUT sUF at h0; simp at h0
      exact ha (Fin.ext h0.symm)
    rw [if_neg hne, Rat.mul_zero])]
  unfold chainSmul delta; dsimp only
  rw [if_pos hu, Rat.mul_one]
  unfold pT; dsimp only
  have hterm : ∀ t : Tuple 1 n,
      c t * (pTB t).1 (u.1 ⟨0, Nat.zero_lt_succ 1⟩) = if t = u then c t else 0 := by
    intro t; unfold pTB; dsimp only
    by_cases htu : t = u
    · subst htu; simp
    · have hne0 : u.1 ⟨0, Nat.zero_lt_succ 1⟩ ≠ t.1 ⟨0, Nat.zero_lt_succ 1⟩ := by
        intro heq; apply htu; apply Subtype.ext; funext j
        by_cases hj : j.val = 0
        · have h0 : j = ⟨0, Nat.zero_lt_succ 1⟩ := Fin.ext hj; rw [h0]; exact heq.symm
        · have h1 : j = ⟨1, Nat.lt_succ_self 1⟩ := Fin.ext (by have := j.isLt; dsimp; omega); rw [h1]
          have hs1 : t.1 ⟨0, Nat.zero_lt_succ 1⟩ + t.1 ⟨1, Nat.lt_succ_self 1⟩ = n := by
            have h := t.2; rw [sumFin_succ_first, sumFin_succ_first] at h
            change t.1 ⟨0, Nat.zero_lt_succ 1⟩ + (t.1 ⟨1, Nat.lt_succ_self 1⟩ + 0) = n at h; omega
          omega
      rw [if_neg hne0, if_neg htu, Rat.mul_zero]
  rw [foldl_add_ext (allTuples 1 n) _ _ (fun t _ => hterm t)]
  have hsing := foldl_add_single (allTuples 1 n) (allTuples_nodup 1 n) u (allTuples_mem u) (fun _ => c u)
  have h2 : (allTuples 1 n).foldl (fun acc t => acc + if t = u then c t else 0) 0 =
      (allTuples 1 n).foldl (fun acc t => acc + (if t = u then 1 else 0) * c u) 0 := by
    apply foldl_add_ext; intro t _
    by_cases h : t = u
    · subst h; simp [Rat.one_mul]
    · simp [h, Rat.zero_mul]
  rw [h2, hsing]
theorem chainSmul_one {q n : Nat} (c : Chain q n) : chainSmul 1 c = c := by
  funext u; unfold chainSmul; exact Rat.one_mul (c u)
theorem ccA {q m1 m2 : Nat} (h : m1 = m2) (c1 c2 : Chain q m1) :
    cc h (chainAdd c1 c2) = chainAdd (cc h c1) (cc h c2) := by
  subst h; rfl
theorem castChain_castChain {q m1 m2 m3 : Nat} (h1 : m1 = m2) (h2 : m2 = m3) (c : Chain q m1) :
    cc h2 (cc h1 c) = cc (h1.trans h2) c := by
  subst h1; subst h2; rfl
theorem ccZ {q m1 m2 : Nat} (h : m1 = m2) :
    cc h (chainZero : Chain q m1) = chainZero := by
  subst h; rfl
theorem castChain_apply {q m1 m2 : Nat} (h : m1 = m2) (c : Chain q m1) (u : Tuple q m2) :
    cc h c u = c ⟨u.1, by rw [u.2, h]⟩ := by
  subst h; rfl
theorem sumRatFin_smul_right {m : Nat} (f : Fin m → Rat) (α : Rat) :
    srf f * α = srf (fun i => f i * α) := by
  rw [Rat.mul_comm, ← srfS]; apply srfE; intro i; exact Rat.mul_comm α (f i)
theorem b_zero {q n : Nat} : b (chainZero : Chain (q + 1) n) = chainZero := by
  unfold b; exact leZ _
theorem b_add {q n : Nat} (c1 c2 : Chain (q + 1) n) : b (chainAdd c1 c2) = chainAdd (b c1) (b c2) := by
  unfold b; exact leA _ c1 c2
theorem b_smul {q n : Nat} (α : Rat) (c : Chain (q + 1) n) : b (chainSmul α c) = chainSmul α (b c) := by
  unfold b; exact leS _ α c
theorem rat_one_add_one_ne_zero : ((1 : Rat) + 1) ≠ 0 := by
  intro h
  have h1 : (1 : Rat) = -(1 : Rat) := by
    calc (1 : Rat) = (1 : Rat) + 0 := (Rat.add_zero 1).symm
      _ = (1 : Rat) + ((1 : Rat) + -(1 : Rat)) := by rw [Rat.add_neg_cancel]
      _ = ((1 : Rat) + 1) + -(1 : Rat) := (Rat.add_assoc 1 1 (-1)).symm
      _ = 0 + -(1 : Rat) := by rw [h]
      _ = -(1 : Rat) := Rat.zero_add (-1)
  have h2 := congrArg Rat.num h1
  cases h2
theorem mulAe_mulAe {q m : Nat} (a0 aq1 b0 bq1 : Nat) (c : Chain (q + 1) m) :
    mulAe a0 aq1 (mulAe b0 bq1 c) =
      cc (by omega) (chainSmul (mulMono a0 b0 * mulMono bq1 aq1) (mulAe (a0 + b0) (bq1 + aq1) c)) := by
  unfold mulAe
  rw [lewC, ccS, castChain_linExtW]
  have hsmul_linExtW : ∀ (α : Rat) (f : Tuple (q + 1) m → Chain (q + 1) (a0 + (b0 + m + bq1) + aq1)),
      chainSmul α (lew f c) = lew (fun t => chainSmul α (f t)) c := by
    intro α f; funext u; unfold lew chainSmul
    rw [← foldl_add_smul_left]; apply foldl_add_ext; intro t _
    rw [← Rat.mul_assoc, Rat.mul_comm α (c t), Rat.mul_assoc]
  rw [hsmul_linExtW]
  apply congrFun (linExtW_eq_of_basis _) c
  intro t
  rw [lewS, lewD, ccS, ccD, chainSmul_smul, chainSmul_smul]
  have hadd_eq : aeT a0 aq1 (aeT b0 bq1 t) =
      ⟨(aeT (a0 + b0) (bq1 + aq1) t).1, by rw [(aeT (a0 + b0) (bq1 + aq1) t).2]; omega⟩ := by
    apply Subtype.ext; funext j; unfold aeT aeF; dsimp only
    by_cases hj0 : j.val = 0 <;> by_cases hjq : j.val = q + 1 <;> simp [hj0, hjq] <;> omega
  rw [hadd_eq]
  congr 1
  let x := t.1 ⟨0, Nat.zero_lt_succ (q + 1)⟩
  let y := t.1 ⟨q + 1, Nat.lt_succ_self (q + 1)⟩
  have h0 : (aeT b0 bq1 t).1 ⟨0, Nat.zero_lt_succ (q + 1)⟩ = b0 + x := by
    unfold aeT aeF; simp [x]
  have hq : (aeT b0 bq1 t).1 ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ = y + bq1 := by
    unfold aeT aeF; simp [y]
  rw [h0, hq]
  have h1 : mulMono b0 x * mulMono a0 (b0 + x) = mulMono a0 b0 * mulMono (a0 + b0) x :=
    mulMono_3 a0 b0 x
  have h2 : mulMono y bq1 * mulMono (y + bq1) aq1 = mulMono bq1 aq1 * mulMono y (bq1 + aq1) := by
    rw [← mulMono_3 y bq1 aq1, Rat.mul_comm]
  have hre : ∀ u1 u2 v1 v2 : Rat, (u1 * v1) * (u2 * v2) = (u1 * u2) * (v1 * v2) := fun u1 u2 v1 v2 => by
    rw [Rat.mul_assoc, ← Rat.mul_assoc v1 u2 v2, Rat.mul_comm v1 u2, Rat.mul_assoc u2 v1 v2, ← Rat.mul_assoc]
  rw [hre (mulMono b0 x) (mulMono a0 (b0 + x)) (mulMono y bq1) (mulMono (y + bq1) aq1), h1, h2]
  exact hre (mulMono a0 b0) (mulMono bq1 aq1) (mulMono (a0 + b0) x) (mulMono y (bq1 + aq1))
theorem mulAe_stripEnds {q n : Nat} (t : Tuple (q + 1) n) :
    cc (by have := sumFin_stripEndsFun t.1; rw [t.2] at this; omega)
      (mulAe (t.1 ⟨0, Nat.zero_lt_succ (q + 1)⟩) (t.1 ⟨q + 1, Nat.lt_succ_self (q + 1)⟩)
        (delta (seT t))) = delta t := by
  unfold mulAe
  rw [lewD, ccS, ccD]
  have h0 : (seT t).1 ⟨0, Nat.zero_lt_succ (q + 1)⟩ = 0 := by
    unfold seT seF; simp
  have hq : (seT t).1 ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ = 0 := by
    unfold seT seF; simp
  rw [h0, hq, mulMono_zero_right, mulMono_zero_left, Rat.mul_one]
  have h1c : ∀ (x : Chain (q + 1) n), chainSmul 1 x = x := fun x => by funext u; unfold chainSmul; exact Rat.one_mul (x u)
  rw [h1c]
  apply congrArg delta; apply Subtype.ext; funext j; unfold aeT aeF seT seF; dsimp only
  by_cases hj0 : j.val = 0
  · have h : j = ⟨0, Nat.zero_lt_succ (q + 1)⟩ := Fin.ext hj0
    rw [h]; simp
  · by_cases hjq : j.val = q + 1
    · have h : j = ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ := Fin.ext hjq
      rw [h]; simp
    · simp only [hj0, hjq, or_self, ↓reduceIte]; omega
theorem stripEndsTuple_addEndsTuple {q m : Nat} (a0 aq1 : Nat) (t : Tuple (q + 1) m) :
    seT (aeT a0 aq1 t) =
      ⟨(seT t).1, by
        have hfun : seF (aeT a0 aq1 t).1 = seF t.1 := by
          funext j; unfold seF aeT aeF; dsimp only
          by_cases hj0 : j.val = 0
          · simp [hj0]
          · by_cases hjq : j.val = q + 1
            · simp [hjq]
            · simp only [hj0, hjq, or_self, ↓reduceIte]; omega
        rw [hfun]; exact (seT t).2⟩ := by
  apply Subtype.ext; funext j; unfold seT seF aeT aeF; dsimp only
  by_cases hj0 : j.val = 0
  · simp [hj0]
  · by_cases hjq : j.val = q + 1
    · simp [hjq]
    · simp only [hj0, hjq, or_self, ↓reduceIte]; omega
theorem mulAe_psiTilde_phiTilde_stripEnds {q n : Nat} (t : Tuple (q + 1) n) :
    cc (by have := sumFin_stripEndsFun t.1; rw [t.2] at this; omega)
      (mulAe (t.1 ⟨0, Nat.zero_lt_succ (q + 1)⟩) (t.1 ⟨q + 1, Nat.lt_succ_self (q + 1)⟩)
        (sT q _ (pT (delta (seT t))))) =
      sT q n (pT (delta t)) := by
  have hst := sumFin_stripEndsFun t.1
  rw [t.2] at hst
  let a0 := t.1 ⟨0, Nat.zero_lt_succ (q + 1)⟩
  let aq1 := t.1 ⟨q + 1, Nat.lt_succ_self (q + 1)⟩
  let m := sumFin (seF t.1)
  have hm_eq : a0 + m + aq1 = n := hst
  have hodd_mid : aOM (seT t).1 = aOM t.1 := by
    unfold aOM; congr 1; funext i
    unfold seT seF; dsimp only
    have ha : i.val + 1 ≠ 0 := Nat.add_one_ne_zero i.val
    have hb : i.val + 1 ≠ q + 1 := by have := i.isLt; omega
    simp only [ha, hb, or_self, ↓reduceIte]
  have hs0 : (seT t).1 ⟨0, Nat.zero_lt_succ (q + 1)⟩ = 0 := by
    unfold seT seF; simp
  have hmulAe_u : ∀ (q0 : Nat) (h1 : q0 ≤ m) (h2 : a0 + q0 ≤ n) (heq_q : q0 = q),
      cc (by omega)
        (mulAe a0 aq1 (delta (sUT q m 0 (by omega)))) =
      chainSmul (mulMono (m - q) aq1) (delta (sUT q n a0 (by omega))) := by
    intro q0 h1 h2 heq_q
    unfold mulAe; rw [lewD, ccS, ccD]
    have hp0 : (sUT q m 0 (by omega)).1 ⟨0, Nat.zero_lt_succ (q + 1)⟩ = 0 := by
      unfold sUT sUF; simp
    have hpq : (sUT q m 0 (by omega)).1 ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ = m - q := by
      unfold sUT sUF; simp
    rw [hp0, hpq, mulMono_zero_right, Rat.one_mul]
    congr 1; apply congrArg delta; apply Subtype.ext; funext j; unfold aeT aeF sUT sUF; dsimp only
    by_cases hj0 : j.val = 0 <;> by_cases hjq : j.val = q + 1 <;> simp [hj0, hjq] <;> omega
  cases q with
  | zero =>
    rw [psiTilde_phiTilde_zero, psiTilde_phiTilde_zero]
    exact mulAe_stripEnds t
  | succ q' =>
    rw [phiTilde_delta, phiTilde_delta]
    unfold sT; dsimp only
    rw [mulAe_add, ccA]
    congr 1
    ·
      by_cases hmid : aOM t.1 = true
      · have hmb := sumFin_parity_of_allOddMid t hmid
        have hle_m : q' + 1 ≤ m := by
          have hall := (allOddMid_iff t.1).mp hmid
          have hge := sumFin_ge_of_allOdd (fun i : Fin (q' + 1) => t.1 ⟨i.val + 1, by omega⟩) hall
          have hmeq : m = sumFin (fun i : Fin (q' + 1) => t.1 ⟨i.val + 1, by omega⟩) := by
            dsimp only [m]
            have h0 : seF t.1 ⟨0, Nat.zero_lt_succ (q' + 2)⟩ = 0 := by unfold seF; simp
            rw [sumFin_succ_first, h0, Nat.zero_add]
            change sumFin (fun i : Fin (q' + 1) => seF t.1 ⟨i.val + 1, by omega⟩) +
              seF t.1 ⟨q' + 2, Nat.lt_succ_self (q' + 2)⟩ = _
            have hlast : seF t.1 ⟨q' + 2, Nat.lt_succ_self (q' + 2)⟩ = 0 := by unfold seF; simp
            rw [hlast, Nat.add_zero]
            apply sumFin_ext; intro i; unfold seF
            have ha : i.val + 1 ≠ 0 := Nat.add_one_ne_zero i.val
            have hb : i.val + 1 ≠ q' + 2 := by have := i.isLt; omega
            simp only [ha, hb, or_self, ↓reduceIte]
          omega
        have hle_n : q' + 1 ≤ n := by omega
        rw [dif_pos hle_m, dif_pos hle_n]
        have hL_sing : sumChainFin (fun a : Fin (m - q') =>
            chainSmul ((pTB (seT t)).1 a.val) (delta (sUT (q' + 1) m a.val (by have := a.isLt; omega)))) =
            delta (sUT (q' + 1) m 0 (by omega)) := by
          funext u; rw [scfA]
          rw [srf1 ⟨0, by omega⟩ _ (fun a ha => by
            unfold chainSmul pTB; dsimp only
            rw [hodd_mid, hs0]
            have hne : a.val ≠ 0 := fun h0 => ha (Fin.ext h0)
            rw [if_neg (fun hc => hne hc.2), Rat.zero_mul])]
          unfold chainSmul pTB; dsimp only
          rw [hodd_mid, hs0, if_pos ⟨hmid, rfl⟩, Rat.one_mul]
        have hR_sing : sumChainFin (fun a : Fin (n - q') =>
            chainSmul ((pTB t).1 a.val) (delta (sUT (q' + 1) n a.val (by have := a.isLt; omega)))) =
            delta (sUT (q' + 1) n a0 (by omega)) := by
          funext u; rw [scfA]
          have ha0_lt : a0 < n - q' := by have := hmb.1; dsimp only [a0] at *; omega
          rw [srf1 ⟨a0, ha0_lt⟩ _ (fun a ha => by
            unfold chainSmul pTB; dsimp only
            have hne : a.val ≠ a0 := fun h0 => ha (Fin.ext h0)
            rw [if_neg (fun hc => hne hc.2), Rat.zero_mul])]
          unfold chainSmul pTB; dsimp only
          rw [if_pos ⟨hmid, rfl⟩, Rat.one_mul]
        rw [hL_sing, hR_sing, hmulAe_u (q' + 1) hle_m (by omega) rfl]
        have hm_ev : (m - (q' + 1)) % 2 = 0 := by
          have := hmb.2; dsimp only [a0, aq1] at *; omega
        rw [mulMono_eq_one (by omega), chainSmul_one]
      · have hmid_f : aOM t.1 = false := by cases h' : aOM t.1 <;> simp_all
        have hL0 : (if h1 : q' + 1 ≤ m then
            sumChainFin (fun a : Fin (m - q') =>
              chainSmul ((pTB (seT t)).1 a.val) (delta (sUT (q' + 1) m a.val (by have := a.isLt; omega))))
            else chainZero) = chainZero := by
          by_cases h1 : q' + 1 ≤ m
          · rw [dif_pos h1]; funext u; rw [scfA]
            apply srfZ; intro a; unfold chainSmul pTB; dsimp only
            rw [hodd_mid, hmid_f]; simp [Rat.zero_mul]
          · rw [dif_neg h1]
        have hR0 : (if h1 : q' + 1 ≤ n then
            sumChainFin (fun a : Fin (n - q') =>
              chainSmul ((pTB t).1 a.val) (delta (sUT (q' + 1) n a.val (by have := a.isLt; omega))))
            else chainZero) = chainZero := by
          by_cases h1 : q' + 1 ≤ n
          · rw [dif_pos h1]; funext u; rw [scfA]
            apply srfZ; intro a; unfold chainSmul pTB; dsimp only
            rw [hmid_f]; simp [Rat.zero_mul]
          · rw [dif_neg h1]
        rw [hL0, hR0]; unfold mulAe; rw [lewZ, ccZ]
    ·
      have hodd_tail : aOT (seT t).1 = aOT t.1 := by
        unfold aOT; congr 1; funext i
        unfold seT seF; dsimp only
        have ha : i.val + 2 ≠ 0 := by omega
        have hb : i.val + 2 ≠ q' + 2 := by have := i.isLt; omega
        simp only [ha, hb, or_self, ↓reduceIte]
      have hs1 : (seT t).1 ⟨1, by omega⟩ = t.1 ⟨1, by omega⟩ := by
        unfold seT seF; dsimp only
        simp only [show (1 : Nat) ≠ 0 by omega, show (1 : Nat) ≠ q' + 2 by omega, or_self, ↓reduceIte]
      by_cases htail : aOT t.1 = true
      · have htb := sumFin_parity_of_allOddTail t htail
        by_cases hle_m : q' + 2 ≤ m
        · have hle_n : q' + 2 ≤ n := by omega
          rw [dif_pos hle_m, dif_pos hle_n]
          funext u
          rw [castChain_apply]
          unfold mulAe; rw [linExtW_sumChainFin]
          rw [scfA, scfA]
          have hterm_v : ∀ a : Fin (m - q' - 1),
              mulAe a0 aq1 (chainSmul ((pTB (seT t)).2 a.val) (sVC q' m a.val (by have := a.isLt; omega)))
                ⟨u.1, by rw [u.2, hm_eq]⟩ =
              (pTB t).2 (a0 + a.val) * sVC q' n (a0 + a.val) (by have := a.isLt; omega) u := by
            intro a
            rw [mulAe_smul]
            have hmv : mulAe a0 aq1 (sVC q' m a.val (by have := a.isLt; omega)) ⟨u.1, by rw [u.2, hm_eq]⟩ =
                mulMono a0 a.val * mulMono (m - q' - 2 - a.val) aq1 * sVC q' n (a0 + a.val) (by have := a.isLt; omega) u := by
              unfold sVC mulAe
              rw [linExtW_sumChainFin, scfA, scfA, ← srfS]
              apply srfE; intro i
              rw [lewS, lewD]; unfold chainSmul delta
              have hp0 : (sVT q' m a.val i (by have := a.isLt; omega)).1 ⟨0, Nat.zero_lt_succ (q' + 2)⟩ = a.val := by
                unfold sVT sVF; simp
              have hpq : (sVT q' m a.val i (by have := a.isLt; omega)).1 ⟨q' + 2, Nat.lt_succ_self (q' + 2)⟩ = m - q' - 2 - a.val := by
                unfold sVT sVF; simp
              rw [hp0, hpq]
              have ht_eq : (⟨u.1, by rw [u.2, hm_eq]⟩ = aeT a0 aq1 (sVT q' m a.val i (by have := a.isLt; omega))) ↔
                  (u = sVT q' n (a0 + a.val) i (by have := a.isLt; omega)) := by
                constructor <;> intro heq <;> (apply Subtype.ext; funext j)
                · have hj := congrArg (fun x : Tuple (q' + 2) (a0 + m + aq1) => x.1 j) heq
                  dsimp only at hj; rw [hj]
                  unfold aeT aeF sVT sVF; dsimp only
                  by_cases hj0 : j.val = 0 <;> by_cases hjq : j.val = q' + 2 <;> simp [hj0, hjq] <;> omega
                · have hj := congrArg (fun x : Tuple (q' + 2) n => x.1 j) heq
                  dsimp only; rw [hj]
                  unfold aeT aeF sVT sVF; dsimp only
                  by_cases hj0 : j.val = 0 <;> by_cases hjq : j.val = q' + 2 <;> simp [hj0, hjq] <;> omega
              by_cases hu_eq : u = sVT q' n (a0 + a.val) i (by have := a.isLt; omega)
              · rw [if_pos (ht_eq.mpr hu_eq), if_pos hu_eq, Rat.mul_one, Rat.mul_one,
                  Rat.mul_comm (sign (q' + i.val))]
              · rw [if_neg (fun h => hu_eq (ht_eq.mp h)), if_neg hu_eq, Rat.mul_zero, Rat.mul_zero, Rat.mul_zero]
            change (pTB (seT t)).2 a.val *
              mulAe a0 aq1 (sVC q' m a.val (by have := a.isLt; omega)) ⟨u.1, by rw [u.2, hm_eq]⟩ = _
            rw [hmv]
            unfold pTB; dsimp only
            rw [hodd_tail, hs0, hs1]
            by_cases hc : 0 ≤ a.val ∧ a.val + 2 ≤ 0 + t.1 ⟨1, by omega⟩ ∧ (0 + t.1 ⟨1, by omega⟩ - a.val) % 2 = 0
            · have hc' : a0 ≤ a0 + a.val ∧ (a0 + a.val) + 2 ≤ a0 + t.1 ⟨1, by omega⟩ ∧ (a0 + t.1 ⟨1, by omega⟩ - (a0 + a.val)) % 2 = 0 := by omega
              rw [if_pos ⟨htail, hc⟩, if_pos ⟨htail, hc'⟩, mulMono_zero_left, Rat.mul_one]
              have ha_par : a.val % 2 = t.1 ⟨1, by omega⟩ % 2 := by omega
              have hma : mulMono a0 a.val = mulMono a0 (t.1 ⟨1, by omega⟩) := by unfold mulMono; rw [ha_par]
              have hmq_ev : (m - q' - 2 - a.val) % 2 = 0 := by
                have h2 := htb.2; have h1 := htb.1
                have hm' : t.1 ⟨0, Nat.zero_lt_succ (q' + 2)⟩ + m + t.1 ⟨q' + 2, Nat.lt_succ_self (q' + 2)⟩ = n := hm_eq
                omega
              rw [hma, mulMono_eq_one (by omega : ¬ ((m - q' - 2 - a.val) % 2 = 1 ∧ aq1 % 2 = 1)), Rat.mul_one, ← Rat.mul_assoc]
            · have hc' : ¬ (a0 ≤ a0 + a.val ∧ (a0 + a.val) + 2 ≤ a0 + t.1 ⟨1, by omega⟩ ∧ (a0 + t.1 ⟨1, by omega⟩ - (a0 + a.val)) % 2 = 0) := by omega
              rw [if_neg (fun h => hc h.2), if_neg (fun h => hc' h.2), Rat.zero_mul, Rat.zero_mul]
          change srf (fun a : Fin (m - q' - 1) =>
            mulAe a0 aq1 (chainSmul ((pTB (seT t)).2 a.val) (sVC q' m a.val (by have := a.isLt; omega)))
              ⟨u.1, by rw [u.2, hm_eq]⟩) = _
          rw [srfE (fun a => hterm_v a)]
          have hreindex : ∀ (k0 k1 k2 : Nat) (f : Nat → Rat),
              (∀ b, b < k0 → f b = 0) → (∀ b, k0 + k1 ≤ b → f b = 0) →
              k0 + k1 ≤ k2 →
              srf (fun a : Fin k1 => f (k0 + a.val)) = srf (fun b : Fin k2 => f b.val) := by
            intro k0 k1 k2 f hlo hhi hle
            have hpad : ∀ (d : Nat) (g : Nat → Rat), (∀ b, k0 + k1 ≤ b → g b = 0) →
                srf (fun b : Fin (k0 + k1) => g b.val) = srf (fun b : Fin (k0 + k1 + d) => g b.val) := by
              intro d g hg; induction d with
              | zero => rfl
              | succ d ih =>
                rw [ih]
                change srf (fun b : Fin (k0 + k1 + d) => g b.val) =
                  srf (fun b : Fin (k0 + k1 + d) => g b.val) + g (k0 + k1 + d)
                rw [hg _ (by omega), Rat.add_zero]
            have hshift : ∀ (r : Nat) (g : Nat → Rat), (∀ b, b < r → g b = 0) →
                srf (fun a : Fin k1 => g (r + a.val)) = srf (fun b : Fin (r + k1) => g b.val) := by
              intro r g hg; induction r generalizing g with
              | zero =>
                have : srf (fun a : Fin k1 => g (0 + a.val)) = srf (fun a : Fin k1 => g a.val) := by
                  apply srfE; intro a; rw [Nat.zero_add]
                rw [this]
                have hgen : ∀ {m1 m2 : Nat} (hm : m1 = m2), srf (fun a : Fin m1 => g a.val) = srf (fun a : Fin m2 => g a.val) := by
                  intro m1 m2 hm; subst hm; rfl
                exact hgen (Nat.zero_add k1).symm
              | succ r ih =>
                have hstep : r + 1 + k1 = (r + k1) + 1 := by omega
                have hcast : srf (fun b : Fin (r + 1 + k1) => g b.val) =
                    srf (fun b : Fin ((r + k1) + 1) => g b.val) := by
                  have hgen : ∀ {m1 m2 : Nat} (hm : m1 = m2), srf (fun b : Fin m1 => g b.val) = srf (fun b : Fin m2 => g b.val) := by
                    intro m1 m2 hm; subst hm; rfl
                  exact hgen hstep
                rw [hcast, srfSF, hg 0 (by omega), Rat.zero_add]
                have := ih (fun x => g (x + 1)) (fun b hb => hg (b + 1) (by omega))
                rw [← this]; apply srfE; intro a
                have heq : r + 1 + a.val = r + a.val + 1 := by omega
                rw [heq]
            have hd : k0 + k1 + (k2 - (k0 + k1)) = k2 := by omega
            have hcast2 : srf (fun b : Fin (k0 + k1 + (k2 - (k0 + k1))) => f b.val) =
                srf (fun b : Fin k2 => f b.val) := by
              have hgen : ∀ {m1 m2 : Nat} (hm : m1 = m2), srf (fun b : Fin m1 => f b.val) = srf (fun b : Fin m2 => f b.val) := by
                intro m1 m2 hm; subst hm; rfl
              exact hgen hd
            rw [hshift k0 f hlo, hpad (k2 - (k0 + k1)) f hhi, hcast2]
          let Fv : Nat → Rat := fun b =>
            if hb : b + q' + 2 ≤ n then (pTB t).2 b * sVC q' n b hb u else 0
          have hL_F : srf (fun a : Fin (m - q' - 1) =>
              (pTB t).2 (a0 + a.val) * sVC q' n (a0 + a.val) (by have := a.isLt; omega) u) =
              srf (fun a : Fin (m - q' - 1) => Fv (a0 + a.val)) := by
            apply srfE; intro a; unfold Fv; rw [dif_pos (by have := a.isLt; omega)]
          have hR_F : srf (fun b : Fin (n - q' - 1) =>
              chainSmul ((pTB t).2 b.val) (sVC q' n b.val (by have := b.isLt; omega)) u) =
              srf (fun b : Fin (n - q' - 1) => Fv b.val) := by
            apply srfE; intro b; unfold Fv chainSmul; rw [dif_pos (by have := b.isLt; omega)]
          rw [hL_F, hR_F]
          apply hreindex a0 (m - q' - 1) (n - q' - 1) Fv
          · intro b hb; unfold Fv
            by_cases hle : b + q' + 2 ≤ n
            · rw [dif_pos hle]; unfold pTB; dsimp only
              rw [if_neg (fun hc => by dsimp only [a0] at hb; omega), Rat.zero_mul]
            · rw [dif_neg hle]
          · intro b hb; unfold Fv
            by_cases hle : b + q' + 2 ≤ n
            · rw [dif_pos hle]; unfold pTB; dsimp only
              have h1 := htb.1
              have hm' : t.1 ⟨0, Nat.zero_lt_succ (q' + 2)⟩ + m + t.1 ⟨q' + 2, Nat.lt_succ_self (q' + 2)⟩ = n := hm_eq
              rw [if_neg (fun hc => by have h2 := hc.2.1; have h3 := hc.2.2.1; dsimp only [a0] at hb; omega), Rat.zero_mul]
            · rw [dif_neg hle]
          · omega
        ·
          rw [dif_neg hle_m]
          have hL0 : cc (by omega) (mulAe a0 aq1 (chainZero : Chain (q' + 2) m)) = chainZero := by
            unfold mulAe; rw [lewZ, ccZ]
          rw [hL0]
          by_cases hle_n : q' + 2 ≤ n
          · rw [dif_pos hle_n]; symm; funext u; rw [scfA]
            apply srfZ; intro b; unfold chainSmul pTB; dsimp only
            have h1 := htb.1
            have hm' : t.1 ⟨0, Nat.zero_lt_succ (q' + 2)⟩ + m + t.1 ⟨q' + 2, Nat.lt_succ_self (q' + 2)⟩ = n := hm_eq
            rw [if_neg (fun hc => by have h2 := hc.2.1; have h3 := hc.2.2.1; omega), Rat.zero_mul]
          · rw [dif_neg hle_n]
      · have htail_f : aOT t.1 = false := by cases h' : aOT t.1 <;> simp_all
        have hL0 : (if h2 : q' + 2 ≤ m then
            sumChainFin (fun a : Fin (m - q' - 1) =>
              chainSmul ((pTB (seT t)).2 a.val) (sVC q' m a.val (by have := a.isLt; omega)))
            else chainZero) = chainZero := by
          by_cases h2 : q' + 2 ≤ m
          · rw [dif_pos h2]; funext u; rw [scfA]
            apply srfZ; intro a; unfold chainSmul pTB; dsimp only
            rw [hodd_tail, htail_f]; simp [Rat.zero_mul]
          · rw [dif_neg h2]
        have hR0 : (if h2 : q' + 2 ≤ n then
            sumChainFin (fun a : Fin (n - q' - 1) =>
              chainSmul ((pTB t).2 a.val) (sVC q' n a.val (by have := a.isLt; omega)))
            else chainZero) = chainZero := by
          by_cases h2 : q' + 2 ≤ n
          · rw [dif_pos h2]; funext u; rw [scfA]
            apply srfZ; intro a; unfold chainSmul pTB; dsimp only
            rw [htail_f]; simp [Rat.zero_mul]
          · rw [dif_neg h2]
        rw [hL0, hR0]; unfold mulAe; rw [lewZ, ccZ]
def HTilde : (q : Nat) → {n : Nat} → Chain (q + 1) n → Chain (q + 2) n
  | 0, _, _ => chainZero
  | q + 1, _, c =>
    linExt (fun t =>
      cc (by have := sumFin_stripEndsFun t.1; rw [t.2] at this; omega)
        (mulAe (t.1 ⟨0, Nat.zero_lt_succ (q + 2)⟩) (t.1 ⟨q + 2, Nat.lt_succ_self (q + 2)⟩)
          (sBar (chainSub
            (chainSub (delta (seT t))
              (sT (q + 1) _ (pT (delta (seT t)))))
            (HTilde q (bp (delta (seT t)))))))) c
theorem HTilde_zero (q n : Nat) : HTilde q (chainZero : Chain (q + 1) n) = chainZero := by
  cases q with
  | zero => rfl
  | succ q => unfold HTilde; exact leZ _
theorem HTilde_add (q n : Nat) (c1 c2 : Chain (q + 1) n) :
    HTilde q (chainAdd c1 c2) = chainAdd (HTilde q c1) (HTilde q c2) := by
  cases q with
  | zero => unfold HTilde; exact (chainAdd_zero chainZero).symm
  | succ q => unfold HTilde; exact leA _ c1 c2
theorem HTilde_smul (q n : Nat) (α : Rat) (c : Chain (q + 1) n) :
    HTilde q (chainSmul α c) = chainSmul α (HTilde q c) := by
  cases q with
  | zero => unfold HTilde; funext u; unfold chainSmul chainZero; exact (Rat.mul_zero α).symm
  | succ q => unfold HTilde; exact leS _ α c
theorem mulAe_HTilde (q : Nat) {m : Nat} (a0 aq1 : Nat) (c : Chain (q + 1) m) :
    mulAe a0 aq1 (HTilde q c) = HTilde q (mulAe a0 aq1 c) := by
  cases q with
  | zero =>
    unfold HTilde mulAe; exact lewZ _
  | succ q =>
    unfold HTilde mulAe
    rw [linExt_eq_linExtW, linExt_eq_linExtW, lewC, lewC]
    apply congrFun (linExtW_eq_of_basis _) c
    intro t
    rw [lewS, lewD]
    have hst := sumFin_stripEndsFun t.1
    rw [t.2] at hst
    have hmul_cast : ∀ {m1 m2 : Nat} (heq : m1 = m2) (x : Chain (q + 3) m1),
        lew (fun s : Tuple (q + 3) m2 =>
          chainSmul (mulMono a0 (s.1 ⟨0, Nat.zero_lt_succ (q + 3)⟩) * mulMono (s.1 ⟨q + 3, Nat.lt_succ_self (q + 3)⟩) aq1)
            (delta (aeT a0 aq1 s))) (cc heq x) =
        cc (by omega) (mulAe a0 aq1 x) := by
      intro m1 m2 heq x; subst heq; rfl
    rw [hmul_cast]
    change cc _ (mulAe a0 aq1 (mulAe (t.1 ⟨0, Nat.zero_lt_succ (q + 2)⟩) (t.1 ⟨q + 2, Nat.lt_succ_self (q + 2)⟩) _)) = _
    rw [mulAe_mulAe]
    rw [castChain_castChain, ccS]
    have h0 : (aeT a0 aq1 t).1 ⟨0, Nat.zero_lt_succ (q + 2)⟩ = a0 + t.1 ⟨0, Nat.zero_lt_succ (q + 2)⟩ := by
      unfold aeT aeF; simp
    have hq : (aeT a0 aq1 t).1 ⟨q + 2, Nat.lt_succ_self (q + 2)⟩ = t.1 ⟨q + 2, Nat.lt_succ_self (q + 2)⟩ + aq1 := by
      unfold aeT aeF; simp
    have hse := stripEndsTuple_addEndsTuple a0 aq1 t
    have hse_eq : ∀ {m1 m2 : Nat} (hm : m1 = m2) (s1 : Tuple (q + 2) m1) (s2 : Tuple (q + 2) m2),
        s1.1 = s2.1 →
        ∀ (b0 bq1 : Nat) (h1 : b0 + m1 + bq1 = a0 + m + aq1) (h2 : b0 + m2 + bq1 = a0 + m + aq1),
        cc h1 (mulAe b0 bq1 (sBar (chainSub (chainSub (delta s1) (sT (q + 1) m1 (pT (delta s1))))
          (HTilde q (bp (delta s1)))))) =
        cc h2 (mulAe b0 bq1 (sBar (chainSub (chainSub (delta s2) (sT (q + 1) m2 (pT (delta s2))))
          (HTilde q (bp (delta s2)))))) := by
      intro m1 m2 hm s1 s2 hs b0 bq1 h1 h2; subst hm
      have : s1 = s2 := Subtype.ext hs
      subst this; rfl
    congr 1
    have h1 := hse_eq (by
      have h1' := (seT t).2
      have h2' := (seT (aeT a0 aq1 t)).2
      have hf : seF (aeT a0 aq1 t).1 = seF t.1 := by
        funext j; unfold seF aeT aeF; dsimp only
        by_cases hj0 : j.val = 0
        · simp [hj0]
        · by_cases hjq : j.val = q + 2
          · simp [hjq]
          · simp only [hj0, hjq, or_self, ↓reduceIte]; omega
      rw [← h1', ← h2']; unfold seT; dsimp only; rw [hf])
      (seT t) (seT (aeT a0 aq1 t))
      (by rw [hse]) (a0 + t.1 ⟨0, Nat.zero_lt_succ (q + 2)⟩) (t.1 ⟨q + 2, Nat.lt_succ_self (q + 2)⟩ + aq1)
      (by have hst' : t.1 ⟨0, Nat.zero_lt_succ (q + 2)⟩ + sumFin (seF t.1) + t.1 ⟨q + 2, Nat.lt_succ_self (q + 2)⟩ = m := hst; omega) (by
        have hst2 := sumFin_stripEndsFun (aeT a0 aq1 t).1
        rw [(aeT a0 aq1 t).2, h0, hq] at hst2; exact hst2)
    rw [h1]
    have hmul_eq : ∀ (x1 x2 y1 y2 : Nat) (hx : x1 = x2) (hy : y1 = y2)
        (h1' : x1 + sumFin (seF (aeT a0 aq1 t).1) + y1 = a0 + m + aq1)
        (h2' : x2 + sumFin (seF (aeT a0 aq1 t).1) + y2 = a0 + m + aq1)
        (z : Chain (q + 3) (sumFin (seF (aeT a0 aq1 t).1))),
        cc h1' (mulAe x1 y1 z) = cc h2' (mulAe x2 y2 z) := by
      intro x1 x2 y1 y2 hx hy h1' h2' z; subst hx; subst hy; rfl
    exact hmul_eq _ _ _ _ h0.symm hq.symm _ _ _
theorem bPrime_HTilde : ∀ (q : Nat) {n : Nat} (c : Chain (q + 1) n),
    match q, c with
    | 0, c => bp (HTilde 0 c) = chainSub c (sT 0 n (pT c))
    | q' + 1, c =>
      chainAdd (bp (HTilde (q' + 1) c)) (HTilde q' (bp c)) =
        chainSub c (sT (q' + 1) n (pT c))
  | 0, _, c => by
    dsimp only; unfold HTilde
    rw [bPrime_zero, psiTilde_phiTilde_zero]
    funext u; unfold chainSub chainZero; exact Rat.sub_self.symm
  | q' + 1, n, c => by
    dsimp only
    have hlin : ∀ (F G : Chain (q' + 2) n → Chain (q' + 2) n),
        (F chainZero = chainZero) → (∀ x y, F (chainAdd x y) = chainAdd (F x) (F y)) →
        (∀ α x, F (chainSmul α x) = chainSmul α (F x)) →
        (G chainZero = chainZero) → (∀ x y, G (chainAdd x y) = chainAdd (G x) (G y)) →
        (∀ α x, G (chainSmul α x) = chainSmul α (G x)) →
        (∀ t, F (delta t) = G (delta t)) → F c = G c := by
      intro F G hF0 hFa hFs hG0 hGa hGs hbase
      have hfold_eq : ∀ (l : List (Tuple (q' + 2) n)) (acc : Chain (q' + 2) n),
          F acc = G acc →
          F (l.foldl (fun a t => chainAdd a (chainSmul (c t) (delta t))) acc) =
          G (l.foldl (fun a t => chainAdd a (chainSmul (c t) (delta t))) acc) := by
        intro l; induction l with
        | nil => intro acc h; exact h
        | cons x xs ih => intro acc h; apply ih; rw [hFa, hGa, hFs, hGs, h, hbase x]
      have hc : c = (allTuples (q' + 2) n).foldl (fun a t => chainAdd a (chainSmul (c t) (delta t))) chainZero := by
        funext u
        have hfold : ∀ (l : List (Tuple (q' + 2) n)) (acc : Chain (q' + 2) n),
            l.foldl (fun a t => chainAdd a (chainSmul (c t) (delta t))) acc u =
            l.foldl (fun a t => a + c t * delta t u) (acc u) := by
          intro l; induction l with
          | nil => intro acc; rfl
          | cons x xs ih => intro acc; exact ih (chainAdd acc (chainSmul (c x) (delta x)))
        rw [hfold]; exact (congrFun (linExt_delta_id c) u).symm
      rw [hc]; exact hfold_eq _ chainZero (by rw [hF0, hG0])
    have hpsi_zero : sT (q' + 1) n pZero = chainZero := by
      unfold sT pZero; dsimp only
      have h1 : (if h : q' + 1 ≤ n then sumChainFin (fun a : Fin (n - q') => chainSmul (0 : Rat) (delta (sUT (q' + 1) n a.val (by have := a.isLt; omega)))) else chainZero) = chainZero := by
        by_cases h : q' + 1 ≤ n
        · rw [dif_pos h]; funext u; rw [scfA]; apply srfZ; intro a; unfold chainSmul; exact Rat.zero_mul _
        · rw [dif_neg h]
      have h2 : (if h : q' + 2 ≤ n then sumChainFin (fun a : Fin (n - q' - 1) => chainSmul (0 : Rat) (sVC q' n a.val (by have := a.isLt; omega))) else chainZero) = chainZero := by
        by_cases h : q' + 2 ≤ n
        · rw [dif_pos h]; funext u; rw [scfA]; apply srfZ; intro a; unfold chainSmul; exact Rat.zero_mul _
        · rw [dif_neg h]
      rw [h1, h2, chainAdd_zero]
    have hpsi_add : ∀ p1 p2, sT (q' + 1) n (pAdd p1 p2) = chainAdd (sT (q' + 1) n p1) (sT (q' + 1) n p2) := by
      intro p1 p2; funext u; unfold sT pAdd chainAdd; dsimp only
      have ha : ∀ x1 y1 x2 y2 : Rat, (x1 + y1) + (x2 + y2) = (x1 + x2) + (y1 + y2) := fun x1 y1 x2 y2 => by
        rw [Rat.add_assoc, ← Rat.add_assoc y1 x2 y2, Rat.add_comm y1 x2, Rat.add_assoc x2 y1 y2, ← Rat.add_assoc]
      have h1 : (if h : q' + 1 ≤ n then sumChainFin (fun a : Fin (n - q') => chainSmul (p1.1 a.val + p2.1 a.val) (delta (sUT (q' + 1) n a.val (by have := a.isLt; omega)))) else chainZero) u =
          (if h : q' + 1 ≤ n then sumChainFin (fun a : Fin (n - q') => chainSmul (p1.1 a.val) (delta (sUT (q' + 1) n a.val (by have := a.isLt; omega)))) else chainZero) u +
          (if h : q' + 1 ≤ n then sumChainFin (fun a : Fin (n - q') => chainSmul (p2.1 a.val) (delta (sUT (q' + 1) n a.val (by have := a.isLt; omega)))) else chainZero) u := by
        by_cases h : q' + 1 ≤ n
        · simp only [h, ↓reduceDIte, scfA]; rw [← srfA]
          apply srfE; intro a; unfold chainSmul; exact Rat.add_mul _ _ _
        · simp only [h, ↓reduceDIte]; exact (Rat.add_zero 0).symm
      have h2 : (if h : q' + 2 ≤ n then sumChainFin (fun a : Fin (n - q' - 1) => chainSmul (p1.2 a.val + p2.2 a.val) (sVC q' n a.val (by have := a.isLt; omega))) else chainZero) u =
          (if h : q' + 2 ≤ n then sumChainFin (fun a : Fin (n - q' - 1) => chainSmul (p1.2 a.val) (sVC q' n a.val (by have := a.isLt; omega))) else chainZero) u +
          (if h : q' + 2 ≤ n then sumChainFin (fun a : Fin (n - q' - 1) => chainSmul (p2.2 a.val) (sVC q' n a.val (by have := a.isLt; omega))) else chainZero) u := by
        by_cases h : q' + 2 ≤ n
        · simp only [h, ↓reduceDIte, scfA]; rw [← srfA]
          apply srfE; intro a; unfold chainSmul; exact Rat.add_mul _ _ _
        · simp only [h, ↓reduceDIte]; exact (Rat.add_zero 0).symm
      rw [h1, h2]; exact ha _ _ _ _
    have hpsi_smul : ∀ α p, sT (q' + 1) n (pSmul α p) = chainSmul α (sT (q' + 1) n p) := by
      intro α p; funext u
      change (if h : q' + 1 ≤ n then sumChainFin (fun a : Fin (n - q') => chainSmul (α * p.1 a.val) (delta (sUT (q' + 1) n a.val (by have := a.isLt; omega)))) else chainZero) u +
             (if h : q' + 2 ≤ n then sumChainFin (fun a : Fin (n - q' - 1) => chainSmul (α * p.2 a.val) (sVC q' n a.val (by have := a.isLt; omega))) else chainZero) u =
             α * ((if h : q' + 1 ≤ n then sumChainFin (fun a : Fin (n - q') => chainSmul (p.1 a.val) (delta (sUT (q' + 1) n a.val (by have := a.isLt; omega)))) else chainZero) u +
                  (if h : q' + 2 ≤ n then sumChainFin (fun a : Fin (n - q' - 1) => chainSmul (p.2 a.val) (sVC q' n a.val (by have := a.isLt; omega))) else chainZero) u)
      have h1 : (if h : q' + 1 ≤ n then sumChainFin (fun a : Fin (n - q') => chainSmul (α * p.1 a.val) (delta (sUT (q' + 1) n a.val (by have := a.isLt; omega)))) else chainZero) u =
          α * (if h : q' + 1 ≤ n then sumChainFin (fun a : Fin (n - q') => chainSmul (p.1 a.val) (delta (sUT (q' + 1) n a.val (by have := a.isLt; omega)))) else chainZero) u := by
        by_cases h : q' + 1 ≤ n
        · simp only [h, ↓reduceDIte, scfA]; rw [← srfS]
          apply srfE; intro a; unfold chainSmul; exact Rat.mul_assoc _ _ _
        · simp only [h, ↓reduceDIte]; exact (Rat.mul_zero α).symm
      have h2 : (if h : q' + 2 ≤ n then sumChainFin (fun a : Fin (n - q' - 1) => chainSmul (α * p.2 a.val) (sVC q' n a.val (by have := a.isLt; omega))) else chainZero) u =
          α * (if h : q' + 2 ≤ n then sumChainFin (fun a : Fin (n - q' - 1) => chainSmul (p.2 a.val) (sVC q' n a.val (by have := a.isLt; omega))) else chainZero) u := by
        by_cases h : q' + 2 ≤ n
        · simp only [h, ↓reduceDIte, scfA]; rw [← srfS]
          apply srfE; intro a; unfold chainSmul; exact Rat.mul_assoc _ _ _
        · simp only [h, ↓reduceDIte]; exact (Rat.mul_zero α).symm
      rw [h1, h2, ← Rat.mul_add]
    apply hlin (fun x => chainAdd (bp (HTilde (q' + 1) x)) (HTilde q' (bp x)))
      (fun x => chainSub x (sT (q' + 1) n (pT x)))
    · rw [HTilde_zero, bPrime_zero, bPrime_zero, HTilde_zero, chainAdd_zero]
    · intro x y; rw [HTilde_add, bPrime_add, bPrime_add, HTilde_add]
      funext u; unfold chainAdd
      rw [Rat.add_assoc, ← Rat.add_assoc (bp (HTilde (q' + 1) y) u), Rat.add_comm (bp (HTilde (q' + 1) y) u),
        Rat.add_assoc (HTilde q' (bp x) u), ← Rat.add_assoc]
    · intro α x; rw [HTilde_smul, bPrime_smul, bPrime_smul, HTilde_smul]
      funext u; unfold chainAdd chainSmul; exact (Rat.mul_add _ _ _).symm
    · rw [phiTilde_zero, hpsi_zero]; funext u; unfold chainSub chainZero; exact Rat.sub_self
    · intro x y; rw [phiTilde_add, hpsi_add]
      funext u; unfold chainSub chainAdd; dsimp only
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add,
        Rat.add_assoc, ← Rat.add_assoc (y u), Rat.add_comm (y u), Rat.add_assoc (- _), ← Rat.add_assoc]
    · intro α x; rw [phiTilde_smul, hpsi_smul]
      funext u; unfold chainSub chainSmul; dsimp only
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, ← Rat.mul_neg, ← Rat.mul_add]
    intro t
    have hst := sumFin_stripEndsFun t.1
    rw [t.2] at hst
    let s := seT t
    let x := chainSub (chainSub (delta s) (sT (q' + 1) _ (pT (delta s)))) (HTilde q' (bp (delta s)))
    have hx_cyc : bp x = chainZero := by
      dsimp only [x]
      have hsub_b : ∀ (u v : Chain (q' + 2) (sumFin (seF t.1))), bp (chainSub u v) = chainSub (bp u) (bp v) := by
        intro u v; unfold bp; exact linExt_sub _ u v
      rw [hsub_b, hsub_b, bPrime_psiTilde, phiTilde_bPrime]
      have ih := bPrime_HTilde q' (bp (delta s))
      cases q' with
      | zero =>
        dsimp only at ih
        rw [ih]
        funext u; unfold chainSub chainZero; exact Rat.sub_self
      | succ q'' =>
        dsimp only at ih
        rw [bPrime_bPrime, HTilde_zero, chainAdd_zero] at ih
        rw [ih]
        funext u; unfold chainSub chainZero; exact Rat.sub_self
    have hHT : HTilde (q' + 1) (delta t) =
        cc (by omega) (mulAe (t.1 ⟨0, Nat.zero_lt_succ (q' + 2)⟩) (t.1 ⟨q' + 2, Nat.lt_succ_self (q' + 2)⟩) (sBar x)) := by
      unfold HTilde; rw [leD]
    have hb_cast : ∀ {m1 m2 : Nat} (heq : m1 = m2) (y : Chain (q' + 3) m1),
        bp (cc heq y) = cc heq (bp y) := by
      intro m1 m2 heq y; subst heq; rfl
    rw [hHT, hb_cast, bPrime_mulAe, bPrime_sBar_of_cycle x hx_cyc]
    dsimp only [x]
    have hmul_sub : ∀ (u v : Chain (q' + 2) (sumFin (seF t.1))),
        mulAe (t.1 ⟨0, Nat.zero_lt_succ (q' + 2)⟩) (t.1 ⟨q' + 2, Nat.lt_succ_self (q' + 2)⟩) (chainSub u v) =
        chainSub (mulAe (t.1 ⟨0, Nat.zero_lt_succ (q' + 2)⟩) (t.1 ⟨q' + 2, Nat.lt_succ_self (q' + 2)⟩) u)
          (mulAe (t.1 ⟨0, Nat.zero_lt_succ (q' + 2)⟩) (t.1 ⟨q' + 2, Nat.lt_succ_self (q' + 2)⟩) v) := by
      intro u v; unfold mulAe; exact linExtW_sub _ u v
    have hcast_sub : ∀ {m1 m2 : Nat} (heq : m1 = m2) (u v : Chain (q' + 2) m1),
        cc heq (chainSub u v) = chainSub (cc heq u) (cc heq v) := by
      intro m1 m2 heq u v; subst heq; rfl
    rw [hmul_sub, hmul_sub, hcast_sub, hcast_sub]
    rw [mulAe_stripEnds t, mulAe_psiTilde_phiTilde_stripEnds t, mulAe_HTilde, ← bPrime_mulAe]
    have hHT_cast : ∀ {m1 m2 : Nat} (heq : m1 = m2) (y : Chain (q' + 1) m1),
        cc heq (HTilde q' y) = HTilde q' (cc heq y) := by
      intro m1 m2 heq y; subst heq; rfl
    have hb_cast2 : ∀ {m1 m2 : Nat} (heq : m1 = m2) (y : Chain (q' + 2) m1),
        cc heq (bp y) = bp (cc heq y) := by
      intro m1 m2 heq y; subst heq; rfl
    rw [hHT_cast, hb_cast2, mulAe_stripEnds t]
    funext u; unfold chainAdd chainSub
    rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
def H (q : Nat) {n : Nat} (c : Chain q n) : Chain (q + 1) n :=
  tA (HTilde q (azC c))
def tAP (q n : Nat) (p : PChain) : Rat × Rat :=
  (if _h1 : q ≤ n then
     srf (fun a : Fin (n - q + 1) => mulMono (n - q - a.val) a.val * p.1 a.val)
   else 0,
   if _h2 : q ≥ 1 ∧ q + 1 ≤ n then
     srf (fun a : Fin (n - q) => mulMono (n - q - 1 - a.val) a.val * p.2 a.val)
   else 0)
def Phi (q : Nat) {n : Nat} (c : Chain q n) : Rat × Rat :=
  tAP q n (pT (azC c))
def p1F (q n : Nat) : Fin (q + 1) → Nat := fun j =>
  if j.val = 0 then n - q else 1
theorem sumFin_psi1Fun (q n : Nat) (h : q ≤ n) : sumFin (p1F q n) = n := by
  have h0 : p1F q n ⟨0, Nat.zero_lt_succ q⟩ = n - q := by unfold p1F; simp
  rw [sumFin_succ_first, h0]
  have h1 : (fun i : Fin q => p1F q n ⟨i.val + 1, by omega⟩) = fun _ => 1 := by
    funext i; unfold p1F; simp
  rw [h1]
  have hones : ∀ m : Nat, sumFin (fun _ : Fin m => 1) = m := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => change sumFin (fun _ : Fin m => 1) + 1 = m + 1; rw [ih]
  rw [hones q]; omega
def p1T (q n : Nat) (h : q ≤ n) : Tuple q n :=
  ⟨p1F q n, sumFin_psi1Fun q n h⟩
def p1C (q n : Nat) : Chain q n :=
  if h : q ≤ n then delta (p1T q n h) else chainZero
def p2F (q' n : Nat) (i : Fin (q' + 1)) : Fin (q' + 2) → Nat := fun j =>
  if j.val = 0 then n - q' - 2 else if j.val = i.val + 1 then 2 else 1
theorem sumFin_psi2Fun (q' n : Nat) (i : Fin (q' + 1)) (h : q' + 2 ≤ n) :
    sumFin (p2F q' n i) = n := by
  have h0 : p2F q' n i ⟨0, Nat.zero_lt_succ (q' + 1)⟩ = n - q' - 2 := by unfold p2F; simp
  rw [sumFin_succ_first, h0]
  have hmid : sumFin (fun j : Fin (q' + 1) => p2F q' n i ⟨j.val + 1, by omega⟩) = q' + 2 := by
    have h1 : ∀ j : Fin (q' + 1), p2F q' n i ⟨j.val + 1, by omega⟩ = if j = i then 2 else 1 := by
      intro j; unfold p2F
      simp only [Nat.add_one_ne_zero, ↓reduceIte]
      by_cases hji : j = i
      · subst hji; simp
      · have hv : j.val + 1 ≠ i.val + 1 := fun heq => hji (Fin.ext (by omega))
        simp only [hji, hv, ↓reduceIte]
    rw [sumFin_ext h1]
    have hsum_ind : ∀ {m : Nat} (k : Fin m), sumFin (fun j : Fin m => if j = k then 2 else 1) = m + 1 := by
      intro m; induction m with
      | zero => intro k; exact Fin.elim0 k
      | succ m ih =>
        intro k
        change sumFin (fun j : Fin m => if j.castSucc = k then 2 else 1) +
          (if (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = k then 2 else 1) = m + 2
        by_cases hk : k.val < m
        · have hne : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ k := fun heq => by
            have := congrArg Fin.val heq; dsimp at this; omega
          have hcast : (fun j : Fin m => if j.castSucc = k then 2 else 1) =
              (fun j : Fin m => if j = ⟨k.val, hk⟩ then 2 else 1) := by
            funext j; by_cases hj : j.val = k.val
            · have h1 : j.castSucc = k := Fin.ext hj
              have h2 : j = ⟨k.val, hk⟩ := Fin.ext hj
              simp [h2]
            · have h1 : j.castSucc ≠ k := fun heq => hj (congrArg Fin.val heq)
              have h2 : j ≠ ⟨k.val, hk⟩ := fun heq => hj (congrArg Fin.val heq)
              simp [h1, h2]
          rw [hcast, ih ⟨k.val, hk⟩, if_neg hne]
        · have heq : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = k := Fin.ext (by have := k.isLt; dsimp; omega)
          have hones : (fun j : Fin m => if j.castSucc = k then 2 else 1) = fun _ => 1 := by
            funext j
            have hne : j.castSucc ≠ k := fun h => by
              have h1 : j.val = k.val := congrArg Fin.val h; have := j.isLt; omega
            rw [if_neg hne]
          have hsum1 : ∀ l : Nat, sumFin (fun _ : Fin l => 1) = l := by
            intro l; induction l with
            | zero => rfl
            | succ l ihl => change sumFin (fun _ : Fin l => 1) + 1 = l + 1; rw [ihl]
          rw [hones, hsum1 m, if_pos heq]
    exact hsum_ind i
  rw [hmid]; omega
def p2T (q' n : Nat) (i : Fin (q' + 1)) (h : q' + 2 ≤ n) : Tuple (q' + 1) n :=
  ⟨p2F q' n i, sumFin_psi2Fun q' n i h⟩
def p2C : (q n : Nat) → Chain q n
  | 0, _ => chainZero
  | q' + 1, n =>
    if h : q' + 2 ≤ n then
      sumChainFin (fun i : Fin (q' + 1) => chainSmul (sign (q' + i.val)) (delta (p2T q' n i h)))
    else chainZero
def Psi (q n : Nat) (v : Rat × Rat) : Chain q n :=
  chainAdd (chainSmul v.1 (p1C q n)) (chainSmul v.2 (p2C q n))
theorem tensorA_psiTilde (q n : Nat) (p : PChain) :
    tA (sT q n p) = Psi q n (tAP q n p) := by
  have htA_u : ∀ (a : Nat) (h : a + q ≤ n),
      tA (delta (sUT q n a h)) = chainSmul (mulMono (n - q - a) a) (delta (p1T q n (by omega))) := by
    intro a h; unfold tA; rw [leD]
    have h0 : (sUT q n a h).1 ⟨0, Nat.zero_lt_succ (q + 1)⟩ = a := by unfold sUT sUF; simp
    have hq : (sUT q n a h).1 ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ = n - q - a := by
      unfold sUT sUF; simp
    rw [h0, hq]; congr 1; apply congrArg delta; apply Subtype.ext; funext j
    unfold faceLastTuple faceLastFun sUT sUF p1T p1F; dsimp only
    by_cases hj0 : j.val = 0
    · simp only [hj0, ↓reduceDIte, ↓reduceIte, Nat.add_one_ne_zero]; omega
    · simp only [hj0, ↓reduceDIte, ↓reduceIte, show j.val ≠ q + 1 by have := j.isLt; omega]
  cases q with
  | zero =>
    unfold sT Psi tAP p1C p2C; dsimp only
    rw [dif_pos (Nat.zero_le n), dif_pos (Nat.zero_le n), dif_neg (show ¬ (0 ≥ 1 ∧ 0 + 1 ≤ n) by omega), chainSmul_zero, chainAdd_zero]
    funext u; unfold tA; rw [leSCF, scfA]
    change _ = (srf fun a : Fin (n - 0 + 1) => mulMono (n - 0 - a.val) a.val * p.1 a.val) * delta (p1T 0 n (Nat.zero_le n)) u
    rw [sumRatFin_smul_right]
    apply srfE; intro a
    rw [leS]
    have hu := congrFun (htA_u a.val (by have := a.isLt; omega)) u
    unfold tA at hu; unfold chainSmul at hu ⊢
    rw [hu, ← Rat.mul_assoc, Rat.mul_comm (p.1 a.val)]
  | succ q' =>
    unfold sT Psi tAP p1C p2C; dsimp only
    have htA_add : ∀ x y : Chain (q' + 2) n, tA (chainAdd x y) = chainAdd (tA x) (tA y) := by
      intro x y; unfold tA; exact leA _ x y
    rw [htA_add]; congr 1
    · by_cases h1 : q' + 1 ≤ n
      · rw [dif_pos h1, dif_pos h1, dif_pos h1]
        funext u; unfold tA; rw [leSCF, scfA]
        change _ = (srf fun a : Fin (n - (q' + 1) + 1) => mulMono (n - (q' + 1) - a.val) a.val * p.1 a.val) * delta (p1T (q' + 1) n h1) u
        rw [sumRatFin_smul_right]
        have hlen : n - (q' + 1) + 1 = n - q' := by omega
        have hcast : srf (fun a : Fin (n - (q' + 1) + 1) =>
            mulMono (n - (q' + 1) - a.val) a.val * p.1 a.val * delta (p1T (q' + 1) n h1) u) =
            srf (fun a : Fin (n - q') =>
              mulMono (n - (q' + 1) - a.val) a.val * p.1 a.val * delta (p1T (q' + 1) n h1) u) := by
          have hgen : ∀ {m1 m2 : Nat} (hm : m1 = m2) (g : Nat → Rat),
              srf (fun a : Fin m1 => g a.val) = srf (fun a : Fin m2 => g a.val) := by
            intro m1 m2 hm g; subst hm; rfl
          exact hgen hlen (fun a => mulMono (n - (q' + 1) - a) a * p.1 a * delta (p1T (q' + 1) n h1) u)
        rw [hcast]; apply srfE; intro a
        rw [leS]
        have hu := congrFun (htA_u a.val (by have := a.isLt; omega)) u
        unfold tA at hu; unfold chainSmul at hu ⊢
        rw [hu, ← Rat.mul_assoc, Rat.mul_comm (p.1 a.val)]
      · rw [dif_neg h1, dif_neg h1, dif_neg h1]; unfold tA; rw [leZ]; exact (chainSmul_zero _).symm
    · by_cases h2 : q' + 2 ≤ n
      · have h2' : q' + 1 ≥ 1 ∧ (q' + 1) + 1 ≤ n := by omega
        rw [dif_pos h2, dif_pos h2', dif_pos h2]
        funext u; unfold tA; rw [leSCF, scfA]
        change _ = (srf fun a : Fin (n - (q' + 1)) => mulMono (n - (q' + 1) - 1 - a.val) a.val * p.2 a.val) *
          sumChainFin (fun i : Fin (q' + 1) => chainSmul (sign (q' + i.val)) (delta (p2T q' n i h2))) u
        rw [sumRatFin_smul_right]
        have hlen : n - (q' + 1) = n - q' - 1 := by omega
        have hcast : srf (fun a : Fin (n - (q' + 1)) =>
            mulMono (n - (q' + 1) - 1 - a.val) a.val * p.2 a.val *
              sumChainFin (fun i : Fin (q' + 1) => chainSmul (sign (q' + i.val)) (delta (p2T q' n i h2))) u) =
            srf (fun a : Fin (n - q' - 1) =>
              mulMono (n - (q' + 1) - 1 - a.val) a.val * p.2 a.val *
                sumChainFin (fun i : Fin (q' + 1) => chainSmul (sign (q' + i.val)) (delta (p2T q' n i h2))) u) := by
          have hgen : ∀ {m1 m2 : Nat} (hm : m1 = m2) (g : Nat → Rat),
              srf (fun a : Fin m1 => g a.val) = srf (fun a : Fin m2 => g a.val) := by
            intro m1 m2 hm g; subst hm; rfl
          exact hgen hlen (fun a => mulMono (n - (q' + 1) - 1 - a) a * p.2 a *
            sumChainFin (fun i : Fin (q' + 1) => chainSmul (sign (q' + i.val)) (delta (p2T q' n i h2))) u)
        rw [hcast]; apply srfE; intro a
        rw [leS]
        have hv : tA (sVC q' n a.val (by have := a.isLt; omega)) =
            chainSmul (mulMono (n - (q' + 1) - 1 - a.val) a.val)
              (sumChainFin (fun i : Fin (q' + 1) => chainSmul (sign (q' + i.val)) (delta (p2T q' n i h2)))) := by
          unfold sVC tA; rw [leSCF]
          funext v; rw [scfA]; change _ = mulMono (n - (q' + 1) - 1 - a.val) a.val * sumChainFin _ v; rw [scfA, ← srfS]
          apply srfE; intro i
          rw [leS, leD]; unfold chainSmul
          have h0 : (sVT q' n a.val i (by have := a.isLt; omega)).1 ⟨0, Nat.zero_lt_succ (q' + 2)⟩ = a.val := by
            unfold sVT sVF; simp
          have hq : (sVT q' n a.val i (by have := a.isLt; omega)).1 ⟨q' + 2, Nat.lt_succ_self (q' + 2)⟩ = n - q' - 2 - a.val := by
            unfold sVT sVF; simp
          have hfl : faceLastTuple (sVT q' n a.val i (by have := a.isLt; omega)) = p2T q' n i h2 := by
            apply Subtype.ext; funext j; unfold faceLastTuple faceLastFun sVT sVF p2T p2F; dsimp only
            by_cases hj0 : j.val = 0
            · simp only [hj0, ↓reduceDIte, ↓reduceIte, show q' + 2 ≠ 0 by omega]; omega
            · simp only [hj0, ↓reduceDIte, ↓reduceIte, show j.val ≠ q' + 2 by have := j.isLt; omega]
          rw [h0, hq, hfl]
          have heq_sub : n - (q' + 1) - 1 - a.val = n - q' - 2 - a.val := by omega
          rw [heq_sub, ← Rat.mul_assoc, Rat.mul_comm (sign (q' + i.val)), Rat.mul_assoc]
        have hvu := congrFun hv u
        unfold tA at hvu; unfold chainSmul at hvu ⊢
        rw [hvu, ← Rat.mul_assoc, Rat.mul_comm (p.2 a.val)]
      · have h2' : ¬ (q' + 1 ≥ 1 ∧ (q' + 1) + 1 ≤ n) := by omega
        rw [dif_neg h2, dif_neg h2', dif_neg h2]; unfold tA; rw [leZ]; exact (chainSmul_zero _).symm
theorem H_b_eq_tensorA_HTilde_bPrime (q : Nat) {n : Nat} (c : Chain (q + 1) n) :
    H q (b c) = tA (HTilde q (bp (azC c))) := by
  unfold H
  have hlin : ∀ (F G : Chain (q + 1) n → Chain (q + 1) n),
      (F chainZero = chainZero) → (∀ x y, F (chainAdd x y) = chainAdd (F x) (F y)) →
      (∀ α x, F (chainSmul α x) = chainSmul α (F x)) →
      (G chainZero = chainZero) → (∀ x y, G (chainAdd x y) = chainAdd (G x) (G y)) →
      (∀ α x, G (chainSmul α x) = chainSmul α (G x)) →
      (∀ t, F (delta t) = G (delta t)) → F c = G c := by
    intro F G hF0 hFa hFs hG0 hGa hGs hbase
    have hfold_eq : ∀ (l : List (Tuple (q + 1) n)) (acc : Chain (q + 1) n),
        F acc = G acc →
        F (l.foldl (fun a t => chainAdd a (chainSmul (c t) (delta t))) acc) =
        G (l.foldl (fun a t => chainAdd a (chainSmul (c t) (delta t))) acc) := by
      intro l; induction l with
      | nil => intro acc h; exact h
      | cons x xs ih => intro acc h; apply ih; rw [hFa, hGa, hFs, hGs, h, hbase x]
    have hc : c = (allTuples (q + 1) n).foldl (fun a t => chainAdd a (chainSmul (c t) (delta t))) chainZero := by
      funext u
      have hfold : ∀ (l : List (Tuple (q + 1) n)) (acc : Chain (q + 1) n),
          l.foldl (fun a t => chainAdd a (chainSmul (c t) (delta t))) acc u =
          l.foldl (fun a t => a + c t * delta t u) (acc u) := by
        intro l; induction l with
        | nil => intro acc; rfl
        | cons x xs ih => intro acc; exact ih (chainAdd acc (chainSmul (c x) (delta x)))
      rw [hfold]; exact (congrFun (linExt_delta_id c) u).symm
    rw [hc]; exact hfold_eq _ chainZero (by rw [hF0, hG0])
  have htA0 : tA (chainZero : Chain (q + 2) n) = chainZero := by unfold tA; exact leZ _
  have htAa : ∀ x y : Chain (q + 2) n, tA (chainAdd x y) = chainAdd (tA x) (tA y) := by
    intro x y; unfold tA; exact leA _ x y
  have htAs : ∀ α (x : Chain (q + 2) n), tA (chainSmul α x) = chainSmul α (tA x) := by
    intro α x; unfold tA; exact leS _ α x
  have ha0 : ∀ {k : Nat}, azC (chainZero : Chain k n) = chainZero := by intro k; unfold azC; exact leZ _
  have haa : ∀ {k : Nat} (x y : Chain k n), azC (chainAdd x y) = chainAdd (azC x) (azC y) := by
    intro k x y; unfold azC; exact leA _ x y
  have has : ∀ {k : Nat} α (x : Chain k n), azC (chainSmul α x) = chainSmul α (azC x) := by
    intro k α x; unfold azC; exact leS _ α x
  apply hlin (fun x => tA (HTilde q (azC (b x)))) (fun x => tA (HTilde q (bp (azC x))))
  · rw [b_zero, ha0, HTilde_zero, htA0]
  · intro x y; rw [b_add, haa, HTilde_add, htAa]
  · intro α x; rw [b_smul, has, HTilde_smul, htAs]
  · rw [ha0, bPrime_zero, HTilde_zero, htA0]
  · intro x y; rw [haa, bPrime_add, HTilde_add, htAa]
  · intro α x; rw [has, bPrime_smul, HTilde_smul, htAs]
  intro t
  unfold b azC bp
  rw [leD, leD, leD]; unfold bBasis bpB
  rw [leA, leSCF, HTilde_add, htAa]
  change chainAdd (tA (HTilde q (sumChainFin fun i : Fin (q + 1) =>
      linExt (fun s => delta (azT s))
        (chainSmul (sign i.val * mulMono (t.1 ⟨i.val, by omega⟩) (t.1 ⟨i.val + 1, by omega⟩)) (delta (faceTuple i t))))))
      (tA (HTilde q (linExt (fun s => delta (azT s))
        (chainSmul (sign (q + 1) * mulMono (t.1 ⟨q + 1, Nat.lt_succ_self (q + 1)⟩) (t.1 ⟨0, Nat.zero_lt_succ (q + 1)⟩))
          (delta (faceLastTuple t)))))) =
    tA (HTilde q (chainAdd
      (sumChainFin fun i : Fin (q + 1) =>
        chainSmul (sign i.val * mulMono ((azT t).1 ⟨i.val, by omega⟩) ((azT t).1 ⟨i.val + 1, by omega⟩))
          (delta (faceTuple i.castSucc (azT t))))
      (chainSmul (sign (q + 1) * mulMono ((azT t).1 ⟨q + 1, by omega⟩) ((azT t).1 ⟨q + 2, Nat.lt_succ_self (q + 2)⟩))
        (delta (faceTuple ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ (azT t))))))
  rw [HTilde_add, htAa]
  congr 1
  ·
    congr 2; apply congrArg sumChainFin; funext i
    rw [leS, leD]
    have h1 : (azT t).1 ⟨i.val, by omega⟩ = t.1 ⟨i.val, by omega⟩ := by
      unfold azT azF; simp [show i.val < q + 2 by have := i.isLt; omega]
    have h2 : (azT t).1 ⟨i.val + 1, by omega⟩ = t.1 ⟨i.val + 1, by omega⟩ := by
      unfold azT azF; simp [show i.val + 1 < q + 2 by have := i.isLt; omega]
    have hf : azT (faceTuple i t) = faceTuple i.castSucc (azT t) := by
      apply Subtype.ext; funext j; unfold azT azF faceTuple faceFun; dsimp only
      by_cases hj : j.val < q + 1
      · simp only [hj, ↓reduceDIte, Fin.val_castSucc]
        by_cases hji : j.val < i.val
        · simp only [hji, ↓reduceDIte, show j.val < q + 2 by omega]
        · by_cases hje : j.val = i.val
          · simp only [hje, ↓reduceDIte, show i.val < q + 2 by have := i.isLt; omega, show i.val + 1 < q + 2 by have := i.isLt; omega]
          · simp only [hji, hje, ↓reduceDIte, show j.val + 1 < q + 2 by omega]
      · have hj_eq : j.val = q + 1 := by have := j.isLt; omega
        simp only [hj, ↓reduceDIte, Fin.val_castSucc, show ¬ (j.val < i.val) by have := i.isLt; omega,
          show j.val ≠ i.val by have := i.isLt; omega, show ¬ (j.val + 1 < q + 2) by omega]
    rw [h1, h2, hf]
  ·
    rw [leS, leD, HTilde_smul, htAs, HTilde_smul, htAs]
    have hq1 : (azT t).1 ⟨q + 1, by omega⟩ = t.1 ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ := by
      unfold azT azF; simp
    have hq2 : (azT t).1 ⟨q + 2, Nat.lt_succ_self (q + 2)⟩ = 0 := by
      unfold azT azF; simp
    rw [hq1, hq2, mulMono_zero_right, Rat.mul_one]
    let aLast := t.1 ⟨q + 1, Nat.lt_succ_self (q + 1)⟩
    let sFun : Fin (q + 2) → Nat := fun j => if j.val = q + 1 then 0 else t.1 j
    have hsSum : sumFin sFun + aLast = n := by
      have ht2 := t.2
      change sumFin (fun j : Fin (q + 1) => t.1 j.castSucc) + aLast = n at ht2
      have hs2 : sumFin sFun = sumFin (fun j : Fin (q + 1) => t.1 j.castSucc) := by
        change sumFin (fun j : Fin (q + 1) => sFun j.castSucc) + sFun ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ = _
        have hlast : sFun ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ = 0 := by unfold sFun; simp
        rw [hlast, Nat.add_zero]; apply sumFin_ext; intro j; unfold sFun
        simp [show j.val ≠ q + 1 by have := j.isLt; omega]
      rw [hs2]; exact ht2
    let s : Tuple (q + 1) (sumFin sFun) := ⟨sFun, rfl⟩
    have hR_mulAe : delta (faceTuple ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ (azT t)) =
        cc (by omega) (mulAe 0 aLast (delta s)) := by
      unfold mulAe; rw [lewD, ccS, ccD]
      have hsq : s.1 ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ = 0 := by unfold s sFun; simp
      rw [hsq, mulMono_zero_left, mulMono_zero_left, Rat.mul_one, chainSmul_one]
      apply congrArg delta; apply Subtype.ext; funext j
      unfold faceTuple faceFun azT azF aeT aeF s sFun; dsimp only
      by_cases hj : j.val < q + 1
      · by_cases hj0 : j.val = 0
        · have hj_eq : j = ⟨0, Nat.zero_lt_succ (q + 1)⟩ := Fin.ext hj0
          subst hj_eq
          simp only [show (0 : Nat) < q + 1 by omega, ↓reduceDIte, show (0 : Nat) < q + 2 by omega,
            show (0 : Nat) ≠ q + 1 by omega, ↓reduceIte, Nat.zero_add, Nat.add_zero]
        · simp only [hj, ↓reduceDIte, hj0, show j.val < q + 2 by omega, show j.val ≠ q + 1 by omega, ↓reduceIte, Nat.zero_add, Nat.add_zero]
      · have hje : j = ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ := Fin.ext (by have := j.isLt; dsimp; omega)
        subst hje
        simp only [Nat.lt_irrefl, ↓reduceDIte, show q + 1 < q + 2 by omega, show ¬ (q + 1 + 1 < q + 2) by omega,
          show q + 1 ≠ 0 by omega, ↓reduceIte, Nat.zero_add, Nat.add_zero]; rfl
    have hL_mulAe : chainSmul (mulMono aLast (t.1 ⟨0, Nat.zero_lt_succ (q + 1)⟩)) (delta (azT (faceLastTuple t))) =
        cc (by omega) (mulAe aLast 0 (delta s)) := by
      unfold mulAe; rw [lewD, ccS, ccD]
      have hs0 : s.1 ⟨0, Nat.zero_lt_succ (q + 1)⟩ = t.1 ⟨0, Nat.zero_lt_succ (q + 1)⟩ := by
        unfold s sFun; simp
      rw [hs0, mulMono_zero_right, Rat.mul_one]
      congr 1; apply congrArg delta; apply Subtype.ext; funext j
      unfold azT azF faceLastTuple faceLastFun aeT aeF s sFun; dsimp only
      by_cases hj : j.val < q + 1
      · by_cases hj0 : j.val = 0
        · have hj_eq : j = ⟨0, Nat.zero_lt_succ (q + 1)⟩ := Fin.ext hj0
          subst hj_eq
          simp only [hj, ↓reduceDIte, ↓reduceIte, show (0 : Nat) ≠ q + 1 by omega, Nat.add_zero]; rfl
        · simp only [hj, ↓reduceDIte, hj0, show j.val ≠ q + 1 by omega, ↓reduceIte, Nat.zero_add, Nat.add_zero]
      · have hje : j = ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ := Fin.ext (by have := j.isLt; dsimp; omega)
        subst hje
        simp only [Nat.lt_irrefl, ↓reduceDIte, show q + 1 ≠ 0 by omega, ↓reduceIte, Nat.add_zero]
    have hsmul_pull : chainSmul (sign (q + 1) * mulMono aLast (t.1 ⟨0, Nat.zero_lt_succ (q + 1)⟩))
        (tA (HTilde q (delta (azT (faceLastTuple t))))) =
        chainSmul (sign (q + 1)) (tA (HTilde q (chainSmul (mulMono aLast (t.1 ⟨0, Nat.zero_lt_succ (q + 1)⟩))
          (delta (azT (faceLastTuple t)))))) := by
      rw [HTilde_smul, htAs, chainSmul_smul]
    rw [hsmul_pull, hL_mulAe, hR_mulAe]
    congr 1
    have hHT_c : ∀ {m1 m2 : Nat} (heq : m1 = m2) (y : Chain (q + 1) m1),
        HTilde q (cc heq y) = cc heq (HTilde q y) := by intro m1 m2 heq y; subst heq; rfl
    have htA_c : ∀ {m1 m2 : Nat} (heq : m1 = m2) (y : Chain (q + 2) m1),
        tA (cc heq y) = cc heq (tA y) := by intro m1 m2 heq y; subst heq; rfl
    rw [hHT_c, hHT_c, htA_c, htA_c, ← mulAe_HTilde, ← mulAe_HTilde]
    have hteq := tensorA_mulAe_eq 0 aLast (by omega : 0 + sumFin sFun + aLast = n) (by omega : (aLast + 0) + sumFin sFun + 0 = n) (HTilde q (delta s))
    rw [mulMono_zero_right, chainSmul_one] at hteq
    have hmul_zero : mulAe (aLast + 0) 0 (HTilde q (delta s)) = cc (by omega) (mulAe aLast 0 (HTilde q (delta s))) := by
      have hgen : ∀ {k1 k2 : Nat} (hk : k1 = k2) (heq : k2 + sumFin sFun + 0 = k1 + sumFin sFun + 0),
          mulAe k1 0 (HTilde q (delta s)) = cc heq (mulAe k2 0 (HTilde q (delta s))) := by
        intro k1 k2 hk heq; subst hk; rfl
      exact hgen (Nat.add_zero aLast) (by omega)
    rw [← htA_c, ← htA_c, hteq, hmul_zero, castChain_castChain]
theorem b_H_add_H_b (q : Nat) {n : Nat} (c : Chain (q + 1) n) :
    chainAdd (b (H (q + 1) c)) (H q (b c)) = chainSub c (Psi (q + 1) n (Phi (q + 1) c)) := by
  rw [H_b_eq_tensorA_HTilde_bPrime]
  unfold H Phi
  rw [← tensorA_bPrime]
  have htA_add : ∀ x y : Chain (q + 2) n, tA (chainAdd x y) = chainAdd (tA x) (tA y) := by
    intro x y; unfold tA; exact leA _ x y
  have htA_sub : ∀ x y : Chain (q + 2) n, tA (chainSub x y) = chainSub (tA x) (tA y) := by
    intro x y; unfold tA; exact linExt_sub _ x y
  rw [← htA_add, bPrime_HTilde (q + 1) (azC c), htA_sub, tensorA_appendZero, tensorA_psiTilde]
theorem tensorA_P_dP (q n : Nat) (p : PChain) :
    (tAP q n (dP (q + 1) n p)).1 =
      (if (n - q - 1) % 2 = 0 then (1 + sign (q + 1)) * (tAP (q + 1) n p).1 else 0) ∧
    (q ≥ 1 → (tAP q n (dP (q + 1) n p)).2 =
      (if (n - q - 2) % 2 = 0 then (1 + sign q) * (tAP (q + 1) n p).2 else 0)) := by
  have hshift1 : ∀ (m : Nat) (f : Nat → Rat),
      srf (fun a : Fin (m + 1) => if a.val ≥ 1 then f (a.val - 1) else 0) =
      srf (fun a : Fin m => f a.val) := by
    intro m f
    rw [srfSF]; simp only [show ¬ (0 ≥ 1) by omega, ↓reduceIte, Rat.zero_add]
    apply srfE; intro a; simp only [show a.val + 1 ≥ 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
  have hshift2 : ∀ (m : Nat) (f : Nat → Rat),
      srf (fun a : Fin (m + 2) => if a.val ≥ 2 then f (a.val - 2) else 0) =
      srf (fun a : Fin m => f a.val) := by
    intro m f
    rw [srfSF]; simp only [show ¬ (0 ≥ 2) by omega, ↓reduceIte, Rat.zero_add]
    rw [srfSF]; simp only [show ¬ (1 ≥ 2) by omega, ↓reduceIte, Rat.zero_add]
    apply srfE; intro a; simp only [show a.val + 1 + 1 ≥ 2 by omega, ↓reduceIte]
    have heq : a.val + 1 + 1 - 2 = a.val := by omega
    rw [heq]
  have hpad : ∀ (m k : Nat) (f : Nat → Rat),
      srf (fun a : Fin (m + k) => if a.val < m then f a.val else 0) =
      srf (fun a : Fin m => f a.val) := by
    intro m k f
    induction k with
    | zero => apply srfE; intro a; rw [if_pos (by have := a.isLt; omega)]
    | succ k ih =>
      change srf (fun a : Fin (m + k) => if a.val < m then f a.val else 0) +
        (if m + k < m then f (m + k) else 0) = _
      rw [if_neg (by omega), Rat.add_zero, ih]
  have hcast_sum : ∀ {m1 m2 : Nat} (hm : m1 = m2) (g : Nat → Rat),
      srf (fun a : Fin m1 => g a.val) = srf (fun a : Fin m2 => g a.val) := by
    intro m1 m2 hm g; subst hm; rfl
  have hpar_id : ∀ (r b s : Nat),
      mulMono r (b + 1) * mulMono 1 b + sign s * (mulMono (r + 1) b * mulMono 1 r) =
      if (r + b) % 2 = 0 then (1 + sign s) * mulMono r b else 0 := by
    intro r b s
    unfold mulMono
    rcases (by omega : r % 2 = 0 ∨ r % 2 = 1) with hr | hr <;>
    rcases (by omega : b % 2 = 0 ∨ b % 2 = 1) with hb | hb
    · have h1 : (r + b) % 2 = 0 := by omega
      have h2 : (b + 1) % 2 = 1 := by omega
      have h3 : (r + 1) % 2 = 1 := by omega
      simp only [hr, hb, h1, h2, h3, show (1 : Nat) % 2 = 1 from rfl, ↓reduceIte,
        show ¬ (0 = 1) by omega, false_and, and_false, Rat.mul_one]
    · have h1 : (r + b) % 2 ≠ 0 := by omega
      have h2 : (b + 1) % 2 = 0 := by omega
      have h3 : (r + 1) % 2 = 1 := by omega
      simp only [hr, hb, h1, h2, h3, show (1 : Nat) % 2 = 1 from rfl, ↓reduceIte,
        show ¬ (0 = 1) by omega, and_false, and_self, Rat.mul_zero, Rat.zero_mul, Rat.add_zero]
    · have h1 : (r + b) % 2 ≠ 0 := by omega
      have h2 : (b + 1) % 2 = 1 := by omega
      have h3 : (r + 1) % 2 = 0 := by omega
      simp only [hr, hb, h1, h2, h3, show (1 : Nat) % 2 = 1 from rfl, ↓reduceIte,
        show ¬ (0 = 1) by omega, and_false, and_self, Rat.mul_zero, Rat.zero_mul, Rat.add_zero]
    · have h1 : (r + b) % 2 = 0 := by omega
      have h2 : (b + 1) % 2 = 0 := by omega
      have h3 : (r + 1) % 2 = 0 := by omega
      simp only [hr, hb, h1, h2, h3, show (1 : Nat) % 2 = 1 from rfl, ↓reduceIte,
        show ¬ (0 = 1) by omega, false_and, and_false, and_self, Rat.mul_zero, Rat.add_zero]
  constructor
  ·
    unfold tAP dP; dsimp only
    by_cases hq1 : q + 1 ≤ n
    · have hq0 : q ≤ n := by omega
      rw [dif_pos hq0, dif_pos hq1]
      have hsplit : srf (fun a : Fin (n - q + 1) =>
          mulMono (n - q - a.val) a.val *
            (if a.val + q ≤ n then
              (if a.val ≥ 1 then mulMono 1 (a.val - 1) * p.1 (a.val - 1) else 0) +
              (if a.val + q + 1 ≤ n then sign (q + 1) * mulMono 1 (n - q - 1 - a.val) * p.1 a.val else 0) +
              (if a.val ≥ 2 then sign q * p.2 (a.val - 2) else 0) -
              (if a.val + q + 2 ≤ n then sign q * p.2 a.val else 0)
             else 0)) =
          (srf (fun a : Fin (n - q + 1) =>
            if a.val ≥ 1 then mulMono (n - q - a.val) a.val * (mulMono 1 (a.val - 1) * p.1 (a.val - 1)) else 0) +
           srf (fun a : Fin (n - q + 1) =>
            if a.val + q + 1 ≤ n then mulMono (n - q - a.val) a.val * (sign (q + 1) * mulMono 1 (n - q - 1 - a.val) * p.1 a.val) else 0)) +
          (srf (fun a : Fin (n - q + 1) =>
            if a.val ≥ 2 then mulMono (n - q - a.val) a.val * (sign q * p.2 (a.val - 2)) else 0) +
           srf (fun a : Fin (n - q + 1) =>
            if a.val + q + 2 ≤ n then -(mulMono (n - q - a.val) a.val * (sign q * p.2 a.val)) else 0)) := by
        rw [← srfA, ← srfA, ← srfA]
        apply srfE; intro a
        rw [if_pos (by have := a.isLt; omega)]
        rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_add, Rat.mul_add, Rat.mul_neg]
        have h1 : mulMono (n - q - a.val) a.val * (if a.val ≥ 1 then mulMono 1 (a.val - 1) * p.1 (a.val - 1) else 0) =
            if a.val ≥ 1 then mulMono (n - q - a.val) a.val * (mulMono 1 (a.val - 1) * p.1 (a.val - 1)) else 0 := by
          by_cases h : a.val ≥ 1 <;> simp [h, Rat.mul_zero]
        have h2 : mulMono (n - q - a.val) a.val * (if a.val + q + 1 ≤ n then sign (q + 1) * mulMono 1 (n - q - 1 - a.val) * p.1 a.val else 0) =
            if a.val + q + 1 ≤ n then mulMono (n - q - a.val) a.val * (sign (q + 1) * mulMono 1 (n - q - 1 - a.val) * p.1 a.val) else 0 := by
          by_cases h : a.val + q + 1 ≤ n <;> simp [h, Rat.mul_zero]
        have h3 : mulMono (n - q - a.val) a.val * (if a.val ≥ 2 then sign q * p.2 (a.val - 2) else 0) =
            if a.val ≥ 2 then mulMono (n - q - a.val) a.val * (sign q * p.2 (a.val - 2)) else 0 := by
          by_cases h : a.val ≥ 2 <;> simp [h, Rat.mul_zero]
        have h4 : -(mulMono (n - q - a.val) a.val * (if a.val + q + 2 ≤ n then sign q * p.2 a.val else 0)) =
            if a.val + q + 2 ≤ n then -(mulMono (n - q - a.val) a.val * (sign q * p.2 a.val)) else 0 := by
          by_cases h : a.val + q + 2 ≤ n <;> simp [h, Rat.mul_zero, Rat.neg_zero]
        rw [h1, h2, h3, h4, Rat.add_assoc]
      rw [hsplit]
      have hp2_zero :
          srf (fun a : Fin (n - q + 1) =>
            if a.val ≥ 2 then mulMono (n - q - a.val) a.val * (sign q * p.2 (a.val - 2)) else 0) +
          srf (fun a : Fin (n - q + 1) =>
            if a.val + q + 2 ≤ n then -(mulMono (n - q - a.val) a.val * (sign q * p.2 a.val)) else 0) = 0 := by
        by_cases hq2 : q + 2 ≤ n
        · have hlen2 : n - q + 1 = (n - q - 1) + 2 := by omega
          have h1 : srf (fun a : Fin (n - q + 1) =>
              if a.val ≥ 2 then mulMono (n - q - a.val) a.val * (sign q * p.2 (a.val - 2)) else 0) =
              srf (fun b : Fin (n - q - 1) => mulMono (n - q - 2 - b.val) (b.val + 2) * (sign q * p.2 b.val)) := by
            rw [hcast_sum hlen2 (fun a => if a ≥ 2 then mulMono (n - q - a) a * (sign q * p.2 (a - 2)) else 0)]
            have heq : srf (fun a : Fin ((n - q - 1) + 2) => if a.val ≥ 2 then mulMono (n - q - a.val) a.val * (sign q * p.2 (a.val - 2)) else 0) =
                srf (fun a : Fin ((n - q - 1) + 2) => if a.val ≥ 2 then mulMono (n - q - 2 - (a.val - 2)) ((a.val - 2) + 2) * (sign q * p.2 (a.val - 2)) else 0) := by
              apply srfE; intro a; by_cases h : a.val ≥ 2
              · rw [if_pos h, if_pos h]
                have he1 : n - q - 2 - (a.val - 2) = n - q - a.val := by omega
                have he2 : a.val - 2 + 2 = a.val := by omega
                rw [he1, he2]
              · rw [if_neg h, if_neg h]
            rw [heq]; exact hshift2 (n - q - 1) (fun b => mulMono (n - q - 2 - b) (b + 2) * (sign q * p.2 b))
          have h2 : srf (fun a : Fin (n - q + 1) =>
              if a.val + q + 2 ≤ n then -(mulMono (n - q - a.val) a.val * (sign q * p.2 a.val)) else 0) =
              srf (fun b : Fin (n - q - 1) => -(mulMono (n - q - b.val) b.val * (sign q * p.2 b.val))) := by
            rw [hcast_sum hlen2 (fun a => if a + q + 2 ≤ n then -(mulMono (n - q - a) a * (sign q * p.2 a)) else 0)]
            have heq : srf (fun a : Fin ((n - q - 1) + 2) => if a.val + q + 2 ≤ n then -(mulMono (n - q - a.val) a.val * (sign q * p.2 a.val)) else 0) =
                srf (fun a : Fin ((n - q - 1) + 2) => if a.val < n - q - 1 then -(mulMono (n - q - a.val) a.val * (sign q * p.2 a.val)) else 0) := by
              apply srfE; intro a
              by_cases h : a.val < n - q - 1
              · rw [if_pos (by omega), if_pos h]
              · rw [if_neg (by omega), if_neg h]
            rw [heq]; exact hpad (n - q - 1) 2 (fun b => -(mulMono (n - q - b) b * (sign q * p.2 b)))
          rw [h1, h2, ← srfA]; apply srfZ; intro b
          have hmp : mulMono (n - q - 2 - b.val) (b.val + 2) = mulMono (n - q - b.val) b.val := by
            unfold mulMono
            have h1' : (n - q - 2 - b.val) % 2 = (n - q - b.val) % 2 := by have := b.isLt; omega
            have h2' : (b.val + 2) % 2 = b.val % 2 := by omega
            rw [h1', h2']
          rw [hmp, Rat.add_neg_cancel]
        · have h1 : srf (fun a : Fin (n - q + 1) =>
              if a.val ≥ 2 then mulMono (n - q - a.val) a.val * (sign q * p.2 (a.val - 2)) else 0) = 0 :=
            srfZ _ (fun a => if_neg (by have := a.isLt; omega))
          have h2 : srf (fun a : Fin (n - q + 1) =>
              if a.val + q + 2 ≤ n then -(mulMono (n - q - a.val) a.val * (sign q * p.2 a.val)) else 0) = 0 :=
            srfZ _ (fun a => if_neg (by omega))
          rw [h1, h2, Rat.add_zero]
      rw [hp2_zero, Rat.add_zero]
      have hlen1 : n - q = n - (q + 1) + 1 := by omega
      have h1 : srf (fun a : Fin (n - q + 1) =>
          if a.val ≥ 1 then mulMono (n - q - a.val) a.val * (mulMono 1 (a.val - 1) * p.1 (a.val - 1)) else 0) =
          srf (fun b : Fin (n - q) => mulMono (n - q - 1 - b.val) (b.val + 1) * mulMono 1 b.val * p.1 b.val) := by
        have heq : srf (fun a : Fin (n - q + 1) => if a.val ≥ 1 then mulMono (n - q - a.val) a.val * (mulMono 1 (a.val - 1) * p.1 (a.val - 1)) else 0) =
            srf (fun a : Fin (n - q + 1) => if a.val ≥ 1 then mulMono (n - q - 1 - (a.val - 1)) ((a.val - 1) + 1) * mulMono 1 (a.val - 1) * p.1 (a.val - 1) else 0) := by
          apply srfE; intro a; by_cases h : a.val ≥ 1
          · rw [if_pos h, if_pos h, Rat.mul_assoc]
            have he1 : n - q - 1 - (a.val - 1) = n - q - a.val := by omega
            have he2 : a.val - 1 + 1 = a.val := by omega
            rw [he1, he2]
          · rw [if_neg h, if_neg h]
        rw [heq]; exact hshift1 (n - q) (fun b => mulMono (n - q - 1 - b) (b + 1) * mulMono 1 b * p.1 b)
      have h2 : srf (fun a : Fin (n - q + 1) =>
          if a.val + q + 1 ≤ n then mulMono (n - q - a.val) a.val * (sign (q + 1) * mulMono 1 (n - q - 1 - a.val) * p.1 a.val) else 0) =
          srf (fun b : Fin (n - q) => sign (q + 1) * (mulMono (n - q - 1 - b.val + 1) b.val * mulMono 1 (n - q - 1 - b.val)) * p.1 b.val) := by
        have heq : srf (fun a : Fin (n - q + 1) => if a.val + q + 1 ≤ n then mulMono (n - q - a.val) a.val * (sign (q + 1) * mulMono 1 (n - q - 1 - a.val) * p.1 a.val) else 0) =
            srf (fun a : Fin (n - q + 1) => if a.val < n - q then sign (q + 1) * (mulMono (n - q - 1 - a.val + 1) a.val * mulMono 1 (n - q - 1 - a.val)) * p.1 a.val else 0) := by
          apply srfE; intro a; by_cases h : a.val < n - q
          · rw [if_pos (by omega), if_pos h]
            have he1 : n - q - 1 - a.val + 1 = n - q - a.val := by omega
            rw [he1, ← Rat.mul_assoc, ← Rat.mul_assoc, Rat.mul_comm (mulMono (n - q - a.val) a.val) (sign (q + 1)), Rat.mul_assoc (sign (q + 1))]
          · rw [if_neg (by omega), if_neg h]
        rw [heq]; exact hpad (n - q) 1 (fun b => sign (q + 1) * (mulMono (n - q - 1 - b + 1) b * mulMono 1 (n - q - 1 - b)) * p.1 b)
      rw [h1, h2, ← srfA]
      have hcomb : srf (fun b : Fin (n - q) =>
          mulMono (n - q - 1 - b.val) (b.val + 1) * mulMono 1 b.val * p.1 b.val +
          sign (q + 1) * (mulMono (n - q - 1 - b.val + 1) b.val * mulMono 1 (n - q - 1 - b.val)) * p.1 b.val) =
          srf (fun b : Fin (n - q) =>
            (if (n - q - 1) % 2 = 0 then (1 + sign (q + 1)) * mulMono (n - q - 1 - b.val) b.val else 0) * p.1 b.val) := by
        apply srfE; intro b
        rw [← Rat.add_mul, hpar_id (n - q - 1 - b.val) b.val (q + 1)]
        have hsum : (n - q - 1 - b.val) + b.val = n - q - 1 := by have := b.isLt; omega
        rw [hsum]
      rw [hcomb]
      by_cases hev : (n - q - 1) % 2 = 0
      · rw [if_pos hev]
        have hpull : srf (fun b : Fin (n - q) =>
            (if (n - q - 1) % 2 = 0 then (1 + sign (q + 1)) * mulMono (n - q - 1 - b.val) b.val else 0) * p.1 b.val) =
            (1 + sign (q + 1)) * srf (fun b : Fin (n - q) => mulMono (n - (q + 1) - b.val) b.val * p.1 b.val) := by
          rw [← srfS]; apply srfE; intro b
          rw [if_pos hev, Rat.mul_assoc]
          have heq : n - (q + 1) - b.val = n - q - 1 - b.val := by omega
          rw [heq]
        rw [hpull, hcast_sum hlen1 (fun b => mulMono (n - (q + 1) - b) b * p.1 b)]
      · rw [if_neg hev]; apply srfZ; intro b; rw [if_neg hev, Rat.zero_mul]
    · rw [dif_neg hq1]
      have hR0 : (if (n - q - 1) % 2 = 0 then (1 + sign (q + 1)) * 0 else 0) = 0 := by
        by_cases h : (n - q - 1) % 2 = 0 <;> simp [h, Rat.mul_zero]
      rw [hR0]
      by_cases hq0 : q ≤ n
      · rw [dif_pos hq0]; apply srfZ; intro a
        have ha0 : a.val = 0 := by have := a.isLt; omega
        rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          Rat.add_zero, Rat.add_zero, Rat.sub_self, Rat.mul_zero]
      · rw [dif_neg hq0]
  ·
    intro hq_ge1
    unfold tAP dP; dsimp only
    by_cases hq2 : q + 2 ≤ n
    · have hc1 : q ≥ 1 ∧ q + 1 ≤ n := by omega
      have hc2 : q + 1 ≥ 1 ∧ (q + 1) + 1 ≤ n := by omega
      rw [dif_pos hc1, dif_pos hc2]
      have hsplit : srf (fun a : Fin (n - q) =>
          mulMono (n - q - 1 - a.val) a.val *
            (if q ≥ 1 ∧ a.val + q + 1 ≤ n then
              (if a.val ≥ 1 then mulMono 1 (a.val - 1) * p.2 (a.val - 1) else 0) +
              (if a.val + q + 2 ≤ n then sign q * mulMono 1 (n - q - 2 - a.val) * p.2 a.val else 0)
             else 0)) =
          srf (fun a : Fin (n - q) =>
            if a.val ≥ 1 then mulMono (n - q - 1 - a.val) a.val * (mulMono 1 (a.val - 1) * p.2 (a.val - 1)) else 0) +
          srf (fun a : Fin (n - q) =>
            if a.val + q + 2 ≤ n then mulMono (n - q - 1 - a.val) a.val * (sign q * mulMono 1 (n - q - 2 - a.val) * p.2 a.val) else 0) := by
        rw [← srfA]; apply srfE; intro a
        rw [if_pos ⟨hq_ge1, by have := a.isLt; omega⟩, Rat.mul_add]
        have h1 : mulMono (n - q - 1 - a.val) a.val * (if a.val ≥ 1 then mulMono 1 (a.val - 1) * p.2 (a.val - 1) else 0) =
            if a.val ≥ 1 then mulMono (n - q - 1 - a.val) a.val * (mulMono 1 (a.val - 1) * p.2 (a.val - 1)) else 0 := by
          by_cases h : a.val ≥ 1 <;> simp [h, Rat.mul_zero]
        have h2 : mulMono (n - q - 1 - a.val) a.val * (if a.val + q + 2 ≤ n then sign q * mulMono 1 (n - q - 2 - a.val) * p.2 a.val else 0) =
            if a.val + q + 2 ≤ n then mulMono (n - q - 1 - a.val) a.val * (sign q * mulMono 1 (n - q - 2 - a.val) * p.2 a.val) else 0 := by
          by_cases h : a.val + q + 2 ≤ n <;> simp [h, Rat.mul_zero]
        rw [h1, h2]
      rw [hsplit]
      have hlen : n - q = (n - (q + 1)) + 1 := by omega
      have h1 : srf (fun a : Fin (n - q) =>
          if a.val ≥ 1 then mulMono (n - q - 1 - a.val) a.val * (mulMono 1 (a.val - 1) * p.2 (a.val - 1)) else 0) =
          srf (fun b : Fin (n - (q + 1)) => mulMono (n - q - 2 - b.val) (b.val + 1) * mulMono 1 b.val * p.2 b.val) := by
        rw [hcast_sum hlen (fun a => if a ≥ 1 then mulMono (n - q - 1 - a) a * (mulMono 1 (a - 1) * p.2 (a - 1)) else 0)]
        have heq : srf (fun a : Fin (n - (q + 1) + 1) => if a.val ≥ 1 then mulMono (n - q - 1 - a.val) a.val * (mulMono 1 (a.val - 1) * p.2 (a.val - 1)) else 0) =
            srf (fun a : Fin (n - (q + 1) + 1) => if a.val ≥ 1 then mulMono (n - q - 2 - (a.val - 1)) ((a.val - 1) + 1) * mulMono 1 (a.val - 1) * p.2 (a.val - 1) else 0) := by
          apply srfE; intro a; by_cases h : a.val ≥ 1
          · rw [if_pos h, if_pos h, Rat.mul_assoc]
            have he1 : n - q - 2 - (a.val - 1) = n - q - 1 - a.val := by omega
            have he2 : a.val - 1 + 1 = a.val := by omega
            rw [he1, he2]
          · rw [if_neg h, if_neg h]
        rw [heq]; exact hshift1 (n - (q + 1)) (fun b => mulMono (n - q - 2 - b) (b + 1) * mulMono 1 b * p.2 b)
      have h2 : srf (fun a : Fin (n - q) =>
          if a.val + q + 2 ≤ n then mulMono (n - q - 1 - a.val) a.val * (sign q * mulMono 1 (n - q - 2 - a.val) * p.2 a.val) else 0) =
          srf (fun b : Fin (n - (q + 1)) => sign q * (mulMono (n - q - 2 - b.val + 1) b.val * mulMono 1 (n - q - 2 - b.val)) * p.2 b.val) := by
        rw [hcast_sum hlen (fun a => if a + q + 2 ≤ n then mulMono (n - q - 1 - a) a * (sign q * mulMono 1 (n - q - 2 - a) * p.2 a) else 0)]
        have heq : srf (fun a : Fin (n - (q + 1) + 1) => if a.val + q + 2 ≤ n then mulMono (n - q - 1 - a.val) a.val * (sign q * mulMono 1 (n - q - 2 - a.val) * p.2 a.val) else 0) =
            srf (fun a : Fin (n - (q + 1) + 1) => if a.val < n - (q + 1) then sign q * (mulMono (n - q - 2 - a.val + 1) a.val * mulMono 1 (n - q - 2 - a.val)) * p.2 a.val else 0) := by
          apply srfE; intro a; by_cases h : a.val < n - (q + 1)
          · rw [if_pos (by omega), if_pos h]
            have he1 : n - q - 2 - a.val + 1 = n - q - 1 - a.val := by omega
            rw [he1, ← Rat.mul_assoc, ← Rat.mul_assoc, Rat.mul_comm (mulMono (n - q - 1 - a.val) a.val) (sign q), Rat.mul_assoc (sign q)]
          · rw [if_neg (by omega), if_neg h]
        rw [heq]; exact hpad (n - (q + 1)) 1 (fun b => sign q * (mulMono (n - q - 2 - b + 1) b * mulMono 1 (n - q - 2 - b)) * p.2 b)
      rw [h1, h2, ← srfA]
      have hcomb : srf (fun b : Fin (n - (q + 1)) =>
          mulMono (n - q - 2 - b.val) (b.val + 1) * mulMono 1 b.val * p.2 b.val +
          sign q * (mulMono (n - q - 2 - b.val + 1) b.val * mulMono 1 (n - q - 2 - b.val)) * p.2 b.val) =
          srf (fun b : Fin (n - (q + 1)) =>
            (if (n - q - 2) % 2 = 0 then (1 + sign q) * mulMono (n - q - 2 - b.val) b.val else 0) * p.2 b.val) := by
        apply srfE; intro b
        rw [← Rat.add_mul, hpar_id (n - q - 2 - b.val) b.val q]
        have hsum : (n - q - 2 - b.val) + b.val = n - q - 2 := by have := b.isLt; omega
        rw [hsum]
      rw [hcomb]
      by_cases hev : (n - q - 2) % 2 = 0
      · rw [if_pos hev, ← srfS]; apply srfE; intro b
        rw [if_pos hev, Rat.mul_assoc]
        have heq : n - (q + 1) - 1 - b.val = n - q - 2 - b.val := by omega
        rw [heq]
      · rw [if_neg hev]; apply srfZ; intro b; rw [if_neg hev, Rat.zero_mul]
    · have hc2 : ¬ (q + 1 ≥ 1 ∧ (q + 1) + 1 ≤ n) := by omega
      rw [dif_neg hc2]
      have hR0 : (if (n - q - 2) % 2 = 0 then (1 + sign q) * 0 else 0) = 0 := by
        by_cases h : (n - q - 2) % 2 = 0 <;> simp [h, Rat.mul_zero]
      rw [hR0]
      by_cases hc1 : q ≥ 1 ∧ q + 1 ≤ n
      · rw [dif_pos hc1]; apply srfZ; intro a
        have ha0 : a.val = 0 := by have := a.isLt; omega
        rw [if_pos ⟨hq_ge1, by omega⟩, if_neg (by omega), if_neg (by omega), Rat.add_zero, Rat.mul_zero]
      · rw [dif_neg hc1]
theorem Phi_b_eq (q : Nat) {n : Nat} (c : Chain (q + 1) n) :
    Phi q (b c) = tAP q n (dP (q + 1) n (pT (azC c))) := by
  rw [phiTilde_bPrime]
  unfold Phi
  have hlin : ∀ (F G : Chain (q + 1) n → Rat × Rat),
      (F chainZero = (0, 0)) → (∀ x y, F (chainAdd x y) = ((F x).1 + (F y).1, (F x).2 + (F y).2)) →
      (∀ α x, F (chainSmul α x) = (α * (F x).1, α * (F x).2)) →
      (G chainZero = (0, 0)) → (∀ x y, G (chainAdd x y) = ((G x).1 + (G y).1, (G x).2 + (G y).2)) →
      (∀ α x, G (chainSmul α x) = (α * (G x).1, α * (G x).2)) →
      (∀ t, F (delta t) = G (delta t)) → F c = G c := by
    intro F G hF0 hFa hFs hG0 hGa hGs hbase
    have hfold_eq : ∀ (l : List (Tuple (q + 1) n)) (acc : Chain (q + 1) n),
        F acc = G acc →
        F (l.foldl (fun a t => chainAdd a (chainSmul (c t) (delta t))) acc) =
        G (l.foldl (fun a t => chainAdd a (chainSmul (c t) (delta t))) acc) := by
      intro l; induction l with
      | nil => intro acc h; exact h
      | cons x xs ih => intro acc h; apply ih; rw [hFa, hGa, hFs, hGs, h, hbase x]
    have hc : c = (allTuples (q + 1) n).foldl (fun a t => chainAdd a (chainSmul (c t) (delta t))) chainZero := by
      funext u
      have hfold : ∀ (l : List (Tuple (q + 1) n)) (acc : Chain (q + 1) n),
          l.foldl (fun a t => chainAdd a (chainSmul (c t) (delta t))) acc u =
          l.foldl (fun a t => a + c t * delta t u) (acc u) := by
        intro l; induction l with
        | nil => intro acc; rfl
        | cons x xs ih => intro acc; exact ih (chainAdd acc (chainSmul (c x) (delta x)))
      rw [hfold]; exact (congrFun (linExt_delta_id c) u).symm
    rw [hc]; exact hfold_eq _ chainZero (by rw [hF0, hG0])
  have htP0 : tAP q n pZero = (0, 0) := by
    unfold tAP pZero; apply Prod.ext
    · by_cases h : q ≤ n
      · rw [dif_pos h]; apply srfZ; intro a; exact Rat.mul_zero _
      · rw [dif_neg h]
    · by_cases h : q ≥ 1 ∧ q + 1 ≤ n
      · rw [dif_pos h]; apply srfZ; intro a; exact Rat.mul_zero _
      · rw [dif_neg h]
  have htPa : ∀ p1 p2, tAP q n (pAdd p1 p2) = ((tAP q n p1).1 + (tAP q n p2).1, (tAP q n p1).2 + (tAP q n p2).2) := by
    intro p1 p2; unfold tAP pAdd; apply Prod.ext
    · dsimp only; by_cases h : q ≤ n
      · simp only [h, ↓reduceDIte]; rw [← srfA]; apply srfE; intro a; exact Rat.mul_add _ _ _
      · simp only [h, ↓reduceDIte]; exact (Rat.add_zero 0).symm
    · dsimp only; by_cases h : q ≥ 1 ∧ q + 1 ≤ n
      · simp only [h, and_self, ↓reduceDIte]; rw [← srfA]; apply srfE; intro a; exact Rat.mul_add _ _ _
      · simp only [h, ↓reduceDIte]; exact (Rat.add_zero 0).symm
  have htPs : ∀ α p, tAP q n (pSmul α p) = (α * (tAP q n p).1, α * (tAP q n p).2) := by
    intro α p; unfold tAP pSmul; apply Prod.ext
    · dsimp only; by_cases h : q ≤ n
      · simp only [h, ↓reduceDIte]; rw [← srfS]; apply srfE; intro a
        rw [← Rat.mul_assoc, Rat.mul_comm _ α, Rat.mul_assoc]
      · simp only [h, ↓reduceDIte]; exact (Rat.mul_zero α).symm
    · dsimp only; by_cases h : q ≥ 1 ∧ q + 1 ≤ n
      · simp only [h, and_self, ↓reduceDIte]; rw [← srfS]; apply srfE; intro a
        rw [← Rat.mul_assoc, Rat.mul_comm _ α, Rat.mul_assoc]
      · simp only [h, ↓reduceDIte]; exact (Rat.mul_zero α).symm
  have ha0 : ∀ {k : Nat}, azC (chainZero : Chain k n) = chainZero := by intro k; unfold azC; exact leZ _
  have haa : ∀ {k : Nat} (x y : Chain k n), azC (chainAdd x y) = chainAdd (azC x) (azC y) := by
    intro k x y; unfold azC; exact leA _ x y
  have has : ∀ {k : Nat} α (x : Chain k n), azC (chainSmul α x) = chainSmul α (azC x) := by
    intro k α x; unfold azC; exact leS _ α x
  apply hlin (fun x => tAP q n (pT (azC (b x)))) (fun x => tAP q n (pT (bp (azC x))))
  · rw [b_zero, ha0, phiTilde_zero, htP0]
  · intro x y; rw [b_add, haa, phiTilde_add, htPa]
  · intro α x; rw [b_smul, has, phiTilde_smul, htPs]
  · rw [ha0, bPrime_zero, phiTilde_zero, htP0]
  · intro x y; rw [haa, bPrime_add, phiTilde_add, htPa]
  · intro α x; rw [has, bPrime_smul, phiTilde_smul, htPs]
  intro t
  unfold b azC bp
  rw [leD, leD, leD]; unfold bBasis bpB
  rw [leA, leSCF, phiTilde_add, htPa]
  change ((tAP q n (pT (sumChainFin fun i : Fin (q + 1) =>
      linExt (fun s => delta (azT s))
        (chainSmul (sign i.val * mulMono (t.1 ⟨i.val, by omega⟩) (t.1 ⟨i.val + 1, by omega⟩)) (delta (faceTuple i t)))))).1 +
      (tAP q n (pT (linExt (fun s => delta (azT s))
        (chainSmul (sign (q + 1) * mulMono (t.1 ⟨q + 1, Nat.lt_succ_self (q + 1)⟩) (t.1 ⟨0, Nat.zero_lt_succ (q + 1)⟩))
          (delta (faceLastTuple t)))))).1, _) =
    tAP q n (pT (chainAdd
      (sumChainFin fun i : Fin (q + 1) =>
        chainSmul (sign i.val * mulMono ((azT t).1 ⟨i.val, by omega⟩) ((azT t).1 ⟨i.val + 1, by omega⟩))
          (delta (faceTuple i.castSucc (azT t))))
      (chainSmul (sign (q + 1) * mulMono ((azT t).1 ⟨q + 1, by omega⟩) ((azT t).1 ⟨q + 2, Nat.lt_succ_self (q + 2)⟩))
        (delta (faceTuple ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ (azT t))))))
  rw [phiTilde_add, htPa]
  have hfirst : (sumChainFin fun i : Fin (q + 1) =>
      linExt (fun s => delta (azT s))
        (chainSmul (sign i.val * mulMono (t.1 ⟨i.val, by omega⟩) (t.1 ⟨i.val + 1, by omega⟩)) (delta (faceTuple i t)))) =
      sumChainFin fun i : Fin (q + 1) =>
        chainSmul (sign i.val * mulMono ((azT t).1 ⟨i.val, by omega⟩) ((azT t).1 ⟨i.val + 1, by omega⟩))
          (delta (faceTuple i.castSucc (azT t))) := by
    apply congrArg sumChainFin; funext i
    rw [leS, leD]
    have h1 : (azT t).1 ⟨i.val, by omega⟩ = t.1 ⟨i.val, by omega⟩ := by
      unfold azT azF; simp [show i.val < q + 2 by have := i.isLt; omega]
    have h2 : (azT t).1 ⟨i.val + 1, by omega⟩ = t.1 ⟨i.val + 1, by omega⟩ := by
      unfold azT azF; simp [show i.val + 1 < q + 2 by have := i.isLt; omega]
    have hf : azT (faceTuple i t) = faceTuple i.castSucc (azT t) := by
      apply Subtype.ext; funext j; unfold azT azF faceTuple faceFun; dsimp only
      by_cases hj : j.val < q + 1
      · simp only [hj, ↓reduceDIte, Fin.val_castSucc]
        by_cases hji : j.val < i.val
        · simp only [hji, ↓reduceDIte, show j.val < q + 2 by omega]
        · by_cases hje : j.val = i.val
          · simp only [hje, ↓reduceDIte, show i.val < q + 2 by have := i.isLt; omega, show i.val + 1 < q + 2 by have := i.isLt; omega]
          · simp only [hji, hje, ↓reduceDIte, show j.val + 1 < q + 2 by omega]
      · have hj_eq : j.val = q + 1 := by have := j.isLt; omega
        simp only [hj, ↓reduceDIte, Fin.val_castSucc, show ¬ (j.val < i.val) by have := i.isLt; omega,
          show j.val ≠ i.val by have := i.isLt; omega, show ¬ (j.val + 1 < q + 2) by omega]
    rw [h1, h2, hf]
  rw [hfirst]
  have hlast : tAP q n (pT (linExt (fun s => delta (azT s))
      (chainSmul (sign (q + 1) * mulMono (t.1 ⟨q + 1, Nat.lt_succ_self (q + 1)⟩) (t.1 ⟨0, Nat.zero_lt_succ (q + 1)⟩))
        (delta (faceLastTuple t))))) =
      tAP q n (pT (chainSmul (sign (q + 1) * mulMono ((azT t).1 ⟨q + 1, by omega⟩) ((azT t).1 ⟨q + 2, Nat.lt_succ_self (q + 2)⟩))
        (delta (faceTuple ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ (azT t))))) := by
    rw [leS, leD, phiTilde_smul, phiTilde_delta, phiTilde_smul, phiTilde_delta, htPs, htPs]
    have hq1 : (azT t).1 ⟨q + 1, by omega⟩ = t.1 ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ := by
      unfold azT azF; simp
    have hq2 : (azT t).1 ⟨q + 2, Nat.lt_succ_self (q + 2)⟩ = 0 := by
      unfold azT azF; simp
    rw [hq1, hq2, mulMono_zero_right, Rat.mul_one]
    let tL := azT (faceLastTuple t)
    let tR := faceTuple ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ (azT t)
    let a0 := t.1 ⟨0, Nat.zero_lt_succ (q + 1)⟩
    let aLast := t.1 ⟨q + 1, Nat.lt_succ_self (q + 1)⟩
    have hL0 : tL.1 ⟨0, Nat.zero_lt_succ (q + 1)⟩ = a0 + aLast := by
      unfold tL azT azF faceLastTuple faceLastFun; dsimp only; simp only [Nat.zero_lt_succ, ↓reduceDIte]; omega
    have hR0 : tR.1 ⟨0, Nat.zero_lt_succ (q + 1)⟩ = a0 := by
      unfold tR faceTuple faceFun azT azF; simp [a0]
    have hL_mid : aOM tL.1 = aOM tR.1 := by
      unfold aOM; congr 1; funext i
      unfold tL tR azT azF faceLastTuple faceLastFun faceTuple faceFun; dsimp only
      simp only [show i.val + 1 < q + 1 by have := i.isLt; omega, show i.val + 1 ≠ 0 by omega,
        show i.val + 1 < q + 2 by have := i.isLt; omega, ↓reduceDIte]
    apply Prod.ext
    ·
      dsimp only; rw [Rat.mul_assoc]; congr 1
      unfold tAP; dsimp only
      by_cases hq : q ≤ n
      · simp only [hq, ↓reduceDIte]
        by_cases hmid : aOM tR.1 = true
        · have hmbL := sumFin_parity_of_allOddMid tL (by rw [hL_mid]; exact hmid)
          have hmbR := sumFin_parity_of_allOddMid tR hmid
          have hL_lt : a0 + aLast < n - q + 1 := by have := hmbL.1; rw [hL0] at this; omega
          have hR_lt : a0 < n - q + 1 := by have := hmbR.1; rw [hR0] at this; omega
          rw [srf1 ⟨a0 + aLast, hL_lt⟩ _ (fun a ha => by
            rw [phiTildeBasis_u_eq, hL_mid, hL0]
            have hne : a.val ≠ a0 + aLast := fun h => ha (Fin.ext h)
            rw [if_neg (fun hc => hne hc.2), Rat.mul_zero])]
          rw [srf1 ⟨a0, hR_lt⟩ _ (fun a ha => by
            rw [phiTildeBasis_u_eq, hR0]
            have hne : a.val ≠ a0 := fun h => ha (Fin.ext h)
            rw [if_neg (fun hc => hne hc.2), Rat.mul_zero])]
          rw [phiTildeBasis_u_eq, phiTildeBasis_u_eq, hL_mid, hL0, hR0]
          dsimp only; rw [if_pos ⟨hmid, rfl⟩, if_pos ⟨hmid, rfl⟩, Rat.mul_one, Rat.mul_one]
          have hL_end : tL.1 ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ = 0 := by
            unfold tL azT azF; simp
          have hR_end : tR.1 ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ = aLast := by
            unfold tR faceTuple faceFun azT azF; simp [aLast]
          have hpL : (n - q - (a0 + aLast)) % 2 = 0 := by have := hmbL.2; rw [hL0, hL_end] at this; exact this
          have hpR : (n - q - a0) % 2 = aLast % 2 := by have := hmbR.2; rw [hR0, hR_end] at this; exact this
          rw [mulMono_eq_one (by omega : ¬ ((n - q - (a0 + aLast)) % 2 = 1 ∧ (a0 + aLast) % 2 = 1)), Rat.mul_one]
          unfold mulMono; rw [hpR]
        · have hmf : aOM tR.1 = false := by cases h' : aOM tR.1 <;> simp_all
          have hL0' : srf (fun a : Fin (n - q + 1) => mulMono (n - q - a.val) a.val * (pTB tL).1 a.val) = 0 :=
            srfZ _ (fun a => by rw [phiTildeBasis_u_eq, hL_mid, hmf]; simp [Rat.mul_zero])
          have hR0' : srf (fun a : Fin (n - q + 1) => mulMono (n - q - a.val) a.val * (pTB tR).1 a.val) = 0 :=
            srfZ _ (fun a => by rw [phiTildeBasis_u_eq, hmf]; simp [Rat.mul_zero])
          rw [hL0', hR0', Rat.mul_zero]
      · simp only [hq, ↓reduceDIte, Rat.mul_zero]
    ·
      dsimp only; rw [Rat.mul_assoc]; congr 1
      cases q with
      | zero => unfold tAP; simp [Rat.mul_zero]
      | succ q' =>
        unfold tAP; dsimp only
        by_cases hq : q' + 1 ≥ 1 ∧ (q' + 1) + 1 ≤ n
        · simp only [hq, and_self, ↓reduceDIte]
          have hL_tail : aOT tL.1 = aOT tR.1 := by
            unfold aOT; congr 1; funext i
            unfold tL tR azT azF faceLastTuple faceLastFun faceTuple faceFun; dsimp only
            simp only [show i.val + 2 < q' + 2 by have := i.isLt; omega, show i.val + 2 ≠ 0 by omega,
              show i.val + 2 < q' + 3 by have := i.isLt; omega, ↓reduceDIte]
          have hL1 : tL.1 ⟨1, by omega⟩ = t.1 ⟨1, by omega⟩ := by
            unfold tL azT azF faceLastTuple faceLastFun; simp
          have hR1 : tR.1 ⟨1, by omega⟩ = t.1 ⟨1, by omega⟩ := by
            unfold tR faceTuple faceFun azT azF; simp
          by_cases htail : aOT tR.1 = true
          · have htbL := sumFin_parity_of_allOddTail tL (by rw [hL_tail]; exact htail)
            have htbR := sumFin_parity_of_allOddTail tR htail
            have hL_end : tL.1 ⟨q' + 2, Nat.lt_succ_self (q' + 2)⟩ = 0 := by
              unfold tL azT azF; simp
            have hR_end : tR.1 ⟨q' + 2, Nat.lt_succ_self (q' + 2)⟩ = aLast := by
              unfold tR faceTuple faceFun azT azF; simp [aLast]
            let a1 := t.1 ⟨1, by omega⟩
            have hsum_shift : ∀ (m k : Nat) (f : Nat → Rat) (g : Nat → Rat),
                (∀ b, b < k → f b = 0) →
                (∀ b, b + k ≥ m → g b = 0) →
                (∀ b, b + k < m → f (b + k) = g b) →
                srf (fun a : Fin m => f a.val) = srf (fun b : Fin m => g b.val) := by
              intro m k f g hf0 hg0 hfg
              by_cases hkm : k ≤ m
              · have h1 : srf (fun a : Fin m => f a.val) = srf (fun b : Fin (m - k) => f (b.val + k)) := by
                  have hlen : k + (m - k) = m := by omega
                  have hshift_r : ∀ (r d : Nat) (h : Nat → Rat), (∀ x, x < r → h x = 0) →
                      srf (fun a : Fin (r + d) => h a.val) = srf (fun b : Fin d => h (b.val + r)) := by
                    intro r d h hr; induction r generalizing h with
                    | zero =>
                      have h0 : 0 + d = d := Nat.zero_add d
                      have hcast : srf (fun a : Fin (0 + d) => h a.val) = srf (fun a : Fin d => h a.val) := by
                        have hgen : ∀ {m1 m2 : Nat} (hm : m1 = m2), srf (fun a : Fin m1 => h a.val) = srf (fun a : Fin m2 => h a.val) := by
                          intro m1 m2 hm; subst hm; rfl
                        exact hgen h0
                      rw [hcast]; apply srfE; intro b; rw [Nat.add_zero]
                    | succ r ih =>
                      have hstep : r + 1 + d = (r + d) + 1 := by omega
                      have hcast : srf (fun a : Fin (r + 1 + d) => h a.val) = srf (fun a : Fin ((r + d) + 1) => h a.val) := by
                        have hgen : ∀ {m1 m2 : Nat} (hm : m1 = m2), srf (fun a : Fin m1 => h a.val) = srf (fun a : Fin m2 => h a.val) := by
                          intro m1 m2 hm; subst hm; rfl
                        exact hgen hstep
                      rw [hcast, srfSF, hr 0 (by omega), Rat.zero_add]
                      have := ih (fun x => h (x + 1)) (fun x hx => hr (x + 1) (by omega))
                      rw [this]; apply srfE; intro b
                      have heq : b.val + r + 1 = b.val + (r + 1) := by omega
                      rw [heq]
                  have hcast : srf (fun a : Fin m => f a.val) = srf (fun a : Fin (k + (m - k)) => f a.val) := by
                    have hgen : ∀ {m1 m2 : Nat} (hm : m1 = m2), srf (fun a : Fin m1 => f a.val) = srf (fun a : Fin m2 => f a.val) := by
                      intro m1 m2 hm; subst hm; rfl
                    exact hgen hlen.symm
                  rw [hcast, hshift_r k (m - k) f hf0]
                have h2 : srf (fun b : Fin m => g b.val) = srf (fun b : Fin (m - k) => g b.val) := by
                  have hlen : (m - k) + k = m := by omega
                  have hpad_r : ∀ (d : Nat), srf (fun b : Fin ((m - k) + d) => g b.val) = srf (fun b : Fin (m - k) => g b.val) := by
                    intro d; induction d with
                    | zero => rfl
                    | succ d ih =>
                      change srf (fun b : Fin ((m - k) + d) => g b.val) + g ((m - k) + d) = _
                      rw [hg0 _ (by omega), Rat.add_zero, ih]
                  have hcast : srf (fun b : Fin m => g b.val) = srf (fun b : Fin ((m - k) + k) => g b.val) := by
                    have hgen : ∀ {m1 m2 : Nat} (hm : m1 = m2), srf (fun b : Fin m1 => g b.val) = srf (fun b : Fin m2 => g b.val) := by
                      intro m1 m2 hm; subst hm; rfl
                    exact hgen hlen.symm
                  rw [hcast, hpad_r k]
                rw [h1, h2]; apply srfE; intro b; exact hfg b.val (by have := b.isLt; omega)
              · rw [srfZ _ (fun a => hf0 a.val (by have := a.isLt; omega)),
                    srfZ _ (fun b => hg0 b.val (by omega))]
            rw [← srfS]
            apply hsum_shift (n - (q' + 1)) aLast
              (fun a => mulMono aLast a0 * (mulMono (n - (q' + 1) - 1 - a) a * (pTB tL).2 a))
              (fun b => mulMono (n - (q' + 1) - 1 - b) b * (pTB tR).2 b)
            · intro b hb; unfold pTB; dsimp only; rw [hL0]
              rw [if_neg (fun hc => by omega), Rat.mul_zero, Rat.mul_zero]
            · intro b hb; unfold pTB; dsimp only; rw [hR0, hR1]
              have h1 := htbR.1; rw [hR0, hR1, hR_end] at h1
              rw [if_neg (fun hc => by dsimp only [a0, a1, aLast] at hc h1 hb; omega), Rat.mul_zero]
            · intro b hb; unfold pTB; dsimp only; rw [hL_tail, hL0, hL1, hR0, hR1]
              by_cases hc : a0 ≤ b ∧ b + 2 ≤ a0 + a1 ∧ (a0 + a1 - b) % 2 = 0
              · have hcL : a0 + aLast ≤ b + aLast ∧ (b + aLast) + 2 ≤ a0 + aLast + a1 ∧ (a0 + aLast + a1 - (b + aLast)) % 2 = 0 := by omega
                rw [if_pos ⟨htail, hcL⟩, if_pos ⟨htail, hc⟩]
                have hpL : (n - (q' + 1) - 1 - (b + aLast)) % 2 = 0 := by
                  have h1 := htbL.1; have h2 := htbL.2; rw [hL0, hL1, hL_end] at h1 h2
                  dsimp only [a0, a1, aLast] at h1 h2 hc ⊢; omega
                have hpR : (n - (q' + 1) - 1 - b) % 2 = aLast % 2 := by
                  have h1 := htbR.1; have h2 := htbR.2; rw [hR0, hR1, hR_end] at h1 h2
                  dsimp only [a0, a1, aLast] at h1 h2 hc ⊢; omega
                rw [mulMono_eq_one (by omega : ¬ ((n - (q' + 1) - 1 - (b + aLast)) % 2 = 1 ∧ (b + aLast) % 2 = 1)), Rat.one_mul]
                have hmR : mulMono (n - (q' + 1) - 1 - b) b = mulMono aLast (a0 + a1) := by
                  unfold mulMono
                  have hbp : b % 2 = (a0 + a1) % 2 := by omega
                  rw [hpR, hbp]
                rw [hmR]
                have hm3 : mulMono aLast a0 * mulMono (a0 + aLast) a1 = mulMono aLast (a0 + a1) * mulMono a0 a1 := by
                  rw [Nat.add_comm a0 aLast, ← mulMono_3 aLast a0 a1, Rat.mul_comm]
                have hpull : ∀ x y z : Rat, x * (y * z) = y * (x * z) := fun x y z => by
                  rw [← Rat.mul_assoc, Rat.mul_comm x y, Rat.mul_assoc]
                rw [hpull (mulMono aLast a0), hm3, ← hpull (mulMono aLast (a0 + a1))]
              · have hcL : ¬ (a0 + aLast ≤ b + aLast ∧ (b + aLast) + 2 ≤ a0 + aLast + a1 ∧ (a0 + aLast + a1 - (b + aLast)) % 2 = 0) := by omega
                rw [if_neg (fun h => hcL h.2), if_neg (fun h => hc h.2), Rat.mul_zero, Rat.mul_zero, Rat.mul_zero]
          · have htf : aOT tR.1 = false := by cases h' : aOT tR.1 <;> simp_all
            have hL0' : srf (fun a : Fin (n - (q' + 1)) => mulMono (n - (q' + 1) - 1 - a.val) a.val * (pTB tL).2 a.val) = 0 :=
              srfZ _ (fun a => by unfold pTB; dsimp only; rw [hL_tail, htf]; simp [Rat.mul_zero])
            have hR0' : srf (fun a : Fin (n - (q' + 1)) => mulMono (n - (q' + 1) - 1 - a.val) a.val * (pTB tR).2 a.val) = 0 :=
              srfZ _ (fun a => by unfold pTB; dsimp only; rw [htf]; simp [Rat.mul_zero])
            rw [hL0', hR0', Rat.mul_zero]
        · simp only [hq, ↓reduceDIte, Rat.mul_zero]
  rw [hlast]
theorem Phi_cycle_even_u {q n : Nat} (z : Chain (q + 1) n) (hz : b z = chainZero)
    (hn : n % 2 = 0) (hm : (q + 1) % 2 = 0) : (Phi (q + 1) z).1 = 0 := by
  have h1 := congrArg Prod.fst (Phi_b_eq q z)
  rw [hz] at h1
  have h0 : (Phi q (chainZero : Chain q n)).1 = 0 := by
    unfold Phi tAP azC; rw [leZ, phiTilde_zero]; unfold pZero; dsimp only
    by_cases h : q ≤ n
    · rw [dif_pos h]; apply srfZ; intro a; exact Rat.mul_zero _
    · rw [dif_neg h]
  rw [h0, (tensorA_P_dP q n (pT (azC z))).1] at h1
  have hev : (n - q - 1) % 2 = 0 := by omega
  by_cases hle : q + 1 ≤ n
  · rw [if_pos hev] at h1
    have hsq : sign (q + 1) = 1 := sign_even hm
    rw [hsq] at h1
    have h2 : ((1 : Rat) + 1) ≠ 0 := rat_one_add_one_ne_zero
    have hmul : ((1 : Rat) + 1) * (Phi (q + 1) z).1 = 0 := h1.symm
    rcases Rat.mul_eq_zero.mp hmul with hc | hc
    · exact absurd hc h2
    · exact hc
  · unfold Phi tAP; dsimp only; rw [dif_neg hle]
theorem Phi_cycle_even_v {q' n : Nat} (z : Chain (q' + 2) n) (hz : b z = chainZero)
    (hn : n % 2 = 0) (hm : (q' + 2) % 2 = 1) : (Phi (q' + 2) z).2 = 0 := by
  have h1 := congrArg Prod.snd (Phi_b_eq (q' + 1) z)
  rw [hz] at h1
  have h0 : (Phi (q' + 1) (chainZero : Chain (q' + 1) n)).2 = 0 := by
    unfold Phi tAP azC; rw [leZ, phiTilde_zero]; unfold pZero; dsimp only
    by_cases h : q' + 1 ≥ 1 ∧ (q' + 1) + 1 ≤ n
    · rw [dif_pos h]; apply srfZ; intro a; exact Rat.mul_zero _
    · rw [dif_neg h]
  rw [h0, (tensorA_P_dP (q' + 1) n (pT (azC z))).2 (by omega)] at h1
  by_cases hle : (q' + 2) + 1 ≤ n
  · have hev : (n - (q' + 1) - 2) % 2 = 0 := by omega
    rw [if_pos hev] at h1
    have hsq : sign (q' + 1) = 1 := sign_even (by omega)
    rw [hsq] at h1
    have h2 : ((1 : Rat) + 1) ≠ 0 := rat_one_add_one_ne_zero
    have hmul : ((1 : Rat) + 1) * (Phi (q' + 2) z).2 = 0 := h1.symm
    rcases Rat.mul_eq_zero.mp hmul with hc | hc
    · exact absurd hc h2
    · exact hc
  · unfold Phi tAP; dsimp only; rw [dif_neg (by omega)]
theorem chainSmul_zero_left {q n : Nat} (c : Chain q n) : chainSmul 0 c = chainZero := by
  funext u; unfold chainSmul chainZero; exact Rat.zero_mul (c u)
theorem rat_natCast_succ (m : Nat) : ((m + 1 : Nat) : Rat) = (m : Rat) + 1 :=
  Rat.natCast_add m 1
theorem icbZ (q n : Nat) : IsCyclicBoundary q n chainZero :=
  ⟨chainZero, chainZero, by
    rw [b_zero]
    have h0 : cycOp (chainZero : Chain q n) = chainZero := by unfold cycOp; exact leZ _
    rw [h0]
    funext u; unfold chainAdd chainSub chainZero; rw [Rat.sub_self, Rat.add_zero]⟩
theorem icbA {q n : Nat} {c1 c2 : Chain q n}
    (h1 : IsCyclicBoundary q n c1) (h2 : IsCyclicBoundary q n c2) :
    IsCyclicBoundary q n (chainAdd c1 c2) := by
  rcases h1 with ⟨v1, w1, rfl⟩
  rcases h2 with ⟨v2, w2, rfl⟩
  refine ⟨chainAdd v1 v2, chainAdd w1 w2, ?_⟩
  rw [b_add]
  have hc : cycOp (chainAdd w1 w2) = chainAdd (cycOp w1) (cycOp w2) := by unfold cycOp; exact leA _ w1 w2
  rw [hc]
  funext u; unfold chainAdd chainSub; dsimp only
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add]
  have hre : ∀ a1 b1 c1 a2 b2 c2 : Rat,
      (a1 + (b1 + c1)) + (a2 + (b2 + c2)) = (a1 + a2) + ((b1 + b2) + (c1 + c2)) := fun a1 b1 c1 a2 b2 c2 => by
    rw [Rat.add_assoc a1, Rat.add_assoc a1]
    congr 1
    rw [Rat.add_assoc b1, ← Rat.add_assoc c1 a2, Rat.add_comm c1 a2, Rat.add_assoc a2 c1,
      ← Rat.add_assoc b1 a2, Rat.add_comm b1 a2, Rat.add_assoc a2 b1, Rat.add_assoc b1]
    congr 1
    rw [← Rat.add_assoc c1 b2, Rat.add_comm c1 b2, Rat.add_assoc b2, ← Rat.add_assoc b1 b2]
  exact hre _ _ _ _ _ _
theorem icbS {q n : Nat} (α : Rat) {c : Chain q n}
    (h : IsCyclicBoundary q n c) : IsCyclicBoundary q n (chainSmul α c) := by
  rcases h with ⟨v, w, rfl⟩
  refine ⟨chainSmul α v, chainSmul α w, ?_⟩
  rw [b_smul]
  have hc : cycOp (chainSmul α w) = chainSmul α (cycOp w) := by unfold cycOp; exact leS _ α w
  rw [hc]
  funext u; unfold chainSmul chainAdd chainSub; dsimp only
  rw [Rat.mul_add, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg]
theorem icbSub {q n : Nat} {c1 c2 : Chain q n}
    (h1 : IsCyclicBoundary q n c1) (h2 : IsCyclicBoundary q n c2) :
    IsCyclicBoundary q n (chainSub c1 c2) := by
  have hsub : chainSub c1 c2 = chainAdd c1 (chainSmul (-1) c2) := by
    funext u; unfold chainSub chainAdd chainSmul
    rw [Rat.sub_eq_add_neg, Rat.neg_mul, Rat.one_mul]
  rw [hsub]; exact icbA h1 (icbS (-1) h2)
theorem icbB {q n : Nat} (v : Chain (q + 1) n) :
    IsCyclicBoundary q n (b v) :=
  ⟨v, chainZero, by
    have h0 : cycOp (chainZero : Chain q n) = chainZero := by unfold cycOp; exact leZ _
    rw [h0]; funext u; unfold chainAdd chainSub chainZero; rw [Rat.sub_self, Rat.add_zero]⟩
theorem icbBOp {q n : Nat} (u : Chain q n) :
    IsCyclicBoundary (q + 1) n (BOp u) :=
  ⟨chainZero, sM1 (normOp u), by
    unfold BOp; rw [b_zero]; funext t; unfold chainAdd chainZero; exact (Rat.zero_add _).symm⟩
theorem H_zero (q n : Nat) : H q (chainZero : Chain q n) = chainZero := by
  unfold H azC tA; rw [leZ, HTilde_zero, leZ]
theorem isCyclicBoundary_sub_Psi {q n : Nat} (z : Chain (q + 1) n) (hz : b z = chainZero) :
    IsCyclicBoundary (q + 1) n (chainSub z (Psi (q + 1) n (Phi (q + 1) z))) := by
  have h := b_H_add_H_b q z
  rw [hz, H_zero, chainAdd_zero] at h
  rw [← h]
  exact icbB (H (q + 1) z)
theorem psi1Chain_eq_repCycle {m n : Nat} (hodd : n % 2 = 1) (hm1 : 1 ≤ m) (hmn : m < n) :
    p1C m n = repCycle m n := by
  unfold p1C repCycle
  have hn0 : n ≠ 0 := by omega
  have hm0 : m ≠ 0 := by omega
  have hle : m ≤ n := by omega
  rw [dif_pos hle, dif_neg hn0, dif_neg hm0, dif_pos ⟨hodd, hmn⟩]
  apply congrArg delta; apply Subtype.ext; funext j
  unfold p1T p1F repFun; rfl
theorem b_psi1Tuple {k n : Nat} (h : k + 1 ≤ n) :
    b (delta (p1T (k + 1) n h)) =
      chainSmul ((1 + sign (k + 1)) * mulMono 1 (n - (k + 1))) (delta (p1T k n (by omega))) := by
  unfold b; rw [leD]; unfold bBasis
  have h0_eq : faceTuple ⟨0, Nat.zero_lt_succ k⟩ (p1T (k + 1) n h) = p1T k n (by omega) := by
    apply Subtype.ext; funext j; unfold faceTuple faceFun p1T p1F; dsimp only
    by_cases hj : j.val = 0
    · simp only [hj, Nat.lt_irrefl, ↓reduceDIte, show (0 : Nat) + 1 ≠ 0 by omega, ↓reduceIte]; omega
    · simp only [show ¬ (j.val < 0) by omega, hj, ↓reduceDIte, show j.val + 1 ≠ 0 by omega, ↓reduceIte]
  have hlast_eq : faceLastTuple (p1T (k + 1) n h) = p1T k n (by omega) := by
    apply Subtype.ext; funext j; unfold faceLastTuple faceLastFun p1T p1F; dsimp only
    by_cases hj : j.val = 0
    · simp only [hj, ↓reduceDIte, show k + 1 ≠ 0 by omega, ↓reduceIte]; omega
    · simp only [hj, ↓reduceDIte, ↓reduceIte]
  have hsum : sumChainFin (fun i : Fin (k + 1) =>
      chainSmul (sign i.val * mulMono ((p1T (k + 1) n h).1 ⟨i.val, by omega⟩) ((p1T (k + 1) n h).1 ⟨i.val + 1, by omega⟩))
        (delta (faceTuple i (p1T (k + 1) n h)))) =
      chainSmul (mulMono 1 (n - (k + 1))) (delta (p1T k n (by omega))) := by
    funext u; rw [scfA]
    rw [srf1 ⟨0, Nat.zero_lt_succ k⟩ _ (fun i hi => by
      have hi0 : i.val ≠ 0 := fun h0 => hi (Fin.ext h0)
      unfold chainSmul p1T p1F; dsimp only
      simp only [hi0, show i.val + 1 ≠ 0 by omega, ↓reduceIte]
      have hm11 : mulMono 1 1 = 0 := by unfold mulMono; rfl
      rw [hm11, Rat.mul_zero, Rat.zero_mul])]
    rw [h0_eq]; unfold chainSmul p1T p1F; dsimp only
    simp only [show (0 : Nat) + 1 ≠ 0 by omega, ↓reduceIte]
    rw [sign_even (by omega), Rat.one_mul, mulMono_comm]
  rw [hsum, hlast_eq]
  have hv0 : (p1T (k + 1) n h).1 ⟨0, Nat.zero_lt_succ (k + 1)⟩ = n - (k + 1) := by unfold p1T p1F; simp
  have hvk : (p1T (k + 1) n h).1 ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = 1 := by unfold p1T p1F; simp
  rw [hv0, hvk]
  funext u; unfold chainAdd chainSmul; rw [Rat.add_mul, Rat.one_mul, Rat.add_mul]
theorem b_psi1Tuple_zero {k n : Nat} (h : k + 1 ≤ n)
    (hpar : (k + 1) % 2 = 1 ∨ (n - (k + 1)) % 2 = 1) :
    b (delta (p1T (k + 1) n h)) = chainZero := by
  rw [b_psi1Tuple h]
  have h0 : (1 + sign (k + 1)) * mulMono 1 (n - (k + 1)) = 0 := by
    rcases hpar with hk | hw
    · rw [sign_odd hk, Rat.add_neg_cancel, Rat.zero_mul]
    · have hm : mulMono 1 (n - (k + 1)) = 0 := by unfold mulMono; simp [hw]
      rw [hm, Rat.mul_zero]
  rw [h0]; exact chainSmul_zero_left _
theorem b_BOp_psi1_zero {q n : Nat} (h : q ≤ n)
    (hpar : q = 0 ∨ q % 2 = 1 ∨ (n - q) % 2 = 1) :
    b (BOp (delta (p1T q n h))) = chainZero := by
  cases q with
  | zero => exact b_BOp_zero _
  | succ k =>
    rw [b_BOp_succ]
    have hpar' : (k + 1) % 2 = 1 ∨ (n - (k + 1)) % 2 = 1 := by
      rcases hpar with h0 | hk | hw
      · omega
      · exact Or.inl hk
      · exact Or.inr hw
    rw [b_psi1Tuple_zero h hpar']
    have hB0 : BOp (chainZero : Chain k n) = chainZero := by
      unfold BOp sM1 normOp cycOp
      rw [leZ, leZ]; dsimp only; rw [leZ]
      funext u; unfold chainSub chainZero; exact Rat.sub_self
    rw [hB0]; exact chainSmul_zero _
theorem Phi_BOp_psi1 {q n : Nat} (h : q ≤ n) :
    Phi (q + 1) (BOp (delta (p1T q n h))) =
      (if (q + 1) % 2 = 1 ∧ (n - q) % 2 = 1 then ((q + 1 : Nat) : Rat) else 0,
       sign q * (((n - q) / 2 : Nat) : Rat)) := by
  have hcyc_zero : pT (azC (cycOp (sM1 (normOp (delta (p1T q n h)))))) = pZero := by
    unfold normOp sM1 cycOp azC
    rw [leD]; unfold normBasis
    rw [leSCF, leSCF, leSCF]
    have hsum0 : ∀ {m : Nat} (f : Fin m → Chain (q + 2) n),
        (∀ i : Fin m, pT (f i) = pZero) → pT (sumChainFin f) = pZero := by
      intro m; induction m with
      | zero => intro f _; exact phiTilde_zero
      | succ m ih =>
        intro f hf
        change pT (chainAdd (sumChainFin (fun i : Fin m => f i.castSucc)) (f ⟨m, Nat.lt_succ_self m⟩)) = pZero
        rw [phiTilde_add, ih _ (fun i => hf i.castSucc), hf ⟨m, Nat.lt_succ_self m⟩]
        unfold pAdd pZero; apply Prod.ext <;> funext a <;> exact Rat.add_zero 0
    apply hsum0; intro k
    rw [leS, leD, leS, leD, leS, leS,
      leD, phiTilde_smul, phiTilde_smul, phiTilde_delta]
    have h1_zero : (azT (cycTuple (s1T (rT k.val (p1T q n h))))).1 ⟨1, by omega⟩ = 0 := by
      unfold azT azF cycTuple cycFun s1T; dsimp only
      simp only [show (1 : Nat) < q + 2 by omega, ↓reduceDIte, show (1 : Nat) ≠ 0 by omega, ↓reduceDIte]
    have hmid_f : aOM (azT (cycTuple (s1T (rT k.val (p1T q n h))))).1 = false := by
      cases h' : aOM (azT (cycTuple (s1T (rT k.val (p1T q n h))))).1 with
      | false => rfl
      | true =>
        exfalso
        have h0 := (allOddMid_iff _).mp h' ⟨0, Nat.zero_lt_succ q⟩
        rw [h1_zero] at h0; omega
    unfold pSmul pTB pZero; apply Prod.ext <;> funext a <;> dsimp only
    · rw [hmid_f]; simp [Rat.mul_zero]
    · rw [h1_zero, if_neg (fun hc => by omega), Rat.mul_zero, Rat.mul_zero]
  unfold Phi BOp
  have hsub_eq : chainSub (sM1 (normOp (delta (p1T q n h)))) (cycOp (sM1 (normOp (delta (p1T q n h))))) =
      chainAdd (sM1 (normOp (delta (p1T q n h)))) (chainSmul (-1) (cycOp (sM1 (normOp (delta (p1T q n h)))))) := by
    funext u; unfold chainSub chainAdd chainSmul; rw [Rat.sub_eq_add_neg, Rat.neg_mul, Rat.one_mul]
  rw [hsub_eq]
  have happ_add : ∀ x y : Chain (q + 1) n, azC (chainAdd x y) = chainAdd (azC x) (azC y) := by
    intro x y; unfold azC; exact leA _ x y
  have happ_smul : ∀ α (x : Chain (q + 1) n), azC (chainSmul α x) = chainSmul α (azC x) := by
    intro α x; unfold azC; exact leS _ α x
  rw [happ_add, happ_smul, phiTilde_add, phiTilde_smul, hcyc_zero]
  have hp_add_zero : ∀ p : PChain, pAdd p (pSmul (-1) pZero) = p := by
    intro p; unfold pAdd pSmul pZero; apply Prod.ext <;> funext a <;> (dsimp only; rw [Rat.mul_zero, Rat.add_zero])
  rw [hp_add_zero]
  unfold normOp sM1 azC
  rw [leD]; unfold normBasis
  rw [leSCF, leSCF]
  have hphi_sum : ∀ {m : Nat} (f : Fin m → Chain (q + 2) n),
      pT (sumChainFin f) =
        (fun a => srf (fun i : Fin m => (pT (f i)).1 a),
         fun a => srf (fun i : Fin m => (pT (f i)).2 a)) := by
    intro m; induction m with
    | zero => intro f; change pT chainZero = _; rw [phiTilde_zero]; rfl
    | succ m ih =>
      intro f
      change pT (chainAdd (sumChainFin (fun i : Fin m => f i.castSucc)) (f ⟨m, Nat.lt_succ_self m⟩)) = _
      rw [phiTilde_add, ih (fun i => f i.castSucc)]
      rfl
  rw [hphi_sum]
  have hterm : ∀ k : Fin (q + 1),
      pT (linExt (fun t => delta (azT t))
        (linExt (fun t => delta (s1T t))
          (chainSmul (sign (k.val * q)) (delta (rT k.val (p1T q n h)))))) =
      pSmul (sign (k.val * q)) (pTB (azT (s1T (rT k.val (p1T q n h))))) := by
    intro k
    rw [leS, leD, leS, leD, phiTilde_smul, phiTilde_delta]
  apply Prod.ext
  ·
    unfold tAP; dsimp only
    by_cases hle : q + 1 ≤ n
    · rw [dif_pos hle]
      rw [srf1 ⟨0, Nat.zero_lt_succ (n - (q + 1))⟩ _ (fun a ha => by
        have ha0 : a.val ≠ 0 := fun h0 => ha (Fin.ext h0)
        have hsum0 : srf (fun k : Fin (q + 1) =>
            (pT (linExt (fun t => delta (azT t))
              (linExt (fun t => delta (s1T t))
                (chainSmul (sign (k.val * q)) (delta (rT k.val (p1T q n h))))))).1 a.val) = 0 := by
          apply srfZ; intro k; rw [hterm k]; unfold pSmul pTB; dsimp only
          have h0 : (azT (s1T (rT k.val (p1T q n h)))).1 ⟨0, Nat.zero_lt_succ (q + 2)⟩ = 0 := by
            unfold azT azF s1T; simp
          rw [h0, if_neg (fun hc => ha0 hc.2), Rat.mul_zero]
        rw [hsum0, Rat.mul_zero])]
      rw [mulMono_zero_right, Rat.one_mul]
      by_cases hw : (n - q) % 2 = 1
      · have hodd_k : ∀ k : Fin (q + 1),
            aOM (azT (s1T (rT k.val (p1T q n h)))).1 = true := by
          intro k; rw [allOddMid_iff]; intro i
          unfold azT azF s1T rT p1T p1F; dsimp only
          simp only [show i.val + 1 < q + 2 by have := i.isLt; omega, ↓reduceDIte,
            Nat.add_one_ne_zero, Nat.add_sub_cancel]
          by_cases hmod : (i.val + k.val) % (q + 1) = 0
          · rw [if_pos hmod]; exact hw
          · rw [if_neg hmod]
        have hsum_k : srf (fun k : Fin (q + 1) =>
            (pT (linExt (fun t => delta (azT t))
              (linExt (fun t => delta (s1T t))
                (chainSmul (sign (k.val * q)) (delta (rT k.val (p1T q n h))))))).1 0) =
            srf (fun k : Fin (q + 1) => sign (k.val * q)) := by
          apply srfE; intro k; rw [hterm k]; unfold pSmul pTB; dsimp only
          have h0 : (azT (s1T (rT k.val (p1T q n h)))).1 ⟨0, Nat.zero_lt_succ (q + 2)⟩ = 0 := by
            unfold azT azF s1T; simp
          rw [hodd_k k, h0, if_pos ⟨rfl, rfl⟩, Rat.mul_one]
        rw [hsum_k]
        by_cases hqp : (q + 1) % 2 = 1
        · rw [if_pos ⟨hqp, hw⟩]
          have hqev : q % 2 = 0 := by omega
          have h1 : ∀ k : Fin (q + 1), sign (k.val * q) = 1 := fun k => by
            apply sign_even
            rw [Nat.mul_mod, hqev, Nat.mul_zero]
          rw [srfE h1]
          have hsum1 : ∀ m : Nat, srf (fun _ : Fin m => (1 : Rat)) = (m : Rat) := by
            intro m; induction m with
            | zero => rfl
            | succ m ih =>
              change srf (fun _ : Fin m => (1 : Rat)) + 1 = ((m + 1 : Nat) : Rat)
              rw [ih]; exact (rat_natCast_succ m).symm
          exact hsum1 (q + 1)
        · rw [if_neg (fun hc => hqp hc.1)]
          have hqodd : q % 2 = 1 := by omega
          have h1 : ∀ k : Fin (q + 1), sign (k.val * q) = sign k.val := fun k => by
            unfold sign
            have hpar : (k.val * q) % 2 = k.val % 2 := by
              rw [Nat.mul_mod, hqodd, Nat.mul_one, Nat.mod_mod]
            rw [hpar]
          rw [srfE h1]
          have halt : ∀ m : Nat, srf (fun k : Fin (2 * m) => sign k.val) = 0 := by
            intro m; induction m with
            | zero => rfl
            | succ m ih =>
              have hstep : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
              have hcast : srf (fun k : Fin (2 * (m + 1)) => sign k.val) =
                  srf (fun k : Fin ((2 * m + 1) + 1) => sign k.val) := by
                have hgen : ∀ {m1 m2 : Nat} (hm : m1 = m2), srf (fun k : Fin m1 => sign k.val) = srf (fun k : Fin m2 => sign k.val) := by
                  intro m1 m2 hm; subst hm; rfl
                exact hgen hstep
              rw [hcast]
              change (srf (fun k : Fin (2 * m) => sign k.val) + sign (2 * m)) + sign (2 * m + 1) = 0
              rw [ih, Rat.zero_add, sign_even (by omega), sign_odd (by omega), Rat.add_neg_cancel]
          have h2m : q + 1 = 2 * ((q + 1) / 2) := by omega
          have hgen : ∀ {m1 m2 : Nat} (hm : m1 = m2), srf (fun k : Fin m1 => sign k.val) = srf (fun k : Fin m2 => sign k.val) := by
            intro m1 m2 hm; subst hm; rfl
          rw [hgen h2m]; exact halt ((q + 1) / 2)
      · rw [if_neg (fun hc => hw hc.2)]
        apply srfZ; intro k; rw [hterm k]; unfold pSmul pTB; dsimp only
        have hnot_odd : aOM (azT (s1T (rT k.val (p1T q n h)))).1 = false := by
          cases h' : aOM (azT (s1T (rT k.val (p1T q n h)))).1 with
          | false => rfl
          | true =>
            exfalso
            let i0 : Fin (q + 1) := ⟨(q + 1 - k.val) % (q + 1), Nat.mod_lt _ (Nat.zero_lt_succ q)⟩
            have hi' := (allOddMid_iff _).mp h' i0
            unfold azT azF s1T rT p1T p1F at hi'; dsimp only at hi'
            simp only [show i0.val + 1 < q + 2 by have := i0.isLt; omega, ↓reduceDIte,
              Nat.add_one_ne_zero, Nat.add_sub_cancel] at hi'
            have hmod0 : (i0.val + k.val) % (q + 1) = 0 := by
              dsimp only [i0]
              by_cases hk0 : k.val = 0
              · rw [hk0, Nat.sub_zero, Nat.mod_self, Nat.zero_add, Nat.zero_mod]
              · have hklt : k.val < q + 1 := k.isLt
                have hlt : q + 1 - k.val < q + 1 := by omega
                rw [Nat.mod_eq_of_lt hlt, Nat.sub_add_cancel (by omega), Nat.mod_self]
            rw [if_pos hmod0] at hi'; exact hw hi'
        rw [hnot_odd]; simp [Rat.mul_zero]
    · rw [dif_neg hle]
      have hnw : n - q = 0 := by omega
      rw [if_neg (fun hc => by omega)]
  ·
    unfold tAP; dsimp only
    by_cases hle2 : q + 1 ≥ 1 ∧ (q + 1) + 1 ≤ n
    · rw [dif_pos hle2]
      have hinner : ∀ a : Fin (n - (q + 1)),
          srf (fun k : Fin (q + 1) =>
            (pT (linExt (fun t => delta (azT t))
              (linExt (fun t => delta (s1T t))
                (chainSmul (sign (k.val * q)) (delta (rT k.val (p1T q n h))))))).2 a.val) =
          if a.val + 2 ≤ n - q ∧ (n - q - a.val) % 2 = 0 then sign q else 0 := by
        intro a
        rw [srf1 ⟨0, Nat.zero_lt_succ q⟩ _ (fun k hk => by
          rw [hterm k]; unfold pSmul pTB; dsimp only
          have h0 : (azT (s1T (rT k.val (p1T q n h)))).1 ⟨0, Nat.zero_lt_succ (q + 2)⟩ = 0 := by
            unfold azT azF s1T; simp
          have h1 : (azT (s1T (rT k.val (p1T q n h)))).1 ⟨1, by omega⟩ = 1 := by
            unfold azT azF s1T rT p1T p1F; dsimp only
            simp only [show (1 : Nat) < q + 2 by omega, ↓reduceDIte, show (1 : Nat) ≠ 0 by omega,
              show (1 : Nat) - 1 = 0 by omega, Nat.zero_add]
            have hk_ne : k.val % (q + 1) ≠ 0 := by
              rw [Nat.mod_eq_of_lt k.isLt]; exact fun h0 => hk (Fin.ext h0)
            rw [if_neg hk_ne]
          rw [h0, h1, if_neg (fun hc => by omega), Rat.mul_zero])]
        rw [hterm ⟨0, Nat.zero_lt_succ q⟩]; unfold pSmul pTB; dsimp only
        rw [Nat.zero_mul, sign_even (by omega), Rat.one_mul, rotTuple_zero]
        have h0 : (azT (s1T (p1T q n h))).1 ⟨0, Nat.zero_lt_succ (q + 2)⟩ = 0 := by
          unfold azT azF s1T; simp
        have h1 : (azT (s1T (p1T q n h))).1 ⟨1, by omega⟩ = n - q := by
          unfold azT azF s1T p1T p1F; simp
        have htail : aOT (azT (s1T (p1T q n h))).1 = true := by
          rw [allOddTail_iff]; intro i
          unfold azT azF s1T p1T p1F; dsimp only
          simp only [show i.val + 2 < q + 2 by have := i.isLt; omega, ↓reduceDIte,
            show i.val + 2 ≠ 0 by omega, show i.val + 2 - 1 ≠ 0 by omega, ↓reduceIte]
        rw [htail, h0, h1, Nat.zero_add, mulMono_zero_left, Rat.mul_one]
        by_cases hc : a.val + 2 ≤ n - q ∧ (n - q - a.val) % 2 = 0
        · rw [if_pos ⟨rfl, Nat.zero_le a.val, hc.1, hc.2⟩, if_pos hc]
        · rw [if_neg (fun h' => hc ⟨h'.2.2.1, h'.2.2.2⟩), if_neg hc]
      have hrewrite : srf (fun a : Fin (n - (q + 1)) =>
          mulMono (n - (q + 1) - 1 - a.val) a.val *
            srf (fun k : Fin (q + 1) =>
              (pT (linExt (fun t => delta (azT t))
                (linExt (fun t => delta (s1T t))
                  (chainSmul (sign (k.val * q)) (delta (rT k.val (p1T q n h))))))).2 a.val)) =
          sign q * srf (fun a : Fin (n - q - 1) =>
            if a.val + 2 ≤ n - q ∧ (n - q - a.val) % 2 = 0 then (1 : Rat) else 0) := by
        rw [← srfS]
        have hlen : n - (q + 1) = n - q - 1 := by omega
        have hcast : ∀ {m1 m2 : Nat} (hm : m1 = m2) (g : Nat → Rat),
            srf (fun a : Fin m1 => g a.val) = srf (fun a : Fin m2 => g a.val) := by
          intro m1 m2 hm g; subst hm; rfl
        rw [srfE (fun a => congrArg (mulMono (n - (q + 1) - 1 - a.val) a.val * ·) (hinner a))]
        rw [hcast hlen (fun a => mulMono (n - (q + 1) - 1 - a) a * if a + 2 ≤ n - q ∧ (n - q - a) % 2 = 0 then sign q else 0)]
        apply srfE; intro a
        by_cases hc : a.val + 2 ≤ n - q ∧ (n - q - a.val) % 2 = 0
        · rw [if_pos hc, if_pos hc, Rat.mul_one]
          have hmn : mulMono (n - (q + 1) - 1 - a.val) a.val = 1 :=
            mulMono_eq_one (by omega : ¬ ((n - (q + 1) - 1 - a.val) % 2 = 1 ∧ a.val % 2 = 1))
          rw [hmn, Rat.one_mul]
        · rw [if_neg hc, if_neg hc, Rat.mul_zero, Rat.mul_zero]
      rw [hrewrite]; congr 1
      have hcount : ∀ w : Nat,
          srf (fun a : Fin (w - 1) => if a.val + 2 ≤ w ∧ (w - a.val) % 2 = 0 then (1 : Rat) else 0) =
            ((w / 2 : Nat) : Rat) := by
        intro w
        have hstrong : ∀ m : Nat, ∀ w : Nat, w ≤ m →
            srf (fun a : Fin (w - 1) => if a.val + 2 ≤ w ∧ (w - a.val) % 2 = 0 then (1 : Rat) else 0) =
              ((w / 2 : Nat) : Rat) := by
          intro m; induction m with
          | zero => intro w hw; cases w with | zero => rfl | succ _ => omega
          | succ m ih =>
            intro w hw
            match w with
            | 0 => rfl
            | 1 => rfl
            | w' + 2 =>
              cases w' with
              | zero =>
                change (0 : Rat) + (if 0 + 2 ≤ 2 ∧ (2 - 0) % 2 = 0 then (1 : Rat) else 0) = ((1 : Nat) : Rat)
                rw [if_pos ⟨by omega, by omega⟩, Rat.zero_add]; rfl
              | succ w'' =>
                change (srf (fun a : Fin (w'' + 1) =>
                  if a.val + 2 ≤ w'' + 3 ∧ (w'' + 3 - a.val) % 2 = 0 then (1 : Rat) else 0) +
                  (if (w'' + 1) + 2 ≤ w'' + 3 ∧ (w'' + 3 - (w'' + 1)) % 2 = 0 then (1 : Rat) else 0)) =
                  (((w'' + 3) / 2 : Nat) : Rat)
                rw [if_pos ⟨by omega, by omega⟩]
                have hprev : srf (fun a : Fin (w'' + 1) =>
                    if a.val + 2 ≤ w'' + 3 ∧ (w'' + 3 - a.val) % 2 = 0 then (1 : Rat) else 0) =
                    srf (fun a : Fin w'' =>
                      if a.val + 2 ≤ w'' + 1 ∧ (w'' + 1 - a.val) % 2 = 0 then (1 : Rat) else 0) := by
                  change srf (fun a : Fin w'' =>
                    if a.val + 2 ≤ w'' + 3 ∧ (w'' + 3 - a.val) % 2 = 0 then (1 : Rat) else 0) +
                    (if w'' + 2 ≤ w'' + 3 ∧ (w'' + 3 - w'') % 2 = 0 then (1 : Rat) else 0) = _
                  rw [if_neg (by omega), Rat.add_zero]
                  apply srfE; intro a
                  by_cases hc : a.val + 2 ≤ w'' + 1 ∧ (w'' + 1 - a.val) % 2 = 0
                  · rw [if_pos ⟨by omega, by omega⟩, if_pos hc]
                  · rw [if_neg (fun h' => hc ⟨by have := a.isLt; omega, by omega⟩), if_neg hc]
                have hih : srf (fun a : Fin w'' => if a.val + 2 ≤ w'' + 1 ∧ (w'' + 1 - a.val) % 2 = 0 then (1 : Rat) else 0) = (((w'' + 1) / 2 : Nat) : Rat) := ih (w'' + 1) (by omega)
                rw [hprev, hih]
                have hdiv : (w'' + 3) / 2 = (w'' + 1) / 2 + 1 := by omega
                rw [hdiv]; exact (rat_natCast_succ _).symm
        exact hstrong w w (Nat.le_refl w)
      exact hcount (n - q)
    · rw [dif_neg hle2]
      have hd0 : (n - q) / 2 = 0 := by omega
      rw [hd0]; change (0 : Rat) = sign q * 0; rw [Rat.mul_zero]
theorem case_n_pos (q n : Nat) (hn : n > 0) :
    (IsNonzero q n →
      ∀ c : Chain q n, IsCyclicCycle q n c →
        ∃ α : Rat, IsCyclicBoundary q n (chainSub c (chainSmul α (repCycle q n)))) ∧
    (¬ IsNonzero q n →
      ∀ c : Chain q n, IsCyclicCycle q n c → IsCyclicBoundary q n c) := by
  have hq0_rep : ∀ c : Chain 0 n, c = chainSmul (c ⟨repFun 0 n, by simp [sumFin, repFun]⟩) (repCycle 0 n) := by
    intro c
    have hrep : repCycle 0 n = delta ⟨repFun 0 n, by simp [sumFin, repFun]⟩ := by
      unfold repCycle; rw [dif_neg (by omega), dif_pos rfl]
    rw [hrep]; funext u; unfold chainSmul delta
    have hu : u = ⟨repFun 0 n, by simp [sumFin, repFun]⟩ := by
      apply Subtype.ext; funext j
      have hj : j = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by have := j.isLt; omega)
      subst hj
      have hu2 := u.2; simp only [sumFin, Nat.zero_add] at hu2; dsimp only [repFun]
      simp only [↓reduceIte]; exact hu2
    rw [hu, if_pos rfl, Rat.mul_one]
  have hred_Psi : ∀ {k : Nat} (c : Chain (k + 1) n) (hcyc : IsCyclicCycle (k + 1) n c),
      ∃ z : Chain (k + 1) n, b z = chainZero ∧
        IsCyclicBoundary (k + 1) n (chainSub c (Psi (k + 1) n (Phi (k + 1) z))) := by
    intro k c hcyc
    rcases goodwillie_reduction hn c hcyc with ⟨z, hz, hcz⟩
    refine ⟨z, hz, ?_⟩
    have hzPsi := isCyclicBoundary_sub_Psi z hz
    have hsum := icbA hcz hzPsi
    have heq : chainAdd (chainSub c z) (chainSub z (Psi (k + 1) n (Phi (k + 1) z))) =
        chainSub c (Psi (k + 1) n (Phi (k + 1) z)) := by
      funext u; unfold chainAdd chainSub
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
        Rat.add_assoc, ← Rat.add_assoc (- z u), Rat.neg_add_cancel, Rat.zero_add]
    rw [heq] at hsum; exact hsum
  have hBOp_Psi_bdry : ∀ {k : Nat} (h : k ≤ n) (hpar : k = 0 ∨ k % 2 = 1 ∨ (n - k) % 2 = 1),
      IsCyclicBoundary (k + 1) n (Psi (k + 1) n (Phi (k + 1) (BOp (delta (p1T k n h))))) := by
    intro k h hpar
    have h1 := icbBOp (delta (p1T k n h))
    have h2 := isCyclicBoundary_sub_Psi (BOp (delta (p1T k n h))) (b_BOp_psi1_zero h hpar)
    have h3 := icbSub h1 h2
    have heq : chainSub (BOp (delta (p1T k n h)))
        (chainSub (BOp (delta (p1T k n h))) (Psi (k + 1) n (Phi (k + 1) (BOp (delta (p1T k n h)))))) =
        Psi (k + 1) n (Phi (k + 1) (BOp (delta (p1T k n h)))) := by
      funext u; unfold chainSub
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg,
        ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
    rw [heq] at h3; exact h3
  have hnat_ne0 : ∀ m : Nat, m ≥ 1 → (m : Rat) ≠ 0 := by
    intro m hm heq
    have : ((m : Rat)).num = (0 : Rat).num := congrArg Rat.num heq
    have hnum : ((m : Rat)).num = (m : Int) := rfl
    rw [hnum] at this
    have : (m : Int) = 0 := this
    omega
  have hpsi2_even_bdry : ∀ {k : Nat} (hk : k % 2 = 1), IsCyclicBoundary (k + 1) n (p2C (k + 1) n) := by
    intro k hk
    by_cases hle2 : k + 2 ≤ n
    · have hle : k ≤ n := by omega
      have hbd := hBOp_Psi_bdry hle (Or.inr (Or.inl hk))
      rw [Phi_BOp_psi1 hle] at hbd
      have hnot : ¬ ((k + 1) % 2 = 1 ∧ (n - k) % 2 = 1) := by omega
      rw [if_neg hnot] at hbd
      unfold Psi at hbd; dsimp only at hbd
      rw [chainSmul_zero_left, chainZero_add, sign_odd hk] at hbd
      have hd_pos : (n - k) / 2 ≥ 1 := by omega
      have hd_ne : (((n - k) / 2 : Nat) : Rat) ≠ 0 := hnat_ne0 _ hd_pos
      have hsc := icbS (-(((n - k) / 2 : Nat) : Rat)⁻¹) hbd
      have heq : chainSmul (-(((n - k) / 2 : Nat) : Rat)⁻¹) (chainSmul (-1 * (((n - k) / 2 : Nat) : Rat)) (p2C (k + 1) n)) =
          p2C (k + 1) n := by
        rw [chainSmul_smul]
        have hcoef : -(((n - k) / 2 : Nat) : Rat)⁻¹ * (-1 * (((n - k) / 2 : Nat) : Rat)) = 1 := by
          rw [Rat.neg_mul, Rat.neg_mul, Rat.one_mul, Rat.mul_neg, Rat.neg_neg, Rat.inv_mul_cancel _ hd_ne]
        rw [hcoef, chainSmul_one]
      rw [heq] at hsc; exact hsc
    · unfold p2C; dsimp only; rw [dif_neg hle2]; exact icbZ _ _
  have hpsi1_even_odd_bdry : ∀ {k : Nat} (hn_ev : n % 2 = 0) (hk_ev : k % 2 = 0),
      IsCyclicBoundary (k + 1) n (p1C (k + 1) n) := by
    intro k hn_ev hk_ev
    by_cases hle : k + 1 ≤ n
    · have hle2 : k + 2 ≤ n := by omega
      have hb := b_psi1Tuple (k := k + 1) (n := n) hle2
      have hsign : sign (k + 2) = 1 := sign_even (by omega)
      have hmul : mulMono 1 (n - (k + 2)) = 1 := mulMono_eq_one (by omega)
      rw [hsign, hmul, Rat.mul_one] at hb
      have hbd := icbB (delta (p1T (k + 2) n hle2))
      rw [hb] at hbd
      have hsc := icbS (((1 : Rat) + 1)⁻¹) hbd
      rw [chainSmul_smul, Rat.inv_mul_cancel _ rat_one_add_one_ne_zero, chainSmul_one] at hsc
      unfold p1C; rw [dif_pos hle]; exact hsc
    · unfold p1C; rw [dif_neg hle]; exact icbZ _ _
  constructor
  ·
    intro hnz c hcyc
    cases q with
    | zero =>
      refine ⟨c ⟨repFun 0 n, by simp [sumFin, repFun]⟩, ?_⟩
      rw [← hq0_rep c, chainSub_self]; exact icbZ 0 n
    | succ k =>
      have hodd : n % 2 = 1 ∧ k + 1 < n := by unfold IsNonzero at hnz; omega
      rcases hred_Psi c hcyc with ⟨z, hz, hcPsi⟩
      have hrep_eq : p1C (k + 1) n = repCycle (k + 1) n :=
        psi1Chain_eq_repCycle hodd.1 (by omega) hodd.2
      by_cases hk : k % 2 = 1
      ·
        refine ⟨(Phi (k + 1) z).1, ?_⟩
        have h2 := icbS (Phi (k + 1) z).2 (hpsi2_even_bdry hk)
        have hsum := icbA hcPsi h2
        have heq : chainAdd (chainSub c (Psi (k + 1) n (Phi (k + 1) z)))
            (chainSmul (Phi (k + 1) z).2 (p2C (k + 1) n)) =
            chainSub c (chainSmul (Phi (k + 1) z).1 (repCycle (k + 1) n)) := by
          rw [← hrep_eq]; unfold Psi; funext u; unfold chainAdd chainSub
          rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_assoc,
            Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
        rw [heq] at hsum; exact hsum
      ·
        have hke : k % 2 = 0 := by omega
        have hle : k ≤ n := by omega
        have hpar : k = 0 ∨ k % 2 = 1 ∨ (n - k) % 2 = 1 := Or.inr (Or.inr (by omega))
        have hbd := hBOp_Psi_bdry hle hpar
        rw [Phi_BOp_psi1 hle, if_pos ⟨by omega, by omega⟩, sign_even hke, Rat.one_mul] at hbd
        unfold Psi at hbd; dsimp only at hbd
        have hd_pos : (n - k) / 2 ≥ 1 := by omega
        have hd_ne : (((n - k) / 2 : Nat) : Rat) ≠ 0 := hnat_ne0 _ hd_pos
        let γ : Rat := (Phi (k + 1) z).2 * (((n - k) / 2 : Nat) : Rat)⁻¹
        refine ⟨(Phi (k + 1) z).1 - γ * ((k + 1 : Nat) : Rat), ?_⟩
        have hsum := icbA hcPsi (icbS γ hbd)
        have heq : chainAdd (chainSub c (Psi (k + 1) n (Phi (k + 1) z)))
            (chainSmul γ (chainAdd (chainSmul ((k + 1 : Nat) : Rat) (p1C (k + 1) n))
              (chainSmul (((n - k) / 2 : Nat) : Rat) (p2C (k + 1) n)))) =
            chainSub c (chainSmul ((Phi (k + 1) z).1 - γ * ((k + 1 : Nat) : Rat)) (repCycle (k + 1) n)) := by
          rw [← hrep_eq]; unfold Psi; funext u; unfold chainAdd chainSub chainSmul
          have hγd : γ * (((n - k) / 2 : Nat) : Rat) = (Phi (k + 1) z).2 := by
            dsimp only [γ]; rw [Rat.mul_assoc, Rat.inv_mul_cancel _ hd_ne, Rat.mul_one]
          rw [Rat.mul_add, ← Rat.mul_assoc, ← Rat.mul_assoc, hγd]
          rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add,
            Rat.add_mul, Rat.neg_mul, Rat.neg_add, Rat.neg_neg]
          have hre : ∀ a b1 b2 g1 : Rat,
              (a + (-b1 + -b2)) + (g1 + b2) = a + (-b1 + g1) := fun a b1 b2 g1 => by
            rw [Rat.add_assoc a]
            congr 1
            rw [Rat.add_assoc (-b1), ← Rat.add_assoc (-b2), Rat.add_comm (-b2) g1,
              Rat.add_assoc g1, Rat.neg_add_cancel, Rat.add_zero]
          exact hre _ _ _ _
        rw [heq] at hsum; exact hsum
  ·
    intro hnot c hcyc
    cases q with
    | zero =>
      exfalso; apply hnot; unfold IsNonzero
      by_cases hev : n % 2 = 0
      · exact Or.inr (Or.inl ⟨hn, hev, rfl⟩)
      · exact Or.inr (Or.inr ⟨by omega, hn⟩)
    | succ k =>
      rcases hred_Psi c hcyc with ⟨z, hz, hcPsi⟩
      by_cases hev : n % 2 = 0
      ·
        by_cases hk : k % 2 = 1
        ·
          have h1 := Phi_cycle_even_u z hz hev (by omega)
          have h2 := icbS (Phi (k + 1) z).2 (hpsi2_even_bdry hk)
          have hsum := icbA hcPsi h2
          have heq : chainAdd (chainSub c (Psi (k + 1) n (Phi (k + 1) z)))
              (chainSmul (Phi (k + 1) z).2 (p2C (k + 1) n)) = c := by
            unfold Psi; rw [h1, chainSmul_zero_left, chainZero_add]
            funext u; unfold chainAdd chainSub; rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
          rw [heq] at hsum; exact hsum
        ·
          have hke : k % 2 = 0 := by omega
          have h1 := icbS (Phi (k + 1) z).1 (hpsi1_even_odd_bdry hev hke)
          cases k with
          | zero =>
            have hle : 0 ≤ n := Nat.zero_le n
            have hbd := hBOp_Psi_bdry hle (Or.inl rfl)
            rw [Phi_BOp_psi1 hle, if_neg (by omega), sign_even (by omega), Rat.one_mul] at hbd
            unfold Psi at hbd; dsimp only at hbd
            rw [chainSmul_zero_left, chainZero_add] at hbd
            have hd_pos : (n - 0) / 2 ≥ 1 := by omega
            have hd_ne : (((n - 0) / 2 : Nat) : Rat) ≠ 0 := hnat_ne0 _ hd_pos
            have hpsi2 : IsCyclicBoundary 1 n (p2C 1 n) := by
              have hsc := icbS ((((n - 0) / 2 : Nat) : Rat)⁻¹) hbd
              rw [chainSmul_smul, Rat.inv_mul_cancel _ hd_ne, chainSmul_one] at hsc; exact hsc
            have h2 := icbS (Phi 1 z).2 hpsi2
            have hsum := icbA hcPsi (icbA h1 h2)
            have heq : chainAdd (chainSub c (Psi 1 n (Phi 1 z))) (Psi 1 n (Phi 1 z)) = c := by
              funext u; unfold chainAdd chainSub; rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
            exact heq ▸ hsum
          | succ k' =>
            have h2 := Phi_cycle_even_v z hz hev (by omega)
            have hsum := icbA hcPsi h1
            have heq : chainAdd (chainSub c (Psi (k' + 2) n (Phi (k' + 2) z)))
                (chainSmul (Phi (k' + 2) z).1 (p1C (k' + 2) n)) = c := by
              unfold Psi; rw [h2, chainSmul_zero_left, chainAdd_zero]
              funext u; unfold chainAdd chainSub; rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
            rw [heq] at hsum; exact hsum
      ·
        have hodd : n % 2 = 1 := by omega
        have hge : k + 1 ≥ n := by unfold IsNonzero at hnot; omega
        by_cases heq_n : k + 1 = n
        ·
          have hle : k ≤ n := by omega
          have hpar : k = 0 ∨ k % 2 = 1 ∨ (n - k) % 2 = 1 := Or.inr (Or.inr (by omega))
          have hbd := hBOp_Psi_bdry hle hpar
          rw [Phi_BOp_psi1 hle, if_pos ⟨by omega, by omega⟩] at hbd
          have hd0 : (n - k) / 2 = 0 := by omega
          rw [hd0] at hbd
          unfold Psi at hbd; dsimp only at hbd
          have hz0 : sign k * ((0 : Nat) : Rat) = 0 := by change sign k * 0 = 0; exact Rat.mul_zero _
          rw [hz0, chainSmul_zero_left, chainAdd_zero] at hbd
          have hm_ne : ((k + 1 : Nat) : Rat) ≠ 0 := hnat_ne0 (k + 1) (by omega)
          have hpsi1 : IsCyclicBoundary (k + 1) n (p1C (k + 1) n) := by
            have hsc := icbS (((k + 1 : Nat) : Rat)⁻¹) hbd
            rw [chainSmul_smul, Rat.inv_mul_cancel _ hm_ne, chainSmul_one] at hsc; exact hsc
          have hpsi2_0 : p2C (k + 1) n = chainZero := by
            unfold p2C; dsimp only; rw [dif_neg (by omega)]
          have hsum := icbA hcPsi (icbS (Phi (k + 1) z).1 hpsi1)
          have heq : chainAdd (chainSub c (Psi (k + 1) n (Phi (k + 1) z)))
              (chainSmul (Phi (k + 1) z).1 (p1C (k + 1) n)) = c := by
            unfold Psi; rw [hpsi2_0, chainSmul_zero, chainAdd_zero]
            funext u; unfold chainAdd chainSub; rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
          rw [heq] at hsum; exact hsum
        ·
          have hgt : k + 1 > n := by omega
          have hPsi0 : Psi (k + 1) n (Phi (k + 1) z) = chainZero := by
            unfold Psi p1C p2C; dsimp only
            rw [dif_neg (by omega), dif_neg (by omega), chainSmul_zero, chainSmul_zero, chainAdd_zero]
          rw [hPsi0] at hcPsi
          have hsub0 : chainSub c chainZero = c := by funext u; unfold chainSub chainZero; exact rat_sub_zero (c u)
          rw [hsub0] at hcPsi; exact hcPsi
end OMA.P_mo_496623
open OMA.S_mo_496623 OMA.P_mo_496623 in
theorem OMA.solution : type_of% @OMA.S_mo_496623.main := by
  have hall : ∀ q n : Nat,
      (IsNonzero q n →
        IsCyclicCycle q n (repCycle q n) ∧
        ¬ IsCyclicBoundary q n (repCycle q n) ∧
        ∀ c : Chain q n, IsCyclicCycle q n c →
          ∃ α : Rat,
            IsCyclicBoundary q n (chainSub c (chainSmul α (repCycle q n))) ∧
            ∀ β : Rat,
              IsCyclicBoundary q n (chainSub c (chainSmul β (repCycle q n))) → β = α) ∧
      (¬ IsNonzero q n →
        ∀ c : Chain q n, IsCyclicCycle q n c → IsCyclicBoundary q n c) := by
    intro q n
    by_cases h0 : n = 0
    · subst h0; exact case_n_zero q
    · have hn : n > 0 := by omega
      constructor
      · intro hnz
        refine ⟨repCycle_isCyclicCycle q n hnz, (nonvanishing_and_unique q n hnz).1, ?_⟩
        intro c hcyc
        rcases (case_n_pos q n hn).1 hnz c hcyc with ⟨α, hα⟩
        exact ⟨α, hα, fun β hβ => (nonvanishing_and_unique q n hnz).2 c α β hα hβ⟩
      · exact (case_n_pos q n hn).2
  refine ⟨hall, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := (hall 0 2).1 (Or.inr (Or.inl ⟨by omega, by omega, rfl⟩))
    exact ⟨h.1, h.2.1⟩
  · have h := (hall 1 3).1 (Or.inr (Or.inr ⟨by omega, by omega⟩))
    exact ⟨h.1, h.2.1⟩
  · have h := (hall 2 3).1 (Or.inr (Or.inr ⟨by omega, by omega⟩))
    exact ⟨h.1, h.2.1⟩
  · exact (hall 1 2).2 (by unfold IsNonzero; omega)
  · exact (hall 3 3).2 (by unfold IsNonzero; omega)
  · exact (hall 1 0).2 (by unfold IsNonzero; omega)
