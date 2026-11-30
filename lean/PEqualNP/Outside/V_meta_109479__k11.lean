import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_109479__k11

namespace Lower

namespace FirstGateKernel

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def mask256 : Nat := 2 ^ 256 - 1

def negD (d w : Nat) : Nat := (w ^^^ mask256) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def RunD (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s (negD d a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section
variable {d y : Nat}

theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunD d y s (negD d a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h0 hd hm h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h0 hd hm h))
    {t ws} (h : RunD d y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : RunD d y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k h0 hd hm ⟨h', ih⟩ => ⟨Run.one k h0 hd hm h', one k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨Run.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)

theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]

def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)

theorem availB_iff (d : Nat) (bank : List Nat) (w : Nat) :
    availB d bank w = true ↔ Avail d bank w := by
  simp [availB, Avail, IsConst, or_assoc]

def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    (∃ b a, bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op, bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)

def Lower (d : Nat) (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, NatReach d roots p bank → Avail d bank T → L ≤ p

theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]

theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all

theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all

theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all

theorem negD_const {d : Nat} (hd : d &&& mask256 = d) {a : Nat} (hc : IsConst d a) :
    IsConst d (negD d a) := by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i := congrArg (fun v => v.testBit i) h0
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i := congrArg (fun v => v.testBit i) h1
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
    (binD d op a b &&& d = 0) ∨ (binD d op a b &&& d = d) ∨ (binD d op a b &&& d = b &&& d) := by
  rcases hc with h0 | h1
  · cases op
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, andD, Nat.testBit_and, Nat.zero_testBit, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, andD, Nat.testBit_and, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega

theorem contraction {d d1 T : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD d1 T s ws) {roots p bank}
    (hp : NatReach d roots p bank) (hs : ∀ w ∈ ws, Avail d bank w) :
    ∃ q next, NatReach d roots q next ∧ Avail d next T ∧
      q + ws.countP (isConstB d) ≤ p + s := by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false := by
      cases hc : isConstB d T with
      | false => rfl
      | true => exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p, bank, hp, hs T (by simp), by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q, next, hq, ht, hle⟩ := ih hp (fun w hw => hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q, next, hq, ht, hle⟩
  | @one s a r save _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    by_cases hca : IsConst d a
    · have hc_neg : IsConst d (negD d1 a) := by
        have e := negD_and_sub hd hsub a
        rcases negD_const hd hca with h0 | h1
        · exact Or.inl (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h0))
        · exact Or.inr (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h1))
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl hc_neg
        · exact hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw])
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have h1 : isConstB d (negD d1 a) = true := (isConstB_iff _ _).2 hc_neg
      have h2 : isConstB d a = true := (isConstB_iff _ _).2 hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h1, h2, ite_true] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hreach' : NatReach d roots (p + 1) (negD d a :: bank) := Or.inl ⟨bank, a, rfl, hp, ha⟩
      have hneg_av : Avail d (negD d a :: bank) (negD d1 a) :=
        Or.inr ⟨negD d a, List.mem_cons_self, by rw [negD_and_sub hd hsub a]; simp [negD, Nat.and_assoc, Nat.and_self]⟩
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d (negD d a :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hneg_av
        · exact avail_cons _ _ (hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw]))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have h2 : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd ((isConstB_iff _ _).1 h) hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h2, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
  | @two s a b r conj ka kb _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1 := if conj then andD d1 a b else orD d1 a b
    set z0 := binD d (!conj) a b
    have hz_eq : z1 &&& d = z0 &&& d := by
      cases conj
      · simp only [z1, z0, Bool.false_eq_true, ite_false, Bool.not_false, binD, ite_true]
        rw [orD_and_sub hsub]; simp [orD, Nat.and_assoc, Nat.and_self]
      · simp only [z1, z0, ite_true, Bool.not_true, Bool.false_eq_true, binD, ite_false]
        rw [andD_and_sub hsub]; simp [andD, Nat.and_assoc, Nat.and_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail d bank z1 := by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases binD_const_left (!conj) hca with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
        · dsimp only [z0]; rw [binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0) := by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true := (isConstB_iff _ _).2 hca
          rcases binD_const_left (!conj) hca with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1, hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b := by
              simp only [isConstB, hz_eq.trans he]
            simp [ha1, hzb]
        · have hb1 : isConstB d b = true := (isConstB_iff _ _).2 hcb
          have hz_eq' : z1 &&& d = binD d (!conj) b a &&& d := by rw [hz_eq, binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1, hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a := by
              simp only [isConstB, hz_eq'.trans he]
            simp [hb1, hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hna : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false := by
        cases h : isConstB d b with | false => rfl | true => exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach' : NatReach d roots (p + 1) (z0 :: bank) := Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
      have hz_av : Avail d (z0 :: bank) z1 := Or.inr ⟨z0, List.mem_cons_self, hz_eq.symm⟩
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d (z0 :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons, hna, hnb, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩

theorem mask_idemp (d w : Nat) : (w &&& d) &&& d = w &&& d := by
  simp [Nat.and_assoc, Nat.and_self]

theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem pull_one {d Y k ws} (hd : d &&& mask256 = d) (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a : Nat} (ha : Avail d b a) (hsub : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := negD d a
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hc
        rcases negD_const hd hc with h0 | h1
        · exact hzp.1 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h0)
        · exact hzp.2 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h1)
      obtain ⟨v, hv, hve⟩ := ha.resolve_left ha_nc
      set a' := a &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨v, hv, hve⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : negD d a' = z := negD_mask d a
      have h1 : RunD d Y k (negD d a' :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0 := ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d := ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a') := List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) :=
          Run.perm (hp2.cons _) h1
        have hnm : negD d a' ∉ (a' :: rest.erase a') := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase (List.mem_of_mem_erase hm)
        refine ⟨k + 1, rest, le_rfl, hrest_nd, hrest_prop, hrest_sub, ?_⟩
        exact Run.perm hp2.symm (Run.one true hne0 hned hnm h2)
      · have h2 : RunD d Y k (negD d a' :: kept false a' rest) := h1
        have hnm : negD d a' ∉ (a' :: rest) := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase hm
        refine ⟨k + 1, a' :: rest, le_rfl, List.nodup_cons.2 ⟨ham, hrest_nd⟩, ?_, ?_, Run.one false hne0 hned hnm h2⟩
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_prop
          · exact hrest_prop w hw
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_mem
          · exact hrest_sub w hw
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem pull_two {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := binD d op a c
  have hz_mask : z &&& d = z := by cases op <;> simp [z, binD, andD, orD, Nat.and_assoc, Nat.and_self]
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hca
        rcases binD_const_left op hca with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans h0)
        · exact hzp.2 (hz_mask.symm.trans h1)
        · rcases hc with hcc | ⟨v, hv, hve⟩
          · rcases hcc with h0 | h1
            · exact hzp.1 (hz_mask.symm.trans (he.trans h0))
            · exact hzp.2 (hz_mask.symm.trans (he.trans h1))
          · exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he.symm.trans hz_mask)⟩)
      have hc_nc : ¬ IsConst d c := by
        intro hcc
        have hz' : z = binD d op c a := binD_comm d op a c
        rcases binD_const_left op hcc with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans (by rw [hz']; exact h0))
        · exact hzp.2 (hz_mask.symm.trans (by rw [hz']; exact h1))
        · rcases ha with hca | ⟨v, hv, hve⟩
          · exact absurd hca ha_nc
          · have he' : z &&& d = a &&& d := hz'.symm ▸ he
            exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he'.symm.trans hz_mask)⟩)
      obtain ⟨va, hva, hvae⟩ := ha.resolve_left ha_nc
      obtain ⟨vc, hvc, hvce⟩ := hc.resolve_left hc_nc
      set a' := a &&& d
      set c' := c &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨va, hva, hvae⟩
      have hc'_mem : c' ∈ b.map (· &&& d) := List.mem_map.2 ⟨vc, hvc, hvce⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d := ⟨fun e => hc_nc (Or.inl e), fun e => hc_nc (Or.inr e)⟩
      have hne_ac : a' ≠ c' := by
        intro heq
        dsimp only [a', c'] at heq
        have hz_eq : z = a' := by
          cases op
          · simp only [z, binD, Bool.false_eq_true, ite_false]; rw [← andD_mask, ← heq]; simp [andD, a', Nat.and_assoc, Nat.and_self]
          · simp only [z, binD, ite_true]; rw [← orD_mask, ← heq]; simp [orD, a', Nat.and_assoc, Nat.and_self]
        exact hzb (hz_eq ▸ ha'_mem)
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : (if !op then andD d a' c' else orD d a' c') = z := by
        cases op
        · simp [z, binD, a', c', andD_mask]
        · simp [z, binD, a', c', orD_mask]
      have h1 : RunD d Y k ((if !op then andD d a' c' else orD d a' c') :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      set ka := decide (a' ∈ rest)
      set kb := decide (c' ∈ rest)
      set tail := (rest.erase a').erase c'
      have htail_nd : tail.Nodup := (hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail := by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail := (hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail := by
        rw [mem_kept]; rintro (⟨_, h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) := by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept, mem_kept, (hrest_nd.erase a').mem_erase_iff, hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka, kb]
      have h2 := Run.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0 := ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d := ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail) := by
        rw [ez, List.mem_cons, List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD d Y (k + 1) (a' :: c' :: tail) := Run.two (!op) ka kb hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac, hna_tail], List.nodup_cons.2 ⟨hnc_tail, htail_nd⟩⟩
      refine ⟨k + 1, a' :: c' :: tail, le_rfl, hnd3, ?_, ?_, h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask256 = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → RunD d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ RunD d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · have hsub' : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw; simp only [List.map_cons, negD, Nat.and_assoc, Nat.and_self] at this; exact this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_one hd hnd hprop hrun ha hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
    · have hsub' : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc, Nat.and_self]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩

theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask256 = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ RunD d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ := reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩

theorem runD_bits {d y s ws} (hd : d &&& mask256 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask256.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask256.testBit j = true := by
    have := congrArg (fun v => v.testBit j) hd; simp [Nat.testBit_and, hj] at this; exact this
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self
    intro w hm; cases save <;> simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm
    · rcases hm with rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact hw _ (by simp [hr])
    · rcases hm with rfl | rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; cases conj <;> cases ka <;> cases kb <;>
      simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm <;>
      rcases hm with rfl | hr <;>
      first | simp [andD, orD, ha, hb, hi, hj] | exact hw _ (by simp only [List.mem_cons]; tauto)

theorem runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (hp.length_eq.trans hl) (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at hm
    rcases hm with rfl | hr
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · exact hw _ (by simp [hr])

theorem lower_base {d : Nat} {roots : List Nat} {T : Nat} (h : availB d roots T = false) :
    Lower d roots T 1 := by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReach] at hr; rw [hr] at ha
    have ht := (availB_iff d roots T).2 ha
    rw [h] at ht; contradiction
  | succ p => omega

def moveBits (tag d w : Nat) : Nat :=
  ((w &&& tag) <<< d) ||| ((w >>> d) &&& tag) |||
    (w ^^^ ((w &&& tag) ||| (w &&& (tag <<< d))))

theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

theorem move_zero (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) : moveBits tag d 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp

def applyMoves (ms : List (Nat × Nat)) (w : Nat) : Nat :=
  ms.foldl (fun acc p => moveBits p.1 p.2 acc) w

def moveOK256 (p : Nat × Nat) : Bool :=
  (p.1 &&& (p.1 <<< p.2) == 0) && (moveBits p.1 p.2 mask256 == mask256)

theorem applyMoves_hom (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b, applyMoves ms (a &&& b) = applyMoves ms a &&& applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ||| b) = applyMoves ms a ||| applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ^^^ b) = applyMoves ms a ^^^ applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256 := by
  induction ms with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    obtain ⟨⟨hz, hm⟩, hps⟩ := hok
    obtain ⟨hand, hor, hxor, h0, h256⟩ := ih hps
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves, List.foldl_cons, move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves, List.foldl_cons, hm]; exact h256

theorem move_invol (tag d w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    moveBits tag d (moveBits tag d w) = w := by
  apply Nat.eq_of_testBit_eq; intro i
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1, ite_true, moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false := by
      have htd := congrArg (fun v : Nat => v.testBit (d + i)) h
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at htd
      have hge : d ≤ d + i := Nat.le_add_right d i
      have hsub : d + i - d = i := Nat.add_sub_cancel_left d i
      simp [hge, hsub, h1] at htd; exact htd
    have h3 : (tag <<< d).testBit (d + i) = true := by
      simp [Nat.testBit_shiftLeft, Nat.le_add_right, Nat.add_sub_cancel_left, h1]
    simp [h2, h3, Nat.add_sub_cancel_left]
  · simp only [h1, ite_false]
    by_cases h2 : (tag <<< d).testBit i = true
    · simp only [h2, ite_true, moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      simp [h2.2, Nat.add_sub_of_le h2.1]
    · simp [h1, h2, moved tag d i w h]

theorem applyMoves_inj (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    Function.Injective (applyMoves ms) := by
  induction ms with
  | nil => intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves, List.foldl_cons] at h
    have h1 := ih hok.2 h
    have := congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1, move_invol p.1 p.2 b hok.1.1] at this

theorem applyMoves_runD {d Y s} (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD d Y s ws) :
    RunD d Y s (ws.map (applyMoves ms)) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hinj := applyMoves_inj ms hok
  have hneg : ∀ a, applyMoves ms (negD d a) = negD d (applyMoves ms a) := fun a => by
    simp only [negD, hand, hxor, h256, hd]
  have hand' : ∀ a b, applyMoves ms (andD d a b) = andD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [andD, hand, hd]
  have hor' : ∀ a b, applyMoves ms (orD d a b) = orD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [orD, hand, hor, hd]
  rw [← hY]
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map _) ih
  | @one s a r save hne0 hned hnm _ ih =>
    have e1 : (negD d a :: kept save a r).map (applyMoves ms) =
        negD d (applyMoves ms a) :: kept save (applyMoves ms a) (r.map (applyMoves ms)) := by
      simp [kept_map, hneg]
    rw [e1] at ih
    refine Run.one save ?_ ?_ ?_ ih
    · intro e; rw [← hneg] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← hneg] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← hneg, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)
  | @two s a b r conj ka kb hne0 hned hnm _ ih =>
    have eop : applyMoves ms (if conj then andD d a b else orD d a b) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) := by
      cases conj <;> simp [hand', hor']
    have e1 : ((if conj then andD d a b else orD d a b) :: kept ka a (kept kb b r)).map (applyMoves ms) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))) := by
      simp [kept_map, eop]
    rw [e1] at ih
    refine Run.two conj ka kb ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop, ← List.map_cons, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)

theorem reach_map_moves (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2 : Nat} (hd : applyMoves ms d2 = d1)
    {roots1 roots2 : List Nat} (hroots : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r)) :
    ∀ {p bank}, NatReach d2 roots2 p bank →
      ∃ bank', NatReach d1 roots1 p bank' ∧ ∀ v ∈ bank, Avail d1 bank' (applyMoves ms v) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hav : ∀ {b b' w}, (∀ v ∈ b, Avail d1 b' (applyMoves ms v)) →
      Avail d2 b w → Avail d1 b' (applyMoves ms w) := by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v, hv, he⟩
    · exact Or.inl (Or.inl (by rw [← hd, ← hand, hz, h0]))
    · exact Or.inl (Or.inr (by rw [← hd, ← hand, h1]))
    · have hve : applyMoves ms v &&& d1 = applyMoves ms w &&& d1 := by rw [← hd, ← hand, ← hand, he]
      exact avail_of_eq hve (hbb v hv)
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1, rfl, hroots⟩
  | succ p ih =>
    intro bank hr
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha
      refine ⟨negD d1 (applyMoves ms a) :: b', Or.inl ⟨b', applyMoves ms a, rfl, hrb', ha'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨negD d1 (applyMoves ms a), List.mem_cons_self, by simp only [negD, hand, hxor, h256, hd]⟩
      · exact avail_cons _ _ (hbb v hv)
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha; have hc' := hav hbb hc
      refine ⟨binD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
        Or.inr ⟨b', applyMoves ms a, applyMoves ms c, op, rfl, hrb', ha', hc'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨binD d1 op (applyMoves ms a) (applyMoves ms c), List.mem_cons_self, by
          cases op <;> simp only [binD, andD, orD, hand, hor, hd, ite_true, ite_false, Bool.false_eq_true]⟩
      · exact avail_cons _ _ (hbb v hv)

theorem lower_iso {d1 d2 T1 T2 L : Nat} {roots1 roots2 : List Nat}
    (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r => availB d1 roots1 (applyMoves ms r)) = true)
    (h1 : Lower d1 roots1 T1 L) : Lower d2 roots2 T2 L := by
  obtain ⟨hand, _, _, h0, _⟩ := applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r) := fun r hr =>
    (availB_iff _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank', hrb', hbb⟩ := reach_map_moves ms hok hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v, hv, he⟩
  · exact Or.inl (Or.inl (by rw [← hT, ← hd, ← hand, hz, h0]))
  · exact Or.inl (Or.inr (by rw [← hT, ← hd, ← hand, ho]))
  · have hve : applyMoves ms v &&& d1 = T1 &&& d1 := by rw [← hT, ← hd, ← hand, ← hand, he]
    exact avail_of_eq hve (hbb v hv)

def pairOK (d T : Nat) (p : Nat × Nat) : Bool :=
  d.testBit p.1 && d.testBit p.2 && (T.testBit p.1 != T.testBit p.2)

def essOK (d T : Nat) (roots : List Nat) (a : Nat) (p : Nat × Nat) : Bool :=
  pairOK d T p && roots.all (fun v => (v == a) || (v.testBit p.1 == v.testBit p.2))

theorem countP_ge_sublist (p : Nat → Bool) {xs ys : List Nat}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) (hall : ∀ a ∈ xs, p a = true) :
    xs.length ≤ ys.countP p := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.1 hnd
    have ham : a ∈ ys := hsub a List.mem_cons_self
    have hperm : ys.Perm (a :: ys.erase a) := List.perm_cons_erase ham
    rw [hperm.countP_eq, List.countP_cons, hall a List.mem_cons_self]
    have ih' := ih hnd' (fun x hx => by
      have hne : x ≠ a := fun e => hna (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem _ hx)))
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [ite_true, List.length_cons]
    omega

theorem lower_slice {d dSub T TSub L : Nat} {roots rootsSub : List Nat}
    (hd : d &&& mask256 = d) (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub)
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (availB dSub rootsSub) = true)
    (singles : List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e => isConstB dSub e.1 && essOK d (T &&& d) (roots.map (· &&& d)) e.1 e.2) = true)
    (hprior : Lower dSub rootsSub TSub L) :
    Lower d roots T (L + singles.length) := by
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (T &&& d) := by
    intro h
    have e : (T &&& d) &&& dSub = TSub &&& dSub := by
      rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run hd hnc' hr ha
  have hws_av : ∀ w ∈ ws, Avail dSub rootsSub w := by
    intro w hw
    obtain ⟨r, hr_m, rfl⟩ := List.mem_map.1 (hws_sub w hw)
    have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
    exact avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub]) hav
  obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hncSub' hrun (p := 0) (bank := rootsSub) rfl hws_av
  have hTSub_av : Avail dSub next TSub := avail_of_eq (by
    rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht
  have hL : L ≤ q := hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst, a ∈ ws := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok (a', r1, r2) hm
    simp only [Bool.and_eq_true, essOK, pairOK, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨_, ⟨⟨hr1, hr2⟩, hdiff⟩, hiso⟩ := hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hsin_const : ∀ a ∈ singles.map Prod.fst, isConstB dSub a = true := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok _ hm
    simp only [Bool.and_eq_true] at hok
    exact hok.1
  have hcnt := countP_ge_sublist (isConstB dSub) hs_nd hsin_mem hsin_const
  simp only [List.length_map] at hcnt
  omega

def runChoices (d : Nat) (pool : List Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => some pool
  | p + 1, bits =>
    let code := bits &&& 1023
    let op := code &&& 3
    let ia := (code >>> 2) &&& 15
    let ib := (code >>> 6) &&& 15
    if ia < pool.length && (op == 2 || ib < pool.length) then
      let a := pool.getD ia 0
      let b := pool.getD ib 0
      let w := if op == 2 then negD d a else binD d (op == 1) a b
      runChoices d (pool ++ [w]) p (bits >>> 10)
    else none

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem runChoices_sound {d : Nat} {roots : List Nat} :
    ∀ (p bits q : Nat) (bank pool result : List Nat),
      NatReach d roots q bank →
      (∀ v ∈ pool, Avail d bank v) →
      runChoices d pool p bits = some result →
      ∃ bank', NatReach d roots (q + p) bank' ∧ ∀ v ∈ result, Avail d bank' v
  | 0, _, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices, Option.some.injEq] at hok; subst hok; exact ⟨bank, hr, hsup⟩
  | p + 1, bits, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨hia, hopb⟩ := hcond
      set code := bits &&& 1023
      set op := code &&& 3
      set ia := (code >>> 2) &&& 15
      set ib := (code >>> 6) &&& 15
      set a := pool.getD ia 0
      set b := pool.getD ib 0
      set w := if op == 2 then negD d a else binD d (op == 1) a b
      have ha : Avail d bank a := hsup a (getD_mem hia)
      have hr1 : NatReach d roots (q + 1) (w :: bank) := by
        by_cases h2 : op = 2
        · simp only [w, h2, beq_self_eq_true, ite_true]
          exact Or.inl ⟨bank, a, rfl, hr, ha⟩
        · have hib : ib < pool.length := hopb.resolve_left h2
          have hb : Avail d bank b := hsup b (getD_mem hib)
          simp only [w, h2, beq_iff_eq, ite_false]
          exact Or.inr ⟨bank, a, b, (op == 1), rfl, hr, ha, hb⟩
      have hsup1 : ∀ v ∈ pool ++ [w], Avail d (w :: bank) v := by
        intro v hv; rcases List.mem_append.1 hv with hv | hv
        · exact avail_cons _ _ (hsup v hv)
        · rw [List.mem_singleton.1 hv]; exact Or.inr ⟨w, List.mem_cons_self, rfl⟩
      obtain ⟨bank', hrb', hsb'⟩ := runChoices_sound p (bits >>> 10) (q + 1) (w :: bank) (pool ++ [w]) result hr1 hsup1 hok
      exact ⟨bank', by simpa [Nat.add_assoc, Nat.add_comm 1] using hrb', hsb'⟩
    · contradiction

def checkCutEntry (dSub : Nat) (rootsSub : List Nat) (LSub s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  let p := (hint >>> 8) &&& 15
  decide (s + p < LSub + ws.countP (isConstB dSub)) &&
  match runChoices dSub rootsSub p (hint >>> 12) with
  | none => false
  | some pool => ws.all (availB dSub pool)

theorem checkCutEntry_sound {d dSub T TSub LSub s : Nat} {rootsSub ws : List Nat}
    (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower dSub rootsSub TSub LSub) (hint : Nat)
    (hchk : checkCutEntry dSub rootsSub LSub s ws hint = true) :
    ¬ RunD d (T &&& d) s ws := by
  intro hrun
  simp only [checkCutEntry, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hineq, hmatch⟩ := hchk
  cases hrc : runChoices dSub rootsSub ((hint >>> 8) &&& 15) (hint >>> 12) with
  | none => rw [hrc] at hmatch; contradiction
  | some pool =>
    rw [hrc] at hmatch
    have hsup0 : ∀ v ∈ rootsSub, Avail dSub rootsSub v := fun v hv => Or.inr ⟨v, hv, rfl⟩
    obtain ⟨bank, hrb, hsb⟩ := runChoices_sound _ _ 0 rootsSub rootsSub pool rfl hsup0 hrc
    simp only [Nat.zero_add] at hrb
    have hws_av : ∀ w ∈ ws, Avail dSub bank w := by
      intro w hw
      have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hmatch w hw)
      rcases hav with hc | ⟨v, hv, he⟩
      · exact Or.inl hc
      · exact avail_of_eq he (hsb v hv)
    have hnc' : ¬ IsConst dSub (T &&& d) := by
      intro h; have e : (T &&& d) &&& dSub = TSub &&& dSub := by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
      rcases h with h0 | h1
      · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
      · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
    obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hnc' hrun hrb hws_av
    have hL := hprior q next hq (avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht)
    omega

def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversP_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : coversP pairs s ws = true := by
  unfold coversP
  by_cases hl : ws.length = s + 1
  · simp only [hl, beq_self_eq_true, ite_true, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  · simp only [hl, beq_iff_eq, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def unorientedCov (pairs : List (Nat × Nat)) (ws : List Nat) : Bool :=
  pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem unorientedCov_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : unorientedCov pairs ws = true := by
  simp only [unorientedCov, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro ⟨u, v⟩ hm
  have hp := List.all_eq_true.1 hpairs (u, v) hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  by_contra! hall
  have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2, hp.2] at heq; contradiction

def maskP (m : Nat) : Nat := 2 ^ m - 1

def projBit (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0

theorem projBit_testBit (rs : List Nat) (w : Nat) (i : Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false := by
  induction rs generalizing i with
  | nil => simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one, decide_false, Bool.false_and, Bool.false_or,
        List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i), decide_true, Bool.true_and, Nat.add_sub_cancel,
        List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false := by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1, Bool.or_false]; exact ih i

theorem projBit_negD {dm : Nat} (hd : dm &&& mask256 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (w : Nat) :
    projBit rs (negD dm w) = projBit rs w ^^^ maskP rs.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_xor, projBit_testBit, maskP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr := hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true := by
      have := congrArg (fun v => v.testBit rs[i]) hd; simp [Nat.testBit_and, hdr] at this; exact this
    simp [hi, negD, hdr, hmr]
  · simp [hi]

theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs : List α) (acc i : Nat) :
    (xs.foldl (fun a x => a ||| g x) acc).testBit i = (acc.testBit i || xs.any (fun x => (g x).testBit i)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

def coversD (mp s : Nat) (dws : List (Nat × Nat × Nat)) : Bool :=
  if dws.length == s + 1 then
    dws.foldl (fun acc d => acc ||| ((d.2.1 ^^^ mp) &&& d.2.2)) 0 == mp
  else
    dws.foldl (fun acc d => acc ||| (d.2.1 ^^^ d.2.2)) 0 == mp

theorem coversD_eq (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) :
    coversD (maskP pairs.length) s (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) =
      coversP pairs s ws := by
  set r1s := pairs.map Prod.fst
  set r2s := pairs.map Prod.snd
  set mp := maskP pairs.length
  have hr1 : r1s.length = pairs.length := List.length_map _
  have hr2 : r2s.length = pairs.length := List.length_map _
  unfold coversD coversP
  simp only [List.length_map]
  split
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
        Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
            Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true, r1s, r2s, List.getElem_map]
          exact hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Nat.testBit_two_pow_sub_one, decide_false, Bool.xor_false, Bool.and_false, not_false_eq_true, Bool.false_eq_true]
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s, bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true, r1s, r2s, List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Bool.xor_false, Bool.false_eq_true, not_false_eq_true]

theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x == f a) = false := beq_false_of_ne (fun e => h (hinj e))
      have hx : (x == a) = false := beq_false_of_ne h
      simp [hf, hx, ih]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat + c.toNat
  let y := (!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1)
    (v : Nat → Nat) (hand : ∀ a b, v (andD d a b) ≤ v a + v b)
    (hor : ∀ a b, v (orD d a b) ≤ v a + v b) : v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => rw [← (p.map v).sum_eq]; exact ih (p.length_eq.trans hl)
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h; cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | grw [← Nat.add_assoc, ← hand]; exact ih' | grw [← Nat.add_assoc, ← hor]; exact ih'

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {dm y s ws} (h : RunD dm y s ws) (hl : ws.length = s + 1)
    (a b c d e f : Nat)
    (ha : dm.testBit a = true) (hb : dm.testBit b = true) (hc : dm.testBit c = true)
    (hd : dm.testBit d = true) (he : dm.testBit e = true) (hf : dm.testBit f = true) :
    eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, andD, Nat.testBit_and, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, orD, Nat.testBit_and, Nat.testBit_or, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def sumBelow (v : Nat → Nat) : List Nat → Nat → Bool
  | [], n => n != 0
  | w :: ws, n => decide (v w < n) && sumBelow v ws (n - v w)

theorem sumBelow_iff (v : Nat → Nat) (ws : List Nat) (n : Nat) :
    sumBelow v ws n = true ↔ (ws.map v).sum < n := by
  induction ws generalizing n with
  | nil => simp [sumBelow]
  | cons w ws ih => rw [sumBelow, Bool.and_eq_true, decide_eq_true_eq, ih, List.map_cons, List.sum_cons]; omega

def scoreCheck (dm y s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  let a := code &&& 255
  let b := (code >>> 8) &&& 255
  let c := (code >>> 16) &&& 255
  let d := (code >>> 24) &&& 255
  let e := (code >>> 32) &&& 255
  let f := (code >>> 40) &&& 255
  dm.testBit a && dm.testBit b && dm.testBit c && dm.testBit d && dm.testBit e && dm.testBit f &&
    ws.length == s + 1 && sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)

theorem scoreCheck_no {dm y s ws} (h : RunD dm y s ws) (code : Nat) :
    scoreCheck dm y s ws code = false := by
  unfold scoreCheck
  by_cases hok : dm.testBit (code &&& 255) = true ∧ dm.testBit ((code >>> 8) &&& 255) = true ∧
      dm.testBit ((code >>> 16) &&& 255) = true ∧ dm.testBit ((code >>> 24) &&& 255) = true ∧
      dm.testBit ((code >>> 32) &&& 255) = true ∧ dm.testBit ((code >>> 40) &&& 255) = true ∧
      ws.length = s + 1
  · obtain ⟨ha, hb, hc, hd, he, hf, hl⟩ := hok
    simp only [ha, hb, hc, hd, he, hf, hl, beq_self_eq_true, Bool.true_and]
    by_contra hbad
    have hsum := (sumBelow_iff _ _ _).1 (Bool.eq_true_of_not_eq_false hbad)
    exact (Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _ ha hb hc hd he hf)) hsum
  · by_contra hbad
    have ht := Bool.eq_true_of_not_eq_false hbad
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hok ⟨ht.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.2, ht.1.1.1.1.1.2, ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2⟩

def scr (dm y s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck dm y s zs)

theorem scr_no {dm y s : Nat} (pool : List Nat) {zs : List Nat}
    (h : RunD dm y s zs) : scr dm y s pool zs = false := by
  unfold scr; rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]
  intro x _; rw [scoreCheck_no h x]; simp

def nextD (dm : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         (f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            (f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
              (slack ≥ 2 && f (w :: a :: b :: r))))

theorem nextD_one {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  have hnc : ws.contains (negD dm a) = false := by
    cases h : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true => simp [kept] at ht hh; simp [ht, show 2 ≤ s + 2 - ws.length by omega]

theorem nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => f i && span f n (i + 1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o + n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem range_split {P : Nat → Prop} {lo mid hi : Nat}
    (h1 : ∀ i, lo ≤ i → i < mid → P i) (h2 : ∀ i, mid ≤ i → i < hi → P i) :
    ∀ i, lo ≤ i → i < hi → P i := fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi

def fld (T w i : Nat) : Nat :=
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 52 then 4503599627370495 else if w == 256 then mask256 else 2 ^ w - 1)

def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo

def hw256 (seed w : Nat) : Nat :=
  let x := (((w &&& 4294967295) ^^^ seed) * 2654435761 +
            (((w >>> 32) &&& 4294967295) ^^^ seed) * 2246822519 +
            (((w >>> 64) &&& 4294967295) ^^^ seed) * 3266489917 +
            (((w >>> 96) &&& 4294967295) ^^^ seed) * 668265263 +
            (((w >>> 128) &&& 4294967295) ^^^ seed) * 374761393 +
            (((w >>> 160) &&& 4294967295) ^^^ seed) * 1274126177 +
            (((w >>> 192) &&& 4294967295) ^^^ seed) * 2869860233 +
            (((w >>> 224) &&& 4294967295) ^^^ seed) * 1640531527) &&& 4294967295
  let y := ((x ^^^ (x >>> 16)) * 2246822519) &&& 4294967295
  ((y ^^^ (y >>> 13)) * 3266489917) &&& 4294967295

def hz (seed : Nat) : List Nat → Nat
  | [] => 0
  | w :: t => hw256 seed w + hz seed t

def hk (seed : Nat) (zs : List Nat) : Nat := hz seed zs &&& 4294967295

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def foundH (S : Nat → Nat → List Nat) (N : Nat → Nat) (htAt : Nat → Nat → Nat)
    (idxH : Nat → Nat → Nat) (s h : Nat) (zs : List Nat) : Bool :=
  let i := idxH s h
  decide (i < N s) && (htAt s i == h) && zs.isPerm (S s i)

def nextD_decor (dm mp : Nat) (slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  dws.any fun da =>
    let a := da.1
    let ra := dws.erase da
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
         let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
         (f (dw :: ra) || (slack ≥ 2 && f (dw :: da :: ra))))) ||
    ra.any fun db =>
      let b := db.1
      a ≤ b && (let r := ra.erase db
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
            let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                      else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
            (f (dw :: r) || (slack ≥ 1 && (f (dw :: da :: r) || f (dw :: db :: r))) ||
              (slack ≥ 2 && f (dw :: da :: db :: r))))

theorem nextD_decor_gen (dm mp : Nat) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w, (dec w).1 = w)
    (hneg : ∀ a, (negD dm a, (dec a).2.1 ^^^ mp, (dec a).2.2 ^^^ mp) = dec (negD dm a))
    (hbin : ∀ (c : Bool) a b,
      (if c then (if c then andD dm a b else orD dm a b, (dec a).2.1 &&& (dec b).2.1, (dec a).2.2 &&& (dec b).2.2)
       else (if c then andD dm a b else orD dm a b, (dec a).2.1 ||| (dec b).2.1, (dec a).2.2 ||| (dec b).2.2)) =
      dec (if c then andD dm a b else orD dm a b))
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    nextD_decor dm mp slack (ws.map dec) g = nextD dm slack ws (fun zs => g (zs.map dec)) := by
  have hinj : Function.Injective dec := fun x y h => by rw [← hfst x, ← hfst y, h]
  have herase : ∀ (l : List Nat) x, (l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x => erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w, (l.map dec).any (fun x => x.1 == w) = l.contains w := by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map, Function.comp_def, hfst, herase, hcont, hneg, hbin, List.map_cons]

theorem nextD_decor_eq {dm : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true)
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    let dec := fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)
    nextD_decor dm (maskP pairs.length) slack (ws.map dec) g =
      nextD dm slack ws (fun zs => g (zs.map dec)) := by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro a
    simp only [dec, projBit_negD hd hr1, projBit_negD hd hr2, List.length_map]
  · intro c a b
    cases c <;> simp only [dec, ↓reduceIte, Bool.false_eq_true, projBit_andD hr1, projBit_andD hr2,
      projBit_orD hr1, projBit_orD hr2]

def colB (mp : Nat) (d : Bool) (p : Nat × Nat) : Nat :=
  if d then (p.1 ^^^ mp) &&& p.2 else p.1 ^^^ p.2

def addC (x : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (c.1 ||| x, c.2.1 ||| (c.1 &&& x), c.2.2 ||| (c.2.1 &&& x))

def cov3 (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) : Nat × Nat × Nat :=
  dws.foldl (fun c dw => addC (colB mp d dw.2) c) (0, 0, 0)

def takeOne (c : Nat × Nat × Nat) (x : Nat) : Nat := (c.1 ^^^ x) ||| c.2.1
def takeTwo (c : Nat × Nat × Nat) (x y : Nat) : Nat :=
  (c.1 ^^^ (x ||| y)) ||| (c.2.1 &&& (x ^^^ y)) ||| c.2.2

theorem cov3_bit (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) (i : Nat) :
    let k := dws.countP (fun dw => (colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k) := by
  have hgen : ∀ (xs : List (Nat × Nat × Nat)) (c : Nat × Nat × Nat) (k0 : Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k := k0 + xs.countP (fun dw => (colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k) := by
    intro xs
    induction xs with
    | nil => intro c k0 ⟨h1, h2, h3⟩; simp [h1, h2, h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1, h2, h3⟩
      simp only [List.foldl_cons, List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) := by
        simp only [addC, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb, Nat.le_add_left]
      have ih' := ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc, Nat.add_comm 1] using ih'
  simpa only [cov3, Nat.zero_testBit, Nat.zero_add] using hgen dws (0, 0, 0) 0 (by simp)

theorem cov3_perm (mp : Nat) (d : Bool) {xs ys : List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys := by
  have heq : ∀ i, (cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i := by
    intro i
    obtain ⟨a1, a2, a3⟩ := cov3_bit mp d xs i
    obtain ⟨b1, b2, b3⟩ := cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i => (heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.2)

theorem takeOne_eq (mp : Nat) (d : Bool) (a : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, _⟩ := cov3_bit mp d (a :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeOne, Nat.testBit_or, Nat.testBit_xor, h1, h2, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, decide_true, Bool.xor_false, Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 1 ≤ k + 3 by omega,
      decide_true, Bool.xor_true, Bool.or_true, Bool.or_false]

theorem takeTwo_eq (mp : Nat) (d : Bool) (a b : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, h3⟩ := cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeTwo, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, h1, h2, h3, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega, show 2 ≤ k + 3 + 1 + 1 by omega, show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true, Bool.xor_true, Bool.xor_false, Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false])

theorem cov3_coversD (mp s : Nat) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    let d := (dw :: rest).length == s + 1
    ((cov3 mp d rest).1 ||| colB mp d dw.2 == mp) = coversD mp s (dw :: rest) := by
  intro d
  have e : ∀ b : Bool, ((cov3 mp b rest).1 ||| colB mp b dw.2) =
      (dw :: rest).foldl (fun acc x => acc ||| colB mp b x.2) 0 := by
    intro b; apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1, _, _⟩ := cov3_bit mp b rest i
    rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, Nat.testBit_or, h1, List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw => (colB mp b dw.2).testBit i)) =
        rest.any (fun x => (colB mp b x.2).testBit i) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.succ_le_iff, List.countP_pos_iff, List.any_eq_true]
    rw [hp, Bool.or_comm]
  have hf : ∀ b : Bool, (cov3 mp b rest).1 ||| colB mp b dw.2 =
      (dw :: rest).foldl (fun acc x => acc ||| (if b then (x.2.1 ^^^ mp) &&& x.2.2 else x.2.1 ^^^ x.2.2)) 0 := by
    intro b; simpa only [colB] using e b
  unfold coversD
  dsimp only [d]
  cases (dw :: rest).length == s + 1
  · simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg (· == mp) (hf false)
  · simpa only [↓reduceIte] using congrArg (· == mp) (hf true)

def nextD_cov (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let covF := cov3 mp false dws
  let covT := cov3 mp true dws
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  dws.any fun da =>
    let a := da.1
    (slack ≥ 1 &&
      (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
       let uok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 pneg) == mp
       let uok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 pneg) == mp)
       (uok0 || uok1) &&
       (let w := negD dm a
        w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
          let dw := (w, pneg)
          let ra := dws.erase da
          ((uok0 && f (dw :: ra)) || (uok1 && f (dw :: da :: ra)))))) ||
    (dws.erase da).any fun db =>
      let b := db.1
      a ≤ b &&
        [false, true].any fun conj =>
          let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                    else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
          let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
          let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
          let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
          let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w := if conj then andD dm a b else orD dm a b
           w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
             let dw := (w, pz)
             let r := (dws.erase da).erase db
             ((ok0 && f (dw :: r)) || (ok1a && f (dw :: da :: r)) || (ok1b && f (dw :: db :: r)) || (ok2 && f (dw :: da :: db :: r))))

theorem nextD_cov_eq (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (g : List (Nat × Nat × Nat) → Bool) :
    nextD_cov dm mp s slack dws g =
      nextD_decor dm mp slack dws (fun dzs => coversD mp s dzs && g dzs) := by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      refine ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra
        rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 :
          (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra)
        rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hu0, hf0⟩ | ⟨⟨hsl2, hu1⟩, hf1⟩
      · left; exact ⟨hcov0 ▸ hu0, hf0⟩
      · right; exact ⟨hsl2, hcov1 ▸ hu1, hf1⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw]
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r
      rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r)
      rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r)
      rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r)
      rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with ((⟨hu0, hf0⟩ | ⟨⟨hsl1, hu1a⟩, hf1a⟩) | ⟨⟨hsl1, hu1b⟩, hf1b⟩) | ⟨⟨hsl2, hu2⟩, hf2⟩
      · left; left; exact ⟨hcov0' ▸ hu0, hf0⟩
      · left; right; exact ⟨hsl1, Or.inl ⟨hcov1a' ▸ hu1a, hf1a⟩⟩
      · left; right; exact ⟨hsl1, Or.inr ⟨hcov1b' ▸ hu1b, hf1b⟩⟩
      · right; exact ⟨hsl2, hcov2' ▸ hu2, hf2⟩
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra; rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra); rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hc0, hg0⟩ | ⟨hsl2, hc1, hg1⟩
      · have hu0 : ((takeOne _ _ ||| _) == mp) = true := hcov0.symm ▸ hc0
        exact ⟨hsl, Or.inl hu0, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl ⟨hu0, hg0⟩⟩
      · have hu1 : ((_ ||| _) == mp) = true := hcov1.symm ▸ hc1
        exact ⟨hsl, Or.inr ⟨hsl2, hu1⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, hu1⟩, hg1⟩⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw] at hfx
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r; rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r); rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r); rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r); rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with (⟨hc0, hg0⟩ | ⟨hsl1, ⟨hc1a, hg1a⟩ | ⟨hc1b, hg1b⟩⟩) | ⟨hsl2, hc2', hg2⟩
      · have u0 : ((takeTwo _ _ _ ||| _) == mp) = true := hcov0'.symm ▸ hc0
        exact ⟨Or.inl (Or.inl (Or.inl u0)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨u0, hg0⟩))⟩
      · have u1a : ((takeOne _ _ ||| _) == mp) = true := hcov1a'.symm ▸ hc1a
        exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1, u1a⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hsl1, u1a⟩, hg1a⟩))⟩
      · have u1b : ((takeOne _ _ ||| _) == mp) = true := hcov1b'.symm ▸ hc1b
        exact ⟨Or.inl (Or.inr ⟨hsl1, u1b⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hsl1, u1b⟩, hg1b⟩)⟩
      · have u2 : ((_ ||| _) == mp) = true := hcov2'.symm ▸ hc2'
        exact ⟨Or.inr ⟨hsl2, u2⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, u2⟩, hg2⟩⟩

def bar (dm Y : Nat) (pairs : List (Nat × Nat)) (r1s r2s : List Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (htAt idxH : Nat → Nat → Nat)
    (ori : List Nat → List Nat) (seed : Nat) (pool : List Nat) (cutHitH : Nat → Nat → List Nat → Bool) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [Y])
  | s + 1, i =>
    let dws := SD (s + 1) i
    !(nextD_cov dm mp s (s + 2 - dws.length) dws fun dzs =>
        let zs := dzs.map Prod.fst
        !(scr dm Y s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))

theorem bar_all {dm T : Nat} {pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH cap}
    (hd : dm &&& mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hr : ∀ {u ys}, RunD dm (T &&& dm) u ys → RunD dm (T &&& dm) u (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hc : ∀ s ≤ cap, ∀ i < N s, bar dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ RunD dm (T &&& dm) s (S s i) := by
  subst hr1_eq hr2_eq hmp_eq
  have hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    have hb := hc s hs i hi
    cases s with
    | zero => simp [bar, zero_done hh rfl] at hb
    | succ s =>
      by_contra! hn
      let F (zs : List Nat) :=
        coversP pairs s zs && !(scr dm (T &&& dm) s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz))
      have hF (zs) (hz : RunD dm (T &&& dm) s zs) : F zs = true := by
        have hcz := hr hz
        have hcutf : cutHitH s (hk seed (ori zs)) (ori zs) = false := by
          cases h : cutHitH s (hk seed (ori zs)) (ori zs) with
          | false => rfl
          | true => exact absurd hcz (hcut h)
        simp only [F, coversP_ok hd pairs hpairs hz, scr_no pool hz, hcutf, Bool.not_false, Bool.true_and, foundH]
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rintro ⟨hj, _⟩
        by_contra! hp
        have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hcz)
      have hN := nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD, List.length_map, nextD_cov_eq, nextD_decor_eq hd pairs hr1 hr2] at hb
      have hFeq : (fun zs => coversD (maskP pairs.length) s (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          (let zs' := (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(scr dm (T &&& dm) s pool zs') &&
           (let cz := ori zs'
            let h := hk seed cz
            !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))) = F := by
        funext zs
        have hfst : (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst = zs := by
          simp [List.map_map, Function.comp_def]
        rw [coversD_eq, hfst]
        simp only [F, Bool.and_assoc]
      rw [hFeq, hN] at hb
      contradiction

def pickMin (seed : Nat) (orig : List Nat) : List (List (Nat × Nat)) → List Nat → Nat → List Nat
  | [], best, _ => best
  | ms :: rest, best, bestH =>
    let img := orig.map (applyMoves ms)
    let h := hk seed img
    if h < bestH then pickMin seed orig rest img h else pickMin seed orig rest best bestH

theorem pickMin_runD {dm Y u} (seed : Nat) (orig : List Nat) (h0 : RunD dm Y u orig) :
    ∀ (syms : List (List (Nat × Nat))) (best : List Nat) (bestH : Nat),
      syms.all (fun ms => ms.all moveOK256 && (applyMoves ms dm == dm) && (applyMoves ms Y == Y)) = true →
      RunD dm Y u best →
      RunD dm Y u (pickMin seed orig syms best bestH)
  | [], _, _, _, hb => hb
  | ms :: rest, best, bestH, hok, hb => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runD seed orig h0 rest _ _ hok.2 (applyMoves_runD ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runD seed orig h0 rest best bestH hok.2 hb

def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask256 (w.getD i 0) acc) mask256
  | .or  => g.inputs.foldr (fun i acc => orD mask256 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask256 | i :: _ => negD mask256 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask256.testBit r = true := by simp [mask256_bit, hr]
  have hgd : ∀ i, (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? with | none => simp | some v => rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.all_cons, id_eq, andD, Nat.testBit_and, Nat.testBit_and, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.any_cons, id_eq, orD, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    cases g.inputs with
    | nil => simp [hm]
    | cons i l => simp only [List.map_cons, List.headD_cons, negD, Nat.testBit_and, Nat.testBit_xor, hm, Bool.and_true, Bool.xor_true, hgd]

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]

theorem execN_reach (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), NatReach mask256 roots p bank →
      (∀ v ∈ w, Avail mask256 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask256 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask256 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))

    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask256 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask256 a mask256 &&& mask256 = a &&& mask256 := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask256 a 0 &&& mask256 = a &&& mask256 := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask256 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by simp [binD, andD, Nat.and_assoc, Nat.and_self]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask256.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD mask256 (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩

def xs256 : List Nat :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]

def pt8 (r : Nat) : Fin 8 → Bool := fun i => r.testBit i.val

theorem xs256_bits : ∀ r : Fin 256, xs256.map (·.testBit r.val) = List.ofFn (pt8 r.val) := by
  decide +kernel

theorem lower_to_circuit (f : (Fin 8 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 256, T.testBit r.val = f (pt8 r.val))
    (hlow : Lower mask256 xs256 T lb) :
    ∀ t : ℕ, HasCircuitSize 8 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ xs256, Avail mask256 xs256 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates xs256 hfan 0 xs256 xs256 rfl hsup0
  have hout : (execN C.gates xs256).getD C.output 0 &&& mask256 = T &&& mask256 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask256_bit]
    by_cases hlt : r < 256
    · simp only [hlt, decide_true, Bool.and_true]
      have h1 := execN_bit C.gates xs256 r hlt (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [xs256_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates xs256).map (·.testBit r)).getD C.output false =
          ((execN C.gates xs256).getD C.output 0).testBit r := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates xs256)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      have h3 : (C.wires (List.ofFn (pt8 r))).getD C.output false = f (pt8 r) := hev (pt8 r)
      exact h2.trans (h3.trans (hT ⟨r, hlt⟩).symm)
    · simp [hlt]
  have hav_out : Avail mask256 bank ((execN C.gates xs256).getD C.output 0) := by
    by_cases hi : C.output < (execN C.gates xs256).length
    · exact hsup _ (getD_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hL := hlow p bank hr (avail_of_eq hout hav_out)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end FirstGateKernel

namespace FirstGateRelabel

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity FirstGateKernel

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m

def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩

def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false

theorem rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (step W g) (step W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega, by simp [step]; omega, ?_⟩
  intro w
  simp only [step, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap n m π w < W'.length := by
      unfold wmap
      split
      · have := (π ⟨w, by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap n m π w = W'.length := by
      unfold wmap
      split
      · omega
      · omega
    rw [he, hw, getD_snoc_eq, getD_snoc_eq]
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

theorem rel_init (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]

theorem relabel_size {n m : ℕ} (π : Fin n → Fin m) (h : (Fin n → Bool) → Bool) (s : ℕ)
    (hc : HasCircuitSize n h s) : HasCircuitSize m (fun x => h (x ∘ π)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := hc
  refine ⟨relabel n m π C, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact ⟨(ok g0 hg0).1, by simpa [relGate] using (ok g0 hg0).2⟩
  · simpa [relabel, Circuit.size] using hsz
  · intro x
    show _ = h (x ∘ π)
    rw [← hev (x ∘ π)]
    have := (rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output
    exact this

end FirstGateRelabel

namespace FirstGate109479

open PEqualNP.MetaComplexity
open FirstGateKernel

private def target : Nat := (18446461494922838016 * 2 ^ 64 + 18442240474082181120)
private def domain : Nat := 2 ^ 128 - 1
private def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
private def pairs : List (Nat × Nat) := [(20, 52), (31, 52), (36, 52), (47, 52), (48, 52), (51, 52), (79, 52), (85, 52), (104, 52), (112, 52), (21, 53), (37, 53), (49, 53), (22, 54), (38, 54), (50, 54), (23, 55), (39, 55), (51, 55), (24, 56), (31, 56), (40, 56), (47, 56), (48, 56), (51, 56), (79, 56), (85, 56), (104, 56), (112, 56), (25, 57), (41, 57), (49, 57), (26, 58), (42, 58), (50, 58), (27, 59), (43, 59), (51, 59), (28, 60), (44, 60), (29, 61), (45, 61), (30, 62), (46, 62), (31, 63), (47, 63), (18, 82), (31, 82), (47, 82), (51, 82), (66, 82), (79, 82), (80, 82), (85, 82), (104, 82), (112, 82), (19, 83), (67, 83), (81, 83), (22, 86), (70, 86), (84, 86), (23, 87), (71, 87), (85, 87), (24, 88), (31, 88), (47, 88), (51, 88), (72, 88), (79, 88), (80, 88), (85, 88), (104, 88), (112, 88), (25, 89), (73, 89), (81, 89), (26, 90), (74, 90), (27, 91), (75, 91), (28, 92), (76, 92), (84, 92), (29, 93), (77, 93), (85, 93), (30, 94), (78, 94), (31, 95), (79, 95), (31, 97), (33, 97), (47, 97), (51, 97), (65, 97), (79, 97), (85, 97), (96, 97), (104, 97), (112, 97), (31, 98), (34, 98), (47, 98), (51, 98), (66, 98), (79, 98), (85, 98), (96, 98), (104, 98), (112, 98), (35, 99), (67, 99), (31, 100), (36, 100), (47, 100), (51, 100), (68, 100), (79, 100), (85, 100), (96, 100), (104, 100), (112, 100), (37, 101), (69, 101), (38, 102), (70, 102), (39, 103), (71, 103), (41, 105), (73, 105), (104, 105), (42, 106), (74, 106), (104, 106), (43, 107), (75, 107), (44, 108), (76, 108), (104, 108), (45, 109), (77, 109), (46, 110), (78, 110), (47, 111), (79, 111), (49, 113), (81, 113), (112, 113), (50, 114), (112, 114), (51, 115), (84, 116), (112, 116), (85, 117), (104, 120), (112, 120)]

private def decorate (ps : List (Nat × Nat)) (w : Nat) : Nat × Nat × Nat :=
  (w, projBit (ps.map Prod.fst) w, projBit (ps.map Prod.snd) w)

private def search (cut : Nat → List Nat → Bool) (ps : List (Nat × Nat)) (d y : Nat) :
    Nat → List (Nat × Nat × Nat) → Bool
  | 0, ws => ws.map Prod.fst == [y]
  | s + 1, ws =>
    !cut (s + 1) (ws.map Prod.fst) && (decide (ws.length ≤ s + 2) &&
      nextD_cov d (maskP ps.length) s (s + 2 - ws.length) ws (search cut ps d y s))

private theorem search_complete {ps : List (Nat × Nat)} {d y : Nat} {cut : Nat → List Nat → Bool}
    (hd : d &&& mask256 = d)
    (hp : ps.all (fun p => d.testBit p.1 && d.testBit p.2 &&
      !(y &&& d).testBit p.1 && (y &&& d).testBit p.2) = true)
    (hcut : ∀ {s ws}, RunD d (y &&& d) s ws → cut s ws = false)
    {s : Nat} {ws : List Nat} (h : RunD d (y &&& d) s ws) :
    search cut ps d (y &&& d) s (ws.map (decorate ps)) = true := by
  have hp1 : ∀ r ∈ ps.map Prod.fst, d.testBit r = true := by
    intro r hr
    obtain ⟨p, hm, rfl⟩ := List.mem_map.1 hr
    have h' := List.all_eq_true.1 hp p hm
    simp only [Bool.and_eq_true] at h'
    exact h'.1.1.1
  have hp2 : ∀ r ∈ ps.map Prod.snd, d.testBit r = true := by
    intro r hr
    obtain ⟨p, hm, rfl⟩ := List.mem_map.1 hr
    have h' := List.all_eq_true.1 hp p hm
    simp only [Bool.and_eq_true] at h'
    exact h'.1.1.2
  induction s generalizing ws with
  | zero =>
    rw [zero_done h rfl]
    simp [search, decorate]
  | succ s ih =>
    simp only [search, List.length_map, Bool.and_eq_true]
    have hmap : (ws.map (decorate ps)).map Prod.fst = ws := by
      rw [List.map_map, show Prod.fst ∘ decorate ps = id from rfl, List.map_id]
    refine ⟨?_, decide_eq_true (run_len h), ?_⟩
    · rw [hmap, hcut h]; rfl
    unfold decorate
    rw [nextD_cov_eq, nextD_decor_eq hd ps hp1 hp2]
    apply nextD_complete h s rfl ws (List.Perm.refl _)
    intro zs hz
    have hcov := coversP_ok hd ps hp hz
    have hrest := ih hz
    change coversD (maskP ps.length) s (zs.map (decorate ps)) &&
      search cut ps d (y &&& d) s (zs.map (decorate ps)) = true
    rw [show coversD (maskP ps.length) s (zs.map (decorate ps)) =
      coversP ps s zs from coversD_eq ps s zs, hcov, hrest] <;> decide

private def sorted (ws : List Nat) : List Nat := ws.insertionSort (· ≤ ·)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pairsValid : pairs.all (fun p => domain.testBit p.1 && domain.testBit p.2 &&
      !(target &&& domain).testBit p.1 && (target &&& domain).testBit p.2) = true := by
  decide +kernel

private theorem domainValid : domain &&& mask256 = domain := by decide +kernel

private theorem checked_lower {d t bound : Nat} {rs : List Nat} {ps : List (Nat × Nat)}
    (hd : d &&& mask256 = d) (hn : ¬ IsConst d t)
    (hnorm : rs.map (· &&& d) = rs) (hnd : rs.Nodup)
    (hp : ps.all (fun p => d.testBit p.1 && d.testBit p.2 &&
      !(t &&& d).testBit p.1 && (t &&& d).testBit p.2) = true)
    (hc : ∀ k : Fin bound, rs.sublists.all (fun ws =>
      !unorientedCov ps ws || !search (fun _ _ => false) ps d (t &&& d) k.val
        (ws.map (decorate ps))) = true) :
    Lower d rs t bound := by
  intro p bank hreach htarget
  by_contra! hsmall
  obtain ⟨s, ws, hs, hws, hsub, hrun⟩ := reach_to_run hd hn hreach htarget
  have hlt : s < bound := by omega
  rw [hnorm] at hsub
  let sub := rs.filter (fun w => decide (w ∈ ws))
  have hperm : ws.Perm sub := by
    apply (List.perm_ext_iff_of_nodup hws (hnd.filter _)).2
    intro x
    simp only [sub, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hsub x hx, hx⟩, And.right⟩
  have hf : sub ∈ rs.sublists := List.mem_sublists.2 List.filter_sublist
  have hu := List.all_eq_true.1 (hc ⟨s, hlt⟩) sub hf
  have hr := Run.perm hperm hrun
  have hv := unorientedCov_ok hd ps hp hr
  have hx := search_complete hd hp (fun _ => rfl) hr
  simp [hv, hx] at hu

private def sliceDomain1 : Nat := 113427455640312821154458202477256070485

private def sliceRoots1 : List Nat := [90741964512250256923566561981804856388, 106755252367353243439490072919770419280, 112986103672840786830899999354776474880, 113425724901102294080879087500945326080, 113427455613903433655852337969212948480, 113427455640312821148309287786019553280]

namespace ProjectionDonor

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xe8c8e000e8c8e000e8c8e000e8c8e000e8c8e000e8c8e000e8c8e000e8c8e000
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xe8a8e8a8e000e000e8a8e8a8e000e000e8a8e8a8e000e000e8a8e8a8e000e000
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xe8e8a8a8c8c80000e8e8a8a8c8c80000e8e8a8a8c8c80000e8e8a8a8c8c80000
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xe8e8e8a8e8c8e000e8e8e8a8e8c8e000e8e8e8a8e8c8e000e8e8e8a8e8c8e000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_31
def pairsG : List (Nat × Nat) := [(3, 19), (5, 13), (6, 14), (6, 22), (7, 15), (7, 23), (9, 13), (10, 14), (11, 15), (11, 27), (12, 13), (12, 14), (17, 19), (18, 19), (18, 22), (20, 22), (21, 23), (21, 29), (25, 27), (25, 29), (26, 27), (26, 30), (28, 29), (28, 30)]
def r1sG : List Nat := [3, 5, 6, 6, 7, 7, 9, 10, 11, 11, 12, 12, 17, 18, 18, 20, 21, 21, 25, 25, 26, 26, 28, 28]
def r2sG : List Nat := [19, 13, 14, 22, 15, 23, 13, 14, 15, 27, 13, 14, 19, 19, 22, 22, 23, 29, 27, 29, 27, 30, 29, 30]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [30834007674381, 30816743918862]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000000000000000000000000000000000000000000000000000ff00ff0000000000000000000000000000000000000000000000000000000000f0f0f0f000000000000000000000000000000000000000000000000000000000cccccccc00000000000000000000000000000000000000000000000000000000aaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff0000000000000000000000000000000000000000000000000000000000000fc0fc00000000000000000000000000000000000000000000000000000000000c38c3e00000000000000000000000000000000000000000000000000000000003063bd00000000000000000000000000000000000000000000000000000000000f1373
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff2290000000000000000000000000000000000000000000000000000000000fe0fd60000000000000000000000000000000000000000000000000000000000ebcdfe0000000000000000000000000000000000000000000000000000000000b5fbbd00000000000000000000000000000000000000000000000000000000005f3773
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_31 == dom_31) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_31 goal_31 := by
    have h0 : isConstB dom_31 goal_31 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_31

theorem low_31 : Lower dom_31 roots_31 goal_31 6 := S_31.noCircuit

def isoMv_47 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_47 : Lower dom_47 roots_47 goal_47 6 :=
  lower_iso isoMv_47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31

def isoMv_55 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_55 : Lower dom_55 roots_55 goal_55 6 :=
  lower_iso isoMv_55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31

namespace S_63
def pairsG : List (Nat × Nat) := [(3, 19), (3, 35), (5, 13), (5, 37), (6, 14), (6, 22), (7, 15), (7, 23), (7, 39), (9, 13), (10, 14), (11, 15), (11, 27), (11, 43), (12, 13), (12, 14), (17, 19), (18, 19), (18, 22), (20, 22), (21, 23), (21, 29), (21, 53), (25, 27), (25, 29), (26, 27), (26, 30), (28, 29), (28, 30), (33, 35), (33, 37), (34, 35), (36, 37), (38, 39), (38, 46), (38, 54), (41, 43), (41, 45), (42, 43), (42, 46), (44, 45), (44, 46), (49, 51), (49, 53), (50, 51), (50, 54), (52, 53), (52, 54), (57, 59), (57, 61), (58, 59), (58, 62), (60, 61), (60, 62)]
def r1sG : List Nat := [3, 3, 5, 5, 6, 6, 7, 7, 7, 9, 10, 11, 11, 11, 12, 12, 17, 18, 18, 20, 21, 21, 21, 25, 25, 26, 26, 28, 28, 33, 33, 34, 36, 38, 38, 38, 41, 41, 42, 42, 44, 44, 49, 49, 50, 50, 52, 52, 57, 57, 58, 58, 60, 60]
def r2sG : List Nat := [19, 35, 13, 37, 14, 22, 15, 23, 39, 13, 14, 15, 27, 43, 13, 14, 19, 19, 22, 22, 23, 29, 53, 27, 29, 27, 30, 29, 30, 35, 37, 35, 37, 39, 46, 54, 43, 45, 43, 46, 45, 46, 51, 53, 51, 54, 53, 54, 59, 61, 59, 62, 61, 62]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [7954919394829, 66220764504846, 7946329331219, 7954633198862, 64017495100691, 30817030906637, 66216485327629]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 3
  | 6 => 14
  | 7 => 10
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xc0a3e8bd4072612239fb638c
  | 6, 0 => 0x956a5a7b75f2a47860c081b74323f83b3e51fe3b34bd92e321f40ce02142aef31eebcae41ae5543517941e370ed48efb0eccb7400ae213d9
  | 7, 0 => 0xb03b1c5fa42346308f8b65ae69904ec9448b58423e51fe3b358f846f242a74e0196926bf0b486ca2
  | 8, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00ff00ff00000000000000000000000000000000000000000000000000e0e0e0e0e0e0e0e00000000000000000000000000000000000000000000000008888888888888888000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000fcccf000fcccf000000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000cccccccccccccccc000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaa
  | 0, 1 => 0xffffffff000000000000000000000000000000000000000000000000ffffffff55555555000000000000000000000000000000000000000000000000eeeeeeeeeeeeeeee000000000000000000000000000000000000000000000000a8a8a8a8a8a8a8a8000000000000000000000000000000000000000000000000f000f000f000f000000000000000000000000000000000000000000000000000cccc0000cccc0000000000000000000000000000000000000000000000000000aaaaaaaa00000000000000000000000000000000000000000000000000000000ffff0000ffff0000
  | 0, 2 => 0xffffaaaaffffaaaa000000000000000000000000000000000000000000000000ffff3333ffff333300000000000000000000000000000000000000000000000000ff00ff00ff00ff0000000000000000000000000000000000000000000000005555555555555555000000000000000000000000000000000000000000000000333333333333333300000000000000000000000000000000000000000000000000f000f000f000f00000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000000ffff0000ffff
  | 0, 3 => 0xffffff00ffffff00000000000000000000000000000000000000000000000000fafafafafafafafa000000000000000000000000000000000000000000000000ffffffffaaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x4b0a809601107315404188205
  | 6, 0, 0 => 0x258e204d888584116220208d5907101336220e20d18e20820f6220e09c58881041263882a0258870823063882a03d9c8388206220e26958883882c6
  | 7, 0, 0 => 0x438820831348388207220f91040e0220e2081888388202b8088388346c11071040e4ba0e2081c8838820a3808812c206
  | 8, 0, 0 => 0x88388206
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 34
  | 6 => 34
  | 7 => 39
  | 8 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 256 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3f03f01f80fe000000000000000000000000000000000000000000000000000000000e007001fc00000000000000000000000000000000000000000000000000000000000039c3000000000000000000000000000000000000000000000000003fffffe0000000000000000000000000000000000000000000000000000000003c33001e06c0000000000000000000000000000000000000000000000000000030c30f1878c1fc000000000000000000000000000000000000000000000000000c30ce86063df300000000000000000000000000000000000000000000000000030c3061f13bcf
  | 0, 1 => 0x1fffffff000000000000000000000000000000000000000000000000003ffffffe0ec430000000000000000000000000000000000000000000000000000f3cfee7f73fff00000000000000000000000000000000000000000000000000000000007039cf000000000000000000000000000000000000000000000000003003001800c000000000000000000000000000000000000000000000000000000c30000606000000000000000000000000000000000000000000000000000000030c3060000000000000000000000000000000000000000000000000000000003ffc001fff0000
  | 0, 2 => 0x3ffc307fff3bcf000000000000000000000000000000000000000000000000003fff317fffc20c0000000000000000000000000000000000000000000000000000fc0fe07f01ff000000000000000000000000000000000000000000000000003cf3cf9e0ec4300000000000000000000000000000000000000000000000000033cf3179f9c20c0000000000000000000000000000000000000000000000000000c00f007801fc000000000000000000000000000000000000000000000000000f3cf0e7873e03000000000000000000000000000000000000000000000000000003ffe000ffff
  | 0, 3 => 0x3ffff01ffffe000000000000000000000000000000000000000000000000000033cf3f79f9fbff000000000000000000000000000000000000000000000000003fffffe1f13bcf
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3f03f41fa0fe54000000000000000000000000000000000000000000000000003aebaf5d7ccffc00000000000000000000000000000000000000000000000000051452a29339c3000000000000000000000000000000000000000000000000003fffffe040210a000000000000000000000000000000000000000000000000003fb7ac1fbfdef5000000000000000000000000000000000000000000000000003aebaf5d7ccffc000000000000000000000000000000000000000000000000002db6deb69fbdf300000000000000000000000000000000000000000000000000175d73ebf37bcf
  | 0, 1 => 0x1fbfdef5000000000000000000000000000000000000000000000000003ffffff44ca53a000000000000000000000000000000000000000000000000003fffffffffffff00000000000000000000000000000000000000000000000000175d73ebf37bcf000000000000000000000000000000000000000000000000003a03a41d20ce54000000000000000000000000000000000000000000000000002db408169f10a100000000000000000000000000000000000000000000000000175d73e040210a000000000000000000000000000000000000000000000000003ffc081fff10a1
  | 0, 2 => 0x3ffd7bffff7bef000000000000000000000000000000000000000000000000003ffd295fff52ad0000000000000000000000000000000000000000000000000000fc0be05f01ab0000000000000000000000000000000000000000000000000028a28c140c8430000000000000000000000000000000000000000000000000001249214960420c0000000000000000000000000000000000000000000000000000e80b405c01a800000000000000000000000000000000000000000000000000051450a2833003000000000000000000000000000000000000000000000000000003f7e000ef5e
  | 0, 3 => 0x3ffffc1ffffef5000000000000000000000000000000000000000000000000003fffffffffffff000000000000000000000000000000000000000000000000003fffffebf37bcf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 256 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 256 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 27 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 27 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 27 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 27 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 5 0) :: stateWiresD n (ids >>> 5)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 5 0) :: stateWiresS n (ids >>> 5)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 11
  | 7 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xb0b62913b03b1c5f69904ec9419260b73ac6befb30b17a1b218c77bb2039fdd7178028051658ec560b486ca2
  | 7, 0 => 0x8302b3d64e31041e17a485a0167ebc1d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x2000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000200000000000010000000000000
  | 7, 0 => 0x100000000000000000000000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_55 roots_55 6 s ws hint
  | 1 => checkCutEntry dom_31 roots_31 6 s ws hint
  | 2 => checkCutEntry dom_47 roots_47 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 14 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 10 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goal_63 := by
    have h0 : isConstB dom_63 goal_63 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_63

theorem low_63 : Lower dom_63 roots_63 goal_63 9 := S_63.noCircuit

end ProjectionDonor

private def a0Moves : List (Nat × Nat) := [(0x2, 63), (0x4, 6), (0x8, 62), (0x10, 12), (0x20, 61), (0x40, 18), (0x80, 60), (0x4, 30), (0x200, 59), (0x400, 30), (0x800, 58), (0x1000, 36), (0x2000, 57), (0x4000, 42), (0x8000, 56), (0x2, 3), (0x20000, 55), (0x200, 9), (0x80000, 54), (0x20000, 3), (0x200000, 53), (0x400000, 3), (0x800000, 52), (0x40, 27), (0x400000, 54), (0x4000000, 15), (0x8000000, 50), (0x10000000, 21), (0x20000000, 49), (0x40000000, 27), (0x80000000, 48), (0x40, 74), (0x400, 24), (0x800000000, 46), (0x40000, 18), (0x2000000000, 45), (0x4000000, 12), (0x8000000000, 44), (0x4000000000, 46), (0x80000000000, 42), (0x100000000000, 6), (0x200000000000, 41), (0x400000000000, 12), (0x800000000000, 40), (0x8, 9), (0x10000000, 60), (0x800, 33), (0x8000000000000, 38), (0x80000, 33), (0x20000000000000, 37), (0x8000000, 27), (0x80000000000000, 36), (0x4000, 21), (0x40000000, 62), (0x80000000000, 3), (0x800000000000000, 34), (0x8000000000000, 9), (0x2000000000000000, 33), (0x800000000000000, 3), (0x8000000000000000, 32), (0x1000, 84), (0x20, 7), (0x80, 90), (0x100000, 16), (0x100000000000, 54), (0x2000, 15), (0x8000, 84), (0x10000000000000, 48), (0x200000, 23), (0x800000, 78), (0x400000, 30), (0x40000000000000, 48), (0x20000000, 31), (0x80000000, 72), (0x20, 1), (0x4000, 90), (0x2000, 24), (0x8000000000, 66), (0x200000, 17), (0x400000000000, 60), (0x20000000, 16), (0x800000000000, 60), (0x200000000000, 63), (0x200000000000, 8), (0x80000000000000, 54), (0x40000000, 23), (0x4000000000000000, 48), (0x8000000000000000, 48), (0x80, 105), (0x4000, 24), (0x8000, 98), (0x800000, 91), (0x40000000, 24), (0x80000000, 84), (0x8000000000, 77), (0x800000000000, 70), (0x80000000000000, 63), (0x8000000000000000, 56), (0x8000, 105), (0x8000, 8), (0x80000000, 90), (0x800000, 16), (0x800000000000, 75), (0x80000000, 24), (0x8000000000000000, 60), (0x80000000000000, 69), (0x8000000000000000, 62), (0x8000000000000000, 63)]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor1 : Lower sliceDomain1 sliceRoots1 target 9 := by
  have masked : Lower ProjectionDonor.dom_63 ProjectionDonor.roots_63
      (ProjectionDonor.goal_63 &&& ProjectionDonor.dom_63) 9 := by
    intro n bank hn ht
    exact ProjectionDonor.low_63 n bank hn (avail_of_eq (by decide +kernel) ht)
  have moved : Lower sliceDomain1 sliceRoots1 (target &&& sliceDomain1) 9 :=
    lower_iso a0Moves (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) masked
  intro n bank hn ht
  exact moved n bank hn (avail_of_eq (by decide +kernel) ht)

private def sliceDomain2 : Nat := 226854911280625642308916404954512140970

private def sliceRoots2 : List Nat := [181483929024500513847133123963609712776, 213510504734706486878980145839540838560, 225972207345681573661799998709552949760, 226851449802204588161758175001890652160, 226854911227806867311704675938425896960, 226854911280625642296618575572039106560]

private def slicePairs2 : List (Nat × Nat) := [(1, 53), (1, 55), (1, 57), (1, 59), (1, 61), (1, 63), (1, 83), (1, 87), (1, 89), (1, 91), (1, 93), (1, 95), (1, 97), (1, 99), (1, 101), (1, 103), (1, 105), (1, 107), (1, 109), (1, 111), (1, 113), (1, 115), (1, 117), (1, 119), (1, 121), (1, 123), (1, 125), (1, 127), (3, 53), (3, 55), (3, 57), (3, 59), (3, 61), (3, 63), (3, 83), (3, 87), (3, 89), (3, 91), (3, 93), (3, 95), (3, 97), (3, 99), (3, 101), (3, 103), (3, 105), (3, 107), (3, 109), (3, 111), (3, 113), (3, 115), (3, 117), (3, 119), (3, 121), (3, 123), (3, 125), (3, 127), (5, 53), (5, 55), (5, 57), (5, 59), (5, 61), (5, 63), (5, 83), (5, 87), (5, 89), (5, 91), (5, 93), (5, 95), (5, 97), (5, 99), (5, 101), (5, 103), (5, 105), (5, 107), (5, 109), (5, 111), (5, 113), (5, 115), (5, 117), (5, 119), (5, 121), (5, 123), (5, 125), (5, 127), (7, 53), (7, 55), (7, 57), (7, 59), (7, 61), (7, 63), (7, 83), (7, 87), (7, 89), (7, 91), (7, 93), (7, 95), (7, 97), (7, 99), (7, 101), (7, 103), (7, 105), (7, 107), (7, 109), (7, 111), (7, 113), (7, 115), (7, 117), (7, 119), (7, 121), (7, 123), (7, 125), (7, 127), (9, 53), (9, 55), (9, 57), (9, 59), (9, 61), (9, 63), (9, 83), (9, 87), (9, 89), (9, 91), (9, 93), (9, 95), (9, 97), (9, 99), (9, 101), (9, 103), (9, 105), (9, 107), (9, 109), (9, 111), (9, 113), (9, 115), (9, 117), (9, 119), (9, 121), (9, 123), (9, 125), (9, 127), (11, 53), (11, 55), (11, 57), (11, 59), (11, 61), (11, 63), (11, 83), (11, 87), (11, 89), (11, 91), (11, 93), (11, 95), (11, 97), (11, 99), (11, 101), (11, 103), (11, 105), (11, 107), (11, 109), (11, 111), (11, 113), (11, 115), (11, 117), (11, 119), (11, 121), (11, 123), (11, 125), (11, 127), (13, 53), (13, 55), (13, 57), (13, 59), (13, 61), (13, 63), (13, 83), (13, 87), (13, 89), (13, 91), (13, 93), (13, 95), (13, 97), (13, 99), (13, 101), (13, 103), (13, 105), (13, 107), (13, 109), (13, 111), (13, 113), (13, 115), (13, 117), (13, 119), (13, 121), (13, 123), (13, 125), (13, 127), (15, 53), (15, 55), (15, 57), (15, 59), (15, 61), (15, 63), (15, 83), (15, 87), (15, 89), (15, 91), (15, 93), (15, 95), (15, 97), (15, 99), (15, 101), (15, 103), (15, 105), (15, 107), (15, 109), (15, 111), (15, 113), (15, 115), (15, 117), (15, 119), (15, 121), (15, 123), (15, 125), (15, 127), (17, 53), (17, 55), (17, 57), (17, 59), (17, 61), (17, 63), (17, 83), (17, 87), (17, 89), (17, 91), (17, 93), (17, 95), (17, 97), (17, 99), (17, 101), (17, 103), (17, 105), (17, 107), (17, 109), (17, 111), (17, 113), (17, 115), (17, 117), (17, 119), (17, 121), (17, 123), (17, 125), (17, 127), (19, 53), (19, 55), (19, 57), (19, 59), (19, 61), (19, 63), (19, 83), (19, 87), (19, 89), (19, 91), (19, 93), (19, 95), (19, 97), (19, 99), (19, 101), (19, 103), (19, 105), (19, 107), (19, 109), (19, 111), (19, 113), (19, 115), (19, 117), (19, 119), (19, 121), (19, 123), (19, 125), (19, 127), (21, 53), (21, 55), (21, 57), (21, 59), (21, 61), (21, 63), (21, 83), (21, 87), (21, 89), (21, 91), (21, 93), (21, 95), (21, 97), (21, 99), (21, 101), (21, 103), (21, 105), (21, 107), (21, 109), (21, 111), (21, 113), (21, 115), (21, 117), (21, 119), (21, 121), (21, 123), (21, 125), (21, 127), (23, 53), (23, 55), (23, 57), (23, 59), (23, 61), (23, 63), (23, 83), (23, 87), (23, 89), (23, 91), (23, 93), (23, 95), (23, 97), (23, 99), (23, 101), (23, 103), (23, 105), (23, 107), (23, 109), (23, 111), (23, 113), (23, 115), (23, 117), (23, 119), (23, 121), (23, 123), (23, 125), (23, 127), (25, 53), (25, 55), (25, 57), (25, 59), (25, 61), (25, 63), (25, 83), (25, 87), (25, 89), (25, 91), (25, 93), (25, 95), (25, 97), (25, 99), (25, 101), (25, 103), (25, 105), (25, 107), (25, 109), (25, 111), (25, 113), (25, 115), (25, 117), (25, 119), (25, 121), (25, 123), (25, 125), (25, 127), (27, 53), (27, 55), (27, 57), (27, 59), (27, 61), (27, 63), (27, 83), (27, 87), (27, 89), (27, 91), (27, 93), (27, 95), (27, 97), (27, 99), (27, 101), (27, 103), (27, 105), (27, 107), (27, 109), (27, 111), (27, 113), (27, 115), (27, 117), (27, 119), (27, 121), (27, 123), (27, 125), (27, 127), (29, 53), (29, 55), (29, 57), (29, 59), (29, 61), (29, 63), (29, 83), (29, 87), (29, 89), (29, 91), (29, 93), (29, 95), (29, 97), (29, 99), (29, 101), (29, 103), (29, 105), (29, 107), (29, 109), (29, 111), (29, 113), (29, 115), (29, 117), (29, 119), (29, 121), (29, 123), (29, 125), (29, 127), (31, 53), (31, 55), (31, 57), (31, 59), (31, 61), (31, 63), (31, 83), (31, 87), (31, 89), (31, 91), (31, 93), (31, 95), (31, 97), (31, 99), (31, 101), (31, 103), (31, 105), (31, 107), (31, 109), (31, 111), (31, 113), (31, 115), (31, 117), (31, 119), (31, 121), (31, 123), (31, 125), (31, 127), (33, 53), (33, 55), (33, 57), (33, 59), (33, 61), (33, 63), (33, 83), (33, 87), (33, 89), (33, 91), (33, 93), (33, 95), (33, 97), (33, 99), (33, 101), (33, 103), (33, 105), (33, 107), (33, 109), (33, 111), (33, 113), (33, 115), (33, 117), (33, 119), (33, 121), (33, 123), (33, 125), (33, 127), (35, 53), (35, 55), (35, 57), (35, 59), (35, 61), (35, 63), (35, 83), (35, 87), (35, 89), (35, 91), (35, 93), (35, 95), (35, 97), (35, 99), (35, 101), (35, 103), (35, 105), (35, 107), (35, 109), (35, 111), (35, 113), (35, 115), (35, 117), (35, 119), (35, 121), (35, 123), (35, 125), (35, 127), (37, 53), (37, 55), (37, 57), (37, 59), (37, 61), (37, 63), (37, 83), (37, 87), (37, 89), (37, 91), (37, 93), (37, 95), (37, 97), (37, 99), (37, 101), (37, 103), (37, 105), (37, 107), (37, 109), (37, 111), (37, 113), (37, 115), (37, 117), (37, 119), (37, 121), (37, 123), (37, 125), (37, 127), (39, 53), (39, 55), (39, 57), (39, 59), (39, 61), (39, 63), (39, 83), (39, 87), (39, 89), (39, 91), (39, 93), (39, 95), (39, 97), (39, 99), (39, 101), (39, 103), (39, 105), (39, 107), (39, 109), (39, 111), (39, 113), (39, 115), (39, 117), (39, 119), (39, 121), (39, 123), (39, 125), (39, 127), (41, 53), (41, 55), (41, 57), (41, 59), (41, 61), (41, 63), (41, 83), (41, 87), (41, 89), (41, 91), (41, 93), (41, 95), (41, 97), (41, 99), (41, 101), (41, 103), (41, 105), (41, 107), (41, 109), (41, 111), (41, 113), (41, 115), (41, 117), (41, 119), (41, 121), (41, 123), (41, 125), (41, 127), (43, 53), (43, 55), (43, 57), (43, 59), (43, 61), (43, 63), (43, 83), (43, 87), (43, 89), (43, 91), (43, 93), (43, 95), (43, 97), (43, 99), (43, 101), (43, 103), (43, 105), (43, 107), (43, 109), (43, 111), (43, 113), (43, 115), (43, 117), (43, 119), (43, 121), (43, 123), (43, 125), (43, 127), (45, 53), (45, 55), (45, 57), (45, 59), (45, 61), (45, 63), (45, 83), (45, 87), (45, 89), (45, 91), (45, 93), (45, 95), (45, 97), (45, 99), (45, 101), (45, 103), (45, 105), (45, 107), (45, 109), (45, 111), (45, 113), (45, 115), (45, 117), (45, 119), (45, 121), (45, 123), (45, 125), (45, 127), (47, 53), (47, 55), (47, 57), (47, 59), (47, 61), (47, 63), (47, 83), (47, 87), (47, 89), (47, 91), (47, 93), (47, 95), (47, 97), (47, 99), (47, 101), (47, 103), (47, 105), (47, 107), (47, 109), (47, 111), (47, 113), (47, 115), (47, 117), (47, 119), (47, 121), (47, 123), (47, 125), (47, 127), (49, 53), (49, 55), (49, 57), (49, 59), (49, 61), (49, 63), (49, 83), (49, 87), (49, 89), (49, 91), (49, 93), (49, 95), (49, 97), (49, 99), (49, 101), (49, 103), (49, 105), (49, 107), (49, 109), (49, 111), (49, 113), (49, 115), (49, 117), (49, 119), (49, 121), (49, 123), (49, 125), (49, 127), (51, 53), (51, 55), (51, 57), (51, 59), (51, 61), (51, 63), (51, 83), (51, 87), (51, 89), (51, 91), (51, 93), (51, 95), (51, 97), (51, 99), (51, 101), (51, 103), (51, 105), (51, 107), (51, 109), (51, 111), (51, 113), (51, 115), (51, 117), (51, 119), (51, 121), (51, 123), (51, 125), (51, 127), (65, 53), (65, 55), (65, 57), (65, 59), (65, 61), (65, 63), (65, 83), (65, 87), (65, 89), (65, 91), (65, 93), (65, 95), (65, 97), (65, 99), (65, 101), (65, 103), (65, 105), (65, 107), (65, 109), (65, 111), (65, 113), (65, 115), (65, 117), (65, 119), (65, 121), (65, 123), (65, 125), (65, 127), (67, 53), (67, 55), (67, 57), (67, 59), (67, 61), (67, 63), (67, 83), (67, 87), (67, 89), (67, 91), (67, 93), (67, 95), (67, 97), (67, 99), (67, 101), (67, 103), (67, 105), (67, 107), (67, 109), (67, 111), (67, 113), (67, 115), (67, 117), (67, 119), (67, 121), (67, 123), (67, 125), (67, 127), (69, 53), (69, 55), (69, 57), (69, 59), (69, 61), (69, 63), (69, 83), (69, 87), (69, 89), (69, 91), (69, 93), (69, 95), (69, 97), (69, 99), (69, 101), (69, 103), (69, 105), (69, 107), (69, 109), (69, 111), (69, 113), (69, 115), (69, 117), (69, 119), (69, 121), (69, 123), (69, 125), (69, 127), (71, 53), (71, 55), (71, 57), (71, 59), (71, 61), (71, 63), (71, 83), (71, 87), (71, 89), (71, 91), (71, 93), (71, 95), (71, 97), (71, 99), (71, 101), (71, 103), (71, 105), (71, 107), (71, 109), (71, 111), (71, 113), (71, 115), (71, 117), (71, 119), (71, 121), (71, 123), (71, 125), (71, 127), (73, 53), (73, 55), (73, 57), (73, 59), (73, 61), (73, 63), (73, 83), (73, 87), (73, 89), (73, 91), (73, 93), (73, 95), (73, 97), (73, 99), (73, 101), (73, 103), (73, 105), (73, 107), (73, 109), (73, 111), (73, 113), (73, 115), (73, 117), (73, 119), (73, 121), (73, 123), (73, 125), (73, 127), (75, 53), (75, 55), (75, 57), (75, 59), (75, 61), (75, 63), (75, 83), (75, 87), (75, 89), (75, 91), (75, 93), (75, 95), (75, 97), (75, 99), (75, 101), (75, 103), (75, 105), (75, 107), (75, 109), (75, 111), (75, 113), (75, 115), (75, 117), (75, 119), (75, 121), (75, 123), (75, 125), (75, 127), (77, 53), (77, 55), (77, 57), (77, 59), (77, 61), (77, 63), (77, 83), (77, 87), (77, 89), (77, 91), (77, 93), (77, 95), (77, 97), (77, 99), (77, 101), (77, 103), (77, 105), (77, 107), (77, 109), (77, 111), (77, 113), (77, 115), (77, 117), (77, 119), (77, 121), (77, 123), (77, 125), (77, 127), (79, 53), (79, 55), (79, 57), (79, 59), (79, 61), (79, 63), (79, 83), (79, 87), (79, 89), (79, 91), (79, 93), (79, 95), (79, 97), (79, 99), (79, 101), (79, 103), (79, 105), (79, 107), (79, 109), (79, 111), (79, 113), (79, 115), (79, 117), (79, 119), (79, 121), (79, 123), (79, 125), (79, 127), (81, 53), (81, 55), (81, 57), (81, 59), (81, 61), (81, 63), (81, 83), (81, 87), (81, 89), (81, 91), (81, 93), (81, 95), (81, 97), (81, 99), (81, 101), (81, 103), (81, 105), (81, 107), (81, 109), (81, 111), (81, 113), (81, 115), (81, 117), (81, 119), (81, 121), (81, 123), (81, 125), (81, 127), (85, 53), (85, 55), (85, 57), (85, 59), (85, 61), (85, 63), (85, 83), (85, 87), (85, 89), (85, 91), (85, 93), (85, 95), (85, 97), (85, 99), (85, 101), (85, 103), (85, 105), (85, 107), (85, 109), (85, 111), (85, 113), (85, 115), (85, 117), (85, 119), (85, 121), (85, 123), (85, 125), (85, 127)]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor2 : Lower sliceDomain2 sliceRoots2 target 8 := by
  apply checked_lower (ps := slicePairs2) (by decide +kernel) (by unfold IsConst; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro k
  fin_cases k <;> decide +kernel

private def sliceDomain3 : Nat := 68056473384187692692674921486353642291

private def sliceRoots3 : List Nat := [45370982256125128461783280990902428194, 64053151420411946063694043751862251568, 67791662203704472098539999612865884928, 68055434940661376448527452500567195648, 68056473368342060193511402781527769088, 68056473384187692688985572671611731968]

private def slicePairs3 : List (Nat × Nat) := [(0, 52), (0, 53), (0, 56), (0, 57), (0, 60), (0, 61), (0, 88), (0, 89), (0, 92), (0, 93), (0, 97), (0, 100), (0, 101), (0, 105), (0, 108), (0, 109), (0, 113), (0, 116), (0, 117), (0, 120), (0, 121), (0, 124), (0, 125), (1, 52), (1, 53), (1, 56), (1, 57), (1, 60), (1, 61), (1, 88), (1, 89), (1, 92), (1, 93), (1, 97), (1, 100), (1, 101), (1, 105), (1, 108), (1, 109), (1, 113), (1, 116), (1, 117), (1, 120), (1, 121), (1, 124), (1, 125), (4, 52), (4, 53), (4, 56), (4, 57), (4, 60), (4, 61), (4, 88), (4, 89), (4, 92), (4, 93), (4, 97), (4, 100), (4, 101), (4, 105), (4, 108), (4, 109), (4, 113), (4, 116), (4, 117), (4, 120), (4, 121), (4, 124), (4, 125), (5, 52), (5, 53), (5, 56), (5, 57), (5, 60), (5, 61), (5, 88), (5, 89), (5, 92), (5, 93), (5, 97), (5, 100), (5, 101), (5, 105), (5, 108), (5, 109), (5, 113), (5, 116), (5, 117), (5, 120), (5, 121), (5, 124), (5, 125), (8, 52), (8, 53), (8, 56), (8, 57), (8, 60), (8, 61), (8, 88), (8, 89), (8, 92), (8, 93), (8, 97), (8, 100), (8, 101), (8, 105), (8, 108), (8, 109), (8, 113), (8, 116), (8, 117), (8, 120), (8, 121), (8, 124), (8, 125), (9, 52), (9, 53), (9, 56), (9, 57), (9, 60), (9, 61), (9, 88), (9, 89), (9, 92), (9, 93), (9, 97), (9, 100), (9, 101), (9, 105), (9, 108), (9, 109), (9, 113), (9, 116), (9, 117), (9, 120), (9, 121), (9, 124), (9, 125), (12, 52), (12, 53), (12, 56), (12, 57), (12, 60), (12, 61), (12, 88), (12, 89), (12, 92), (12, 93), (12, 97), (12, 100), (12, 101), (12, 105), (12, 108), (12, 109), (12, 113), (12, 116), (12, 117), (12, 120), (12, 121), (12, 124), (12, 125), (13, 52), (13, 53), (13, 56), (13, 57), (13, 60), (13, 61), (13, 88), (13, 89), (13, 92), (13, 93), (13, 97), (13, 100), (13, 101), (13, 105), (13, 108), (13, 109), (13, 113), (13, 116), (13, 117), (13, 120), (13, 121), (13, 124), (13, 125), (16, 52), (16, 53), (16, 56), (16, 57), (16, 60), (16, 61), (16, 88), (16, 89), (16, 92), (16, 93), (16, 97), (16, 100), (16, 101), (16, 105), (16, 108), (16, 109), (16, 113), (16, 116), (16, 117), (16, 120), (16, 121), (16, 124), (16, 125), (17, 52), (17, 53), (17, 56), (17, 57), (17, 60), (17, 61), (17, 88), (17, 89), (17, 92), (17, 93), (17, 97), (17, 100), (17, 101), (17, 105), (17, 108), (17, 109), (17, 113), (17, 116), (17, 117), (17, 120), (17, 121), (17, 124), (17, 125), (20, 52), (20, 53), (20, 56), (20, 57), (20, 60), (20, 61), (20, 88), (20, 89), (20, 92), (20, 93), (20, 97), (20, 100), (20, 101), (20, 105), (20, 108), (20, 109), (20, 113), (20, 116), (20, 117), (20, 120), (20, 121), (20, 124), (20, 125), (21, 52), (21, 53), (21, 56), (21, 57), (21, 60), (21, 61), (21, 88), (21, 89), (21, 92), (21, 93), (21, 97), (21, 100), (21, 101), (21, 105), (21, 108), (21, 109), (21, 113), (21, 116), (21, 117), (21, 120), (21, 121), (21, 124), (21, 125), (24, 52), (24, 53), (24, 56), (24, 57), (24, 60), (24, 61), (24, 88), (24, 89), (24, 92), (24, 93), (24, 97), (24, 100), (24, 101), (24, 105), (24, 108), (24, 109), (24, 113), (24, 116), (24, 117), (24, 120), (24, 121), (24, 124), (24, 125), (25, 52), (25, 53), (25, 56), (25, 57), (25, 60), (25, 61), (25, 88), (25, 89), (25, 92), (25, 93), (25, 97), (25, 100), (25, 101), (25, 105), (25, 108), (25, 109), (25, 113), (25, 116), (25, 117), (25, 120), (25, 121), (25, 124), (25, 125), (28, 52), (28, 53), (28, 56), (28, 57), (28, 60), (28, 61), (28, 88), (28, 89), (28, 92), (28, 93), (28, 97), (28, 100), (28, 101), (28, 105), (28, 108), (28, 109), (28, 113), (28, 116), (28, 117), (28, 120), (28, 121), (28, 124), (28, 125), (29, 52), (29, 53), (29, 56), (29, 57), (29, 60), (29, 61), (29, 88), (29, 89), (29, 92), (29, 93), (29, 97), (29, 100), (29, 101), (29, 105), (29, 108), (29, 109), (29, 113), (29, 116), (29, 117), (29, 120), (29, 121), (29, 124), (29, 125), (32, 52), (32, 53), (32, 56), (32, 57), (32, 60), (32, 61), (32, 88), (32, 89), (32, 92), (32, 93), (32, 97), (32, 100), (32, 101), (32, 105), (32, 108), (32, 109), (32, 113), (32, 116), (32, 117), (32, 120), (32, 121), (32, 124), (32, 125), (33, 52), (33, 53), (33, 56), (33, 57), (33, 60), (33, 61), (33, 88), (33, 89), (33, 92), (33, 93), (33, 97), (33, 100), (33, 101), (33, 105), (33, 108), (33, 109), (33, 113), (33, 116), (33, 117), (33, 120), (33, 121), (33, 124), (33, 125), (36, 52), (36, 53), (36, 56), (36, 57), (36, 60), (36, 61), (36, 88), (36, 89), (36, 92), (36, 93), (36, 97), (36, 100), (36, 101), (36, 105), (36, 108), (36, 109), (36, 113), (36, 116), (36, 117), (36, 120), (36, 121), (36, 124), (36, 125), (37, 52), (37, 53), (37, 56), (37, 57), (37, 60), (37, 61), (37, 88), (37, 89), (37, 92), (37, 93), (37, 97), (37, 100), (37, 101), (37, 105), (37, 108), (37, 109), (37, 113), (37, 116), (37, 117), (37, 120), (37, 121), (37, 124), (37, 125), (40, 52), (40, 53), (40, 56), (40, 57), (40, 60), (40, 61), (40, 88), (40, 89), (40, 92), (40, 93), (40, 97), (40, 100), (40, 101), (40, 105), (40, 108), (40, 109), (40, 113), (40, 116), (40, 117), (40, 120), (40, 121), (40, 124), (40, 125), (41, 52), (41, 53), (41, 56), (41, 57), (41, 60), (41, 61), (41, 88), (41, 89), (41, 92), (41, 93), (41, 97), (41, 100), (41, 101), (41, 105), (41, 108), (41, 109), (41, 113), (41, 116), (41, 117), (41, 120), (41, 121), (41, 124), (41, 125), (44, 52), (44, 53), (44, 56), (44, 57), (44, 60), (44, 61), (44, 88), (44, 89), (44, 92), (44, 93), (44, 97), (44, 100), (44, 101), (44, 105), (44, 108), (44, 109), (44, 113), (44, 116), (44, 117), (44, 120), (44, 121), (44, 124), (44, 125), (45, 52), (45, 53), (45, 56), (45, 57), (45, 60), (45, 61), (45, 88), (45, 89), (45, 92), (45, 93), (45, 97), (45, 100), (45, 101), (45, 105), (45, 108), (45, 109), (45, 113), (45, 116), (45, 117), (45, 120), (45, 121), (45, 124), (45, 125), (48, 52), (48, 53), (48, 56), (48, 57), (48, 60), (48, 61), (48, 88), (48, 89), (48, 92), (48, 93), (48, 97), (48, 100), (48, 101), (48, 105), (48, 108), (48, 109), (48, 113), (48, 116), (48, 117), (48, 120), (48, 121), (48, 124), (48, 125), (49, 52), (49, 53), (49, 56), (49, 57), (49, 60), (49, 61), (49, 88), (49, 89), (49, 92), (49, 93), (49, 97), (49, 100), (49, 101), (49, 105), (49, 108), (49, 109), (49, 113), (49, 116), (49, 117), (49, 120), (49, 121), (49, 124), (49, 125), (64, 52), (64, 53), (64, 56), (64, 57), (64, 60), (64, 61), (64, 88), (64, 89), (64, 92), (64, 93), (64, 97), (64, 100), (64, 101), (64, 105), (64, 108), (64, 109), (64, 113), (64, 116), (64, 117), (64, 120), (64, 121), (64, 124), (64, 125), (65, 52), (65, 53), (65, 56), (65, 57), (65, 60), (65, 61), (65, 88), (65, 89), (65, 92), (65, 93), (65, 97), (65, 100), (65, 101), (65, 105), (65, 108), (65, 109), (65, 113), (65, 116), (65, 117), (65, 120), (65, 121), (65, 124), (65, 125), (68, 52), (68, 53), (68, 56), (68, 57), (68, 60), (68, 61), (68, 88), (68, 89), (68, 92), (68, 93), (68, 97), (68, 100), (68, 101), (68, 105), (68, 108), (68, 109), (68, 113), (68, 116), (68, 117), (68, 120), (68, 121), (68, 124), (68, 125), (69, 52), (69, 53), (69, 56), (69, 57), (69, 60), (69, 61), (69, 88), (69, 89), (69, 92), (69, 93), (69, 97), (69, 100), (69, 101), (69, 105), (69, 108), (69, 109), (69, 113), (69, 116), (69, 117), (69, 120), (69, 121), (69, 124), (69, 125), (72, 52), (72, 53), (72, 56), (72, 57), (72, 60), (72, 61), (72, 88), (72, 89), (72, 92), (72, 93), (72, 97), (72, 100), (72, 101), (72, 105), (72, 108), (72, 109), (72, 113), (72, 116), (72, 117), (72, 120), (72, 121), (72, 124), (72, 125), (73, 52), (73, 53), (73, 56), (73, 57), (73, 60), (73, 61), (73, 88), (73, 89), (73, 92), (73, 93), (73, 97), (73, 100), (73, 101), (73, 105), (73, 108), (73, 109), (73, 113), (73, 116), (73, 117), (73, 120), (73, 121), (73, 124), (73, 125), (76, 52), (76, 53), (76, 56), (76, 57), (76, 60), (76, 61), (76, 88), (76, 89), (76, 92), (76, 93), (76, 97), (76, 100), (76, 101), (76, 105), (76, 108), (76, 109), (76, 113), (76, 116), (76, 117), (76, 120), (76, 121), (76, 124), (76, 125), (77, 52), (77, 53), (77, 56), (77, 57), (77, 60), (77, 61), (77, 88), (77, 89), (77, 92), (77, 93), (77, 97), (77, 100), (77, 101), (77, 105), (77, 108), (77, 109), (77, 113), (77, 116), (77, 117), (77, 120), (77, 121), (77, 124), (77, 125), (80, 52), (80, 53), (80, 56), (80, 57), (80, 60), (80, 61), (80, 88), (80, 89), (80, 92), (80, 93), (80, 97), (80, 100), (80, 101), (80, 105), (80, 108), (80, 109), (80, 113), (80, 116), (80, 117), (80, 120), (80, 121), (80, 124), (80, 125), (81, 52), (81, 53), (81, 56), (81, 57), (81, 60), (81, 61), (81, 88), (81, 89), (81, 92), (81, 93), (81, 97), (81, 100), (81, 101), (81, 105), (81, 108), (81, 109), (81, 113), (81, 116), (81, 117), (81, 120), (81, 121), (81, 124), (81, 125), (84, 52), (84, 53), (84, 56), (84, 57), (84, 60), (84, 61), (84, 88), (84, 89), (84, 92), (84, 93), (84, 97), (84, 100), (84, 101), (84, 105), (84, 108), (84, 109), (84, 113), (84, 116), (84, 117), (84, 120), (84, 121), (84, 124), (84, 125), (85, 52), (85, 53), (85, 56), (85, 57), (85, 60), (85, 61), (85, 88), (85, 89), (85, 92), (85, 93), (85, 97), (85, 100), (85, 101), (85, 105), (85, 108), (85, 109), (85, 113), (85, 116), (85, 117), (85, 120), (85, 121), (85, 124), (85, 125), (96, 52), (96, 53), (96, 56), (96, 57), (96, 60), (96, 61), (96, 88), (96, 89), (96, 92), (96, 93), (96, 97), (96, 100), (96, 101), (96, 105), (96, 108), (96, 109), (96, 113), (96, 116), (96, 117), (96, 120), (96, 121), (96, 124), (96, 125), (104, 52), (104, 53), (104, 56), (104, 57), (104, 60), (104, 61), (104, 88), (104, 89), (104, 92), (104, 93), (104, 97), (104, 100), (104, 101), (104, 105), (104, 108), (104, 109), (104, 113), (104, 116), (104, 117), (104, 120), (104, 121), (104, 124), (104, 125), (112, 52), (112, 53), (112, 56), (112, 57), (112, 60), (112, 61), (112, 88), (112, 89), (112, 92), (112, 93), (112, 97), (112, 100), (112, 101), (112, 105), (112, 108), (112, 109), (112, 113), (112, 116), (112, 117), (112, 120), (112, 121), (112, 124), (112, 125)]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor3 : Lower sliceDomain3 sliceRoots3 target 8 := by
  apply checked_lower (ps := slicePairs3) (by decide +kernel) (by unfold IsConst; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro k
  fin_cases k <;> decide +kernel

private def sliceDomain9 : Nat := 20016609818878733144904388672456953615

private def sliceRoots9 : List Nat := [13344406545919155429936259114971302410, 16013287855102986515923510937965562892, 19938724177560138852511764592019377920, 20016304394312169543684544853107998720, 20016609814218252998091589053390520320, 20016609818878733143819286079885803520]

private def slicePairs9 : List (Nat × Nat) := [(0, 56), (0, 57), (0, 58), (0, 59), (0, 82), (0, 83), (0, 88), (0, 89), (0, 90), (0, 91), (0, 97), (0, 98), (0, 99), (0, 105), (0, 106), (0, 107), (0, 113), (0, 114), (0, 115), (0, 120), (0, 121), (0, 122), (0, 123), (1, 56), (1, 57), (1, 58), (1, 59), (1, 82), (1, 83), (1, 88), (1, 89), (1, 90), (1, 91), (1, 97), (1, 98), (1, 99), (1, 105), (1, 106), (1, 107), (1, 113), (1, 114), (1, 115), (1, 120), (1, 121), (1, 122), (1, 123), (2, 56), (2, 57), (2, 58), (2, 59), (2, 82), (2, 83), (2, 88), (2, 89), (2, 90), (2, 91), (2, 97), (2, 98), (2, 99), (2, 105), (2, 106), (2, 107), (2, 113), (2, 114), (2, 115), (2, 120), (2, 121), (2, 122), (2, 123), (3, 56), (3, 57), (3, 58), (3, 59), (3, 82), (3, 83), (3, 88), (3, 89), (3, 90), (3, 91), (3, 97), (3, 98), (3, 99), (3, 105), (3, 106), (3, 107), (3, 113), (3, 114), (3, 115), (3, 120), (3, 121), (3, 122), (3, 123), (8, 56), (8, 57), (8, 58), (8, 59), (8, 82), (8, 83), (8, 88), (8, 89), (8, 90), (8, 91), (8, 97), (8, 98), (8, 99), (8, 105), (8, 106), (8, 107), (8, 113), (8, 114), (8, 115), (8, 120), (8, 121), (8, 122), (8, 123), (9, 56), (9, 57), (9, 58), (9, 59), (9, 82), (9, 83), (9, 88), (9, 89), (9, 90), (9, 91), (9, 97), (9, 98), (9, 99), (9, 105), (9, 106), (9, 107), (9, 113), (9, 114), (9, 115), (9, 120), (9, 121), (9, 122), (9, 123), (10, 56), (10, 57), (10, 58), (10, 59), (10, 82), (10, 83), (10, 88), (10, 89), (10, 90), (10, 91), (10, 97), (10, 98), (10, 99), (10, 105), (10, 106), (10, 107), (10, 113), (10, 114), (10, 115), (10, 120), (10, 121), (10, 122), (10, 123), (11, 56), (11, 57), (11, 58), (11, 59), (11, 82), (11, 83), (11, 88), (11, 89), (11, 90), (11, 91), (11, 97), (11, 98), (11, 99), (11, 105), (11, 106), (11, 107), (11, 113), (11, 114), (11, 115), (11, 120), (11, 121), (11, 122), (11, 123), (16, 56), (16, 57), (16, 58), (16, 59), (16, 82), (16, 83), (16, 88), (16, 89), (16, 90), (16, 91), (16, 97), (16, 98), (16, 99), (16, 105), (16, 106), (16, 107), (16, 113), (16, 114), (16, 115), (16, 120), (16, 121), (16, 122), (16, 123), (17, 56), (17, 57), (17, 58), (17, 59), (17, 82), (17, 83), (17, 88), (17, 89), (17, 90), (17, 91), (17, 97), (17, 98), (17, 99), (17, 105), (17, 106), (17, 107), (17, 113), (17, 114), (17, 115), (17, 120), (17, 121), (17, 122), (17, 123), (18, 56), (18, 57), (18, 58), (18, 59), (18, 82), (18, 83), (18, 88), (18, 89), (18, 90), (18, 91), (18, 97), (18, 98), (18, 99), (18, 105), (18, 106), (18, 107), (18, 113), (18, 114), (18, 115), (18, 120), (18, 121), (18, 122), (18, 123), (19, 56), (19, 57), (19, 58), (19, 59), (19, 82), (19, 83), (19, 88), (19, 89), (19, 90), (19, 91), (19, 97), (19, 98), (19, 99), (19, 105), (19, 106), (19, 107), (19, 113), (19, 114), (19, 115), (19, 120), (19, 121), (19, 122), (19, 123), (24, 56), (24, 57), (24, 58), (24, 59), (24, 82), (24, 83), (24, 88), (24, 89), (24, 90), (24, 91), (24, 97), (24, 98), (24, 99), (24, 105), (24, 106), (24, 107), (24, 113), (24, 114), (24, 115), (24, 120), (24, 121), (24, 122), (24, 123), (25, 56), (25, 57), (25, 58), (25, 59), (25, 82), (25, 83), (25, 88), (25, 89), (25, 90), (25, 91), (25, 97), (25, 98), (25, 99), (25, 105), (25, 106), (25, 107), (25, 113), (25, 114), (25, 115), (25, 120), (25, 121), (25, 122), (25, 123), (26, 56), (26, 57), (26, 58), (26, 59), (26, 82), (26, 83), (26, 88), (26, 89), (26, 90), (26, 91), (26, 97), (26, 98), (26, 99), (26, 105), (26, 106), (26, 107), (26, 113), (26, 114), (26, 115), (26, 120), (26, 121), (26, 122), (26, 123), (27, 56), (27, 57), (27, 58), (27, 59), (27, 82), (27, 83), (27, 88), (27, 89), (27, 90), (27, 91), (27, 97), (27, 98), (27, 99), (27, 105), (27, 106), (27, 107), (27, 113), (27, 114), (27, 115), (27, 120), (27, 121), (27, 122), (27, 123), (32, 56), (32, 57), (32, 58), (32, 59), (32, 82), (32, 83), (32, 88), (32, 89), (32, 90), (32, 91), (32, 97), (32, 98), (32, 99), (32, 105), (32, 106), (32, 107), (32, 113), (32, 114), (32, 115), (32, 120), (32, 121), (32, 122), (32, 123), (33, 56), (33, 57), (33, 58), (33, 59), (33, 82), (33, 83), (33, 88), (33, 89), (33, 90), (33, 91), (33, 97), (33, 98), (33, 99), (33, 105), (33, 106), (33, 107), (33, 113), (33, 114), (33, 115), (33, 120), (33, 121), (33, 122), (33, 123), (34, 56), (34, 57), (34, 58), (34, 59), (34, 82), (34, 83), (34, 88), (34, 89), (34, 90), (34, 91), (34, 97), (34, 98), (34, 99), (34, 105), (34, 106), (34, 107), (34, 113), (34, 114), (34, 115), (34, 120), (34, 121), (34, 122), (34, 123), (35, 56), (35, 57), (35, 58), (35, 59), (35, 82), (35, 83), (35, 88), (35, 89), (35, 90), (35, 91), (35, 97), (35, 98), (35, 99), (35, 105), (35, 106), (35, 107), (35, 113), (35, 114), (35, 115), (35, 120), (35, 121), (35, 122), (35, 123), (40, 56), (40, 57), (40, 58), (40, 59), (40, 82), (40, 83), (40, 88), (40, 89), (40, 90), (40, 91), (40, 97), (40, 98), (40, 99), (40, 105), (40, 106), (40, 107), (40, 113), (40, 114), (40, 115), (40, 120), (40, 121), (40, 122), (40, 123), (41, 56), (41, 57), (41, 58), (41, 59), (41, 82), (41, 83), (41, 88), (41, 89), (41, 90), (41, 91), (41, 97), (41, 98), (41, 99), (41, 105), (41, 106), (41, 107), (41, 113), (41, 114), (41, 115), (41, 120), (41, 121), (41, 122), (41, 123), (42, 56), (42, 57), (42, 58), (42, 59), (42, 82), (42, 83), (42, 88), (42, 89), (42, 90), (42, 91), (42, 97), (42, 98), (42, 99), (42, 105), (42, 106), (42, 107), (42, 113), (42, 114), (42, 115), (42, 120), (42, 121), (42, 122), (42, 123), (43, 56), (43, 57), (43, 58), (43, 59), (43, 82), (43, 83), (43, 88), (43, 89), (43, 90), (43, 91), (43, 97), (43, 98), (43, 99), (43, 105), (43, 106), (43, 107), (43, 113), (43, 114), (43, 115), (43, 120), (43, 121), (43, 122), (43, 123), (48, 56), (48, 57), (48, 58), (48, 59), (48, 82), (48, 83), (48, 88), (48, 89), (48, 90), (48, 91), (48, 97), (48, 98), (48, 99), (48, 105), (48, 106), (48, 107), (48, 113), (48, 114), (48, 115), (48, 120), (48, 121), (48, 122), (48, 123), (49, 56), (49, 57), (49, 58), (49, 59), (49, 82), (49, 83), (49, 88), (49, 89), (49, 90), (49, 91), (49, 97), (49, 98), (49, 99), (49, 105), (49, 106), (49, 107), (49, 113), (49, 114), (49, 115), (49, 120), (49, 121), (49, 122), (49, 123), (50, 56), (50, 57), (50, 58), (50, 59), (50, 82), (50, 83), (50, 88), (50, 89), (50, 90), (50, 91), (50, 97), (50, 98), (50, 99), (50, 105), (50, 106), (50, 107), (50, 113), (50, 114), (50, 115), (50, 120), (50, 121), (50, 122), (50, 123), (51, 56), (51, 57), (51, 58), (51, 59), (51, 82), (51, 83), (51, 88), (51, 89), (51, 90), (51, 91), (51, 97), (51, 98), (51, 99), (51, 105), (51, 106), (51, 107), (51, 113), (51, 114), (51, 115), (51, 120), (51, 121), (51, 122), (51, 123), (64, 56), (64, 57), (64, 58), (64, 59), (64, 82), (64, 83), (64, 88), (64, 89), (64, 90), (64, 91), (64, 97), (64, 98), (64, 99), (64, 105), (64, 106), (64, 107), (64, 113), (64, 114), (64, 115), (64, 120), (64, 121), (64, 122), (64, 123), (65, 56), (65, 57), (65, 58), (65, 59), (65, 82), (65, 83), (65, 88), (65, 89), (65, 90), (65, 91), (65, 97), (65, 98), (65, 99), (65, 105), (65, 106), (65, 107), (65, 113), (65, 114), (65, 115), (65, 120), (65, 121), (65, 122), (65, 123), (66, 56), (66, 57), (66, 58), (66, 59), (66, 82), (66, 83), (66, 88), (66, 89), (66, 90), (66, 91), (66, 97), (66, 98), (66, 99), (66, 105), (66, 106), (66, 107), (66, 113), (66, 114), (66, 115), (66, 120), (66, 121), (66, 122), (66, 123), (67, 56), (67, 57), (67, 58), (67, 59), (67, 82), (67, 83), (67, 88), (67, 89), (67, 90), (67, 91), (67, 97), (67, 98), (67, 99), (67, 105), (67, 106), (67, 107), (67, 113), (67, 114), (67, 115), (67, 120), (67, 121), (67, 122), (67, 123), (72, 56), (72, 57), (72, 58), (72, 59), (72, 82), (72, 83), (72, 88), (72, 89), (72, 90), (72, 91), (72, 97), (72, 98), (72, 99), (72, 105), (72, 106), (72, 107), (72, 113), (72, 114), (72, 115), (72, 120), (72, 121), (72, 122), (72, 123), (73, 56), (73, 57), (73, 58), (73, 59), (73, 82), (73, 83), (73, 88), (73, 89), (73, 90), (73, 91), (73, 97), (73, 98), (73, 99), (73, 105), (73, 106), (73, 107), (73, 113), (73, 114), (73, 115), (73, 120), (73, 121), (73, 122), (73, 123), (74, 56), (74, 57), (74, 58), (74, 59), (74, 82), (74, 83), (74, 88), (74, 89), (74, 90), (74, 91), (74, 97), (74, 98), (74, 99), (74, 105), (74, 106), (74, 107), (74, 113), (74, 114), (74, 115), (74, 120), (74, 121), (74, 122), (74, 123), (75, 56), (75, 57), (75, 58), (75, 59), (75, 82), (75, 83), (75, 88), (75, 89), (75, 90), (75, 91), (75, 97), (75, 98), (75, 99), (75, 105), (75, 106), (75, 107), (75, 113), (75, 114), (75, 115), (75, 120), (75, 121), (75, 122), (75, 123), (80, 56), (80, 57), (80, 58), (80, 59), (80, 82), (80, 83), (80, 88), (80, 89), (80, 90), (80, 91), (80, 97), (80, 98), (80, 99), (80, 105), (80, 106), (80, 107), (80, 113), (80, 114), (80, 115), (80, 120), (80, 121), (80, 122), (80, 123), (81, 56), (81, 57), (81, 58), (81, 59), (81, 82), (81, 83), (81, 88), (81, 89), (81, 90), (81, 91), (81, 97), (81, 98), (81, 99), (81, 105), (81, 106), (81, 107), (81, 113), (81, 114), (81, 115), (81, 120), (81, 121), (81, 122), (81, 123), (96, 56), (96, 57), (96, 58), (96, 59), (96, 82), (96, 83), (96, 88), (96, 89), (96, 90), (96, 91), (96, 97), (96, 98), (96, 99), (96, 105), (96, 106), (96, 107), (96, 113), (96, 114), (96, 115), (96, 120), (96, 121), (96, 122), (96, 123), (104, 56), (104, 57), (104, 58), (104, 59), (104, 82), (104, 83), (104, 88), (104, 89), (104, 90), (104, 91), (104, 97), (104, 98), (104, 99), (104, 105), (104, 106), (104, 107), (104, 113), (104, 114), (104, 115), (104, 120), (104, 121), (104, 122), (104, 123), (112, 56), (112, 57), (112, 58), (112, 59), (112, 82), (112, 83), (112, 88), (112, 89), (112, 90), (112, 91), (112, 97), (112, 98), (112, 99), (112, 105), (112, 106), (112, 107), (112, 113), (112, 114), (112, 115), (112, 120), (112, 121), (112, 122), (112, 123)]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor9 : Lower sliceDomain9 sliceRoots9 target 8 := by
  apply checked_lower (ps := slicePairs9) (by decide +kernel) (by unfold IsConst; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro k
  fin_cases k <;> decide +kernel

private def sliceDomain27 : Nat := 1324055902416102970674609367438786815

private def sliceRoots27 : List Nat := [882703934944068647116406244959191210, 1059244721932882376539687493951029452, 1246170261097508678281985287001211120, 1324035699234657129348783122579128320, 1324055902107822182753140131936337920, 1324055902416102970602832153144197120]

private def slicePairs27 : List (Nat × Nat) := [(0, 52), (0, 53), (0, 54), (0, 55), (0, 82), (0, 83), (0, 86), (0, 87), (0, 97), (0, 98), (0, 99), (0, 100), (0, 101), (0, 102), (0, 103), (0, 113), (0, 114), (0, 115), (0, 116), (0, 117), (0, 118), (0, 119), (1, 52), (1, 53), (1, 54), (1, 55), (1, 82), (1, 83), (1, 86), (1, 87), (1, 97), (1, 98), (1, 99), (1, 100), (1, 101), (1, 102), (1, 103), (1, 113), (1, 114), (1, 115), (1, 116), (1, 117), (1, 118), (1, 119), (2, 52), (2, 53), (2, 54), (2, 55), (2, 82), (2, 83), (2, 86), (2, 87), (2, 97), (2, 98), (2, 99), (2, 100), (2, 101), (2, 102), (2, 103), (2, 113), (2, 114), (2, 115), (2, 116), (2, 117), (2, 118), (2, 119), (3, 52), (3, 53), (3, 54), (3, 55), (3, 82), (3, 83), (3, 86), (3, 87), (3, 97), (3, 98), (3, 99), (3, 100), (3, 101), (3, 102), (3, 103), (3, 113), (3, 114), (3, 115), (3, 116), (3, 117), (3, 118), (3, 119), (4, 52), (4, 53), (4, 54), (4, 55), (4, 82), (4, 83), (4, 86), (4, 87), (4, 97), (4, 98), (4, 99), (4, 100), (4, 101), (4, 102), (4, 103), (4, 113), (4, 114), (4, 115), (4, 116), (4, 117), (4, 118), (4, 119), (5, 52), (5, 53), (5, 54), (5, 55), (5, 82), (5, 83), (5, 86), (5, 87), (5, 97), (5, 98), (5, 99), (5, 100), (5, 101), (5, 102), (5, 103), (5, 113), (5, 114), (5, 115), (5, 116), (5, 117), (5, 118), (5, 119), (6, 52), (6, 53), (6, 54), (6, 55), (6, 82), (6, 83), (6, 86), (6, 87), (6, 97), (6, 98), (6, 99), (6, 100), (6, 101), (6, 102), (6, 103), (6, 113), (6, 114), (6, 115), (6, 116), (6, 117), (6, 118), (6, 119), (7, 52), (7, 53), (7, 54), (7, 55), (7, 82), (7, 83), (7, 86), (7, 87), (7, 97), (7, 98), (7, 99), (7, 100), (7, 101), (7, 102), (7, 103), (7, 113), (7, 114), (7, 115), (7, 116), (7, 117), (7, 118), (7, 119), (16, 52), (16, 53), (16, 54), (16, 55), (16, 82), (16, 83), (16, 86), (16, 87), (16, 97), (16, 98), (16, 99), (16, 100), (16, 101), (16, 102), (16, 103), (16, 113), (16, 114), (16, 115), (16, 116), (16, 117), (16, 118), (16, 119), (17, 52), (17, 53), (17, 54), (17, 55), (17, 82), (17, 83), (17, 86), (17, 87), (17, 97), (17, 98), (17, 99), (17, 100), (17, 101), (17, 102), (17, 103), (17, 113), (17, 114), (17, 115), (17, 116), (17, 117), (17, 118), (17, 119), (18, 52), (18, 53), (18, 54), (18, 55), (18, 82), (18, 83), (18, 86), (18, 87), (18, 97), (18, 98), (18, 99), (18, 100), (18, 101), (18, 102), (18, 103), (18, 113), (18, 114), (18, 115), (18, 116), (18, 117), (18, 118), (18, 119), (19, 52), (19, 53), (19, 54), (19, 55), (19, 82), (19, 83), (19, 86), (19, 87), (19, 97), (19, 98), (19, 99), (19, 100), (19, 101), (19, 102), (19, 103), (19, 113), (19, 114), (19, 115), (19, 116), (19, 117), (19, 118), (19, 119), (20, 52), (20, 53), (20, 54), (20, 55), (20, 82), (20, 83), (20, 86), (20, 87), (20, 97), (20, 98), (20, 99), (20, 100), (20, 101), (20, 102), (20, 103), (20, 113), (20, 114), (20, 115), (20, 116), (20, 117), (20, 118), (20, 119), (21, 52), (21, 53), (21, 54), (21, 55), (21, 82), (21, 83), (21, 86), (21, 87), (21, 97), (21, 98), (21, 99), (21, 100), (21, 101), (21, 102), (21, 103), (21, 113), (21, 114), (21, 115), (21, 116), (21, 117), (21, 118), (21, 119), (22, 52), (22, 53), (22, 54), (22, 55), (22, 82), (22, 83), (22, 86), (22, 87), (22, 97), (22, 98), (22, 99), (22, 100), (22, 101), (22, 102), (22, 103), (22, 113), (22, 114), (22, 115), (22, 116), (22, 117), (22, 118), (22, 119), (23, 52), (23, 53), (23, 54), (23, 55), (23, 82), (23, 83), (23, 86), (23, 87), (23, 97), (23, 98), (23, 99), (23, 100), (23, 101), (23, 102), (23, 103), (23, 113), (23, 114), (23, 115), (23, 116), (23, 117), (23, 118), (23, 119), (32, 52), (32, 53), (32, 54), (32, 55), (32, 82), (32, 83), (32, 86), (32, 87), (32, 97), (32, 98), (32, 99), (32, 100), (32, 101), (32, 102), (32, 103), (32, 113), (32, 114), (32, 115), (32, 116), (32, 117), (32, 118), (32, 119), (33, 52), (33, 53), (33, 54), (33, 55), (33, 82), (33, 83), (33, 86), (33, 87), (33, 97), (33, 98), (33, 99), (33, 100), (33, 101), (33, 102), (33, 103), (33, 113), (33, 114), (33, 115), (33, 116), (33, 117), (33, 118), (33, 119), (34, 52), (34, 53), (34, 54), (34, 55), (34, 82), (34, 83), (34, 86), (34, 87), (34, 97), (34, 98), (34, 99), (34, 100), (34, 101), (34, 102), (34, 103), (34, 113), (34, 114), (34, 115), (34, 116), (34, 117), (34, 118), (34, 119), (35, 52), (35, 53), (35, 54), (35, 55), (35, 82), (35, 83), (35, 86), (35, 87), (35, 97), (35, 98), (35, 99), (35, 100), (35, 101), (35, 102), (35, 103), (35, 113), (35, 114), (35, 115), (35, 116), (35, 117), (35, 118), (35, 119), (36, 52), (36, 53), (36, 54), (36, 55), (36, 82), (36, 83), (36, 86), (36, 87), (36, 97), (36, 98), (36, 99), (36, 100), (36, 101), (36, 102), (36, 103), (36, 113), (36, 114), (36, 115), (36, 116), (36, 117), (36, 118), (36, 119), (37, 52), (37, 53), (37, 54), (37, 55), (37, 82), (37, 83), (37, 86), (37, 87), (37, 97), (37, 98), (37, 99), (37, 100), (37, 101), (37, 102), (37, 103), (37, 113), (37, 114), (37, 115), (37, 116), (37, 117), (37, 118), (37, 119), (38, 52), (38, 53), (38, 54), (38, 55), (38, 82), (38, 83), (38, 86), (38, 87), (38, 97), (38, 98), (38, 99), (38, 100), (38, 101), (38, 102), (38, 103), (38, 113), (38, 114), (38, 115), (38, 116), (38, 117), (38, 118), (38, 119), (39, 52), (39, 53), (39, 54), (39, 55), (39, 82), (39, 83), (39, 86), (39, 87), (39, 97), (39, 98), (39, 99), (39, 100), (39, 101), (39, 102), (39, 103), (39, 113), (39, 114), (39, 115), (39, 116), (39, 117), (39, 118), (39, 119), (48, 52), (48, 53), (48, 54), (48, 55), (48, 82), (48, 83), (48, 86), (48, 87), (48, 97), (48, 98), (48, 99), (48, 100), (48, 101), (48, 102), (48, 103), (48, 113), (48, 114), (48, 115), (48, 116), (48, 117), (48, 118), (48, 119), (49, 52), (49, 53), (49, 54), (49, 55), (49, 82), (49, 83), (49, 86), (49, 87), (49, 97), (49, 98), (49, 99), (49, 100), (49, 101), (49, 102), (49, 103), (49, 113), (49, 114), (49, 115), (49, 116), (49, 117), (49, 118), (49, 119), (50, 52), (50, 53), (50, 54), (50, 55), (50, 82), (50, 83), (50, 86), (50, 87), (50, 97), (50, 98), (50, 99), (50, 100), (50, 101), (50, 102), (50, 103), (50, 113), (50, 114), (50, 115), (50, 116), (50, 117), (50, 118), (50, 119), (51, 52), (51, 53), (51, 54), (51, 55), (51, 82), (51, 83), (51, 86), (51, 87), (51, 97), (51, 98), (51, 99), (51, 100), (51, 101), (51, 102), (51, 103), (51, 113), (51, 114), (51, 115), (51, 116), (51, 117), (51, 118), (51, 119), (64, 52), (64, 53), (64, 54), (64, 55), (64, 82), (64, 83), (64, 86), (64, 87), (64, 97), (64, 98), (64, 99), (64, 100), (64, 101), (64, 102), (64, 103), (64, 113), (64, 114), (64, 115), (64, 116), (64, 117), (64, 118), (64, 119), (65, 52), (65, 53), (65, 54), (65, 55), (65, 82), (65, 83), (65, 86), (65, 87), (65, 97), (65, 98), (65, 99), (65, 100), (65, 101), (65, 102), (65, 103), (65, 113), (65, 114), (65, 115), (65, 116), (65, 117), (65, 118), (65, 119), (66, 52), (66, 53), (66, 54), (66, 55), (66, 82), (66, 83), (66, 86), (66, 87), (66, 97), (66, 98), (66, 99), (66, 100), (66, 101), (66, 102), (66, 103), (66, 113), (66, 114), (66, 115), (66, 116), (66, 117), (66, 118), (66, 119), (67, 52), (67, 53), (67, 54), (67, 55), (67, 82), (67, 83), (67, 86), (67, 87), (67, 97), (67, 98), (67, 99), (67, 100), (67, 101), (67, 102), (67, 103), (67, 113), (67, 114), (67, 115), (67, 116), (67, 117), (67, 118), (67, 119), (68, 52), (68, 53), (68, 54), (68, 55), (68, 82), (68, 83), (68, 86), (68, 87), (68, 97), (68, 98), (68, 99), (68, 100), (68, 101), (68, 102), (68, 103), (68, 113), (68, 114), (68, 115), (68, 116), (68, 117), (68, 118), (68, 119), (69, 52), (69, 53), (69, 54), (69, 55), (69, 82), (69, 83), (69, 86), (69, 87), (69, 97), (69, 98), (69, 99), (69, 100), (69, 101), (69, 102), (69, 103), (69, 113), (69, 114), (69, 115), (69, 116), (69, 117), (69, 118), (69, 119), (70, 52), (70, 53), (70, 54), (70, 55), (70, 82), (70, 83), (70, 86), (70, 87), (70, 97), (70, 98), (70, 99), (70, 100), (70, 101), (70, 102), (70, 103), (70, 113), (70, 114), (70, 115), (70, 116), (70, 117), (70, 118), (70, 119), (71, 52), (71, 53), (71, 54), (71, 55), (71, 82), (71, 83), (71, 86), (71, 87), (71, 97), (71, 98), (71, 99), (71, 100), (71, 101), (71, 102), (71, 103), (71, 113), (71, 114), (71, 115), (71, 116), (71, 117), (71, 118), (71, 119), (80, 52), (80, 53), (80, 54), (80, 55), (80, 82), (80, 83), (80, 86), (80, 87), (80, 97), (80, 98), (80, 99), (80, 100), (80, 101), (80, 102), (80, 103), (80, 113), (80, 114), (80, 115), (80, 116), (80, 117), (80, 118), (80, 119), (81, 52), (81, 53), (81, 54), (81, 55), (81, 82), (81, 83), (81, 86), (81, 87), (81, 97), (81, 98), (81, 99), (81, 100), (81, 101), (81, 102), (81, 103), (81, 113), (81, 114), (81, 115), (81, 116), (81, 117), (81, 118), (81, 119), (84, 52), (84, 53), (84, 54), (84, 55), (84, 82), (84, 83), (84, 86), (84, 87), (84, 97), (84, 98), (84, 99), (84, 100), (84, 101), (84, 102), (84, 103), (84, 113), (84, 114), (84, 115), (84, 116), (84, 117), (84, 118), (84, 119), (85, 52), (85, 53), (85, 54), (85, 55), (85, 82), (85, 83), (85, 86), (85, 87), (85, 97), (85, 98), (85, 99), (85, 100), (85, 101), (85, 102), (85, 103), (85, 113), (85, 114), (85, 115), (85, 116), (85, 117), (85, 118), (85, 119), (96, 52), (96, 53), (96, 54), (96, 55), (96, 82), (96, 83), (96, 86), (96, 87), (96, 97), (96, 98), (96, 99), (96, 100), (96, 101), (96, 102), (96, 103), (96, 113), (96, 114), (96, 115), (96, 116), (96, 117), (96, 118), (96, 119), (112, 52), (112, 53), (112, 54), (112, 55), (112, 82), (112, 83), (112, 86), (112, 87), (112, 97), (112, 98), (112, 99), (112, 100), (112, 101), (112, 102), (112, 103), (112, 113), (112, 114), (112, 115), (112, 116), (112, 117), (112, 118), (112, 119)]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor27 : Lower sliceDomain27 sliceRoots27 target 8 := by
  apply checked_lower (ps := slicePairs27) (by decide +kernel) (by unfold IsConst; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro k
  fin_cases k <;> decide +kernel

private def sliceDomain5 : Nat := 45370982256125128461783280990902428194

private def sliceRoots5 : List Nat := [42702100946941297375796029167908167712, 45194441469136314732359999741910589952, 45370289960440917632351635000378130432, 45370982245561373462340935187685179392, 45370982256125128459323715114407821312]

private def slicePairs5 : List (Nat × Nat) := [(1, 53), (1, 57), (1, 61), (1, 89), (1, 93), (1, 97), (1, 101), (1, 105), (1, 109), (1, 113), (1, 117), (1, 121), (1, 125), (5, 53), (5, 57), (5, 61), (5, 89), (5, 93), (5, 97), (5, 101), (5, 105), (5, 109), (5, 113), (5, 117), (5, 121), (5, 125), (9, 53), (9, 57), (9, 61), (9, 89), (9, 93), (9, 97), (9, 101), (9, 105), (9, 109), (9, 113), (9, 117), (9, 121), (9, 125), (13, 53), (13, 57), (13, 61), (13, 89), (13, 93), (13, 97), (13, 101), (13, 105), (13, 109), (13, 113), (13, 117), (13, 121), (13, 125), (17, 53), (17, 57), (17, 61), (17, 89), (17, 93), (17, 97), (17, 101), (17, 105), (17, 109), (17, 113), (17, 117), (17, 121), (17, 125), (21, 53), (21, 57), (21, 61), (21, 89), (21, 93), (21, 97), (21, 101), (21, 105), (21, 109), (21, 113), (21, 117), (21, 121), (21, 125), (25, 53), (25, 57), (25, 61), (25, 89), (25, 93), (25, 97), (25, 101), (25, 105), (25, 109), (25, 113), (25, 117), (25, 121), (25, 125), (29, 53), (29, 57), (29, 61), (29, 89), (29, 93), (29, 97), (29, 101), (29, 105), (29, 109), (29, 113), (29, 117), (29, 121), (29, 125), (33, 53), (33, 57), (33, 61), (33, 89), (33, 93), (33, 97), (33, 101), (33, 105), (33, 109), (33, 113), (33, 117), (33, 121), (33, 125), (37, 53), (37, 57), (37, 61), (37, 89), (37, 93), (37, 97), (37, 101), (37, 105), (37, 109), (37, 113), (37, 117), (37, 121), (37, 125), (41, 53), (41, 57), (41, 61), (41, 89), (41, 93), (41, 97), (41, 101), (41, 105), (41, 109), (41, 113), (41, 117), (41, 121), (41, 125), (45, 53), (45, 57), (45, 61), (45, 89), (45, 93), (45, 97), (45, 101), (45, 105), (45, 109), (45, 113), (45, 117), (45, 121), (45, 125), (49, 53), (49, 57), (49, 61), (49, 89), (49, 93), (49, 97), (49, 101), (49, 105), (49, 109), (49, 113), (49, 117), (49, 121), (49, 125), (65, 53), (65, 57), (65, 61), (65, 89), (65, 93), (65, 97), (65, 101), (65, 105), (65, 109), (65, 113), (65, 117), (65, 121), (65, 125), (69, 53), (69, 57), (69, 61), (69, 89), (69, 93), (69, 97), (69, 101), (69, 105), (69, 109), (69, 113), (69, 117), (69, 121), (69, 125), (73, 53), (73, 57), (73, 61), (73, 89), (73, 93), (73, 97), (73, 101), (73, 105), (73, 109), (73, 113), (73, 117), (73, 121), (73, 125), (77, 53), (77, 57), (77, 61), (77, 89), (77, 93), (77, 97), (77, 101), (77, 105), (77, 109), (77, 113), (77, 117), (77, 121), (77, 125), (81, 53), (81, 57), (81, 61), (81, 89), (81, 93), (81, 97), (81, 101), (81, 105), (81, 109), (81, 113), (81, 117), (81, 121), (81, 125), (85, 53), (85, 57), (85, 61), (85, 89), (85, 93), (85, 97), (85, 101), (85, 105), (85, 109), (85, 113), (85, 117), (85, 121), (85, 125)]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor5 : Lower sliceDomain5 sliceRoots5 target 7 := by
  apply checked_lower (ps := slicePairs5) (by decide +kernel) (by unfold IsConst; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro k
  fin_cases k <;> decide +kernel

private def sliceDomain11 : Nat := 13344406545919155429936259114971302410

private def sliceRoots11 : List Nat := [10675525236735324343949007291977041928, 13292482785040092568341176394679585280, 13344202929541446362456363235405332480, 13344406542812168665394392702260346880, 13344406545919155429212857386590535680]

private def slicePairs11 : List (Nat × Nat) := [(1, 57), (1, 59), (1, 83), (1, 89), (1, 91), (1, 97), (1, 99), (1, 105), (1, 107), (1, 113), (1, 115), (1, 121), (1, 123), (3, 57), (3, 59), (3, 83), (3, 89), (3, 91), (3, 97), (3, 99), (3, 105), (3, 107), (3, 113), (3, 115), (3, 121), (3, 123), (9, 57), (9, 59), (9, 83), (9, 89), (9, 91), (9, 97), (9, 99), (9, 105), (9, 107), (9, 113), (9, 115), (9, 121), (9, 123), (11, 57), (11, 59), (11, 83), (11, 89), (11, 91), (11, 97), (11, 99), (11, 105), (11, 107), (11, 113), (11, 115), (11, 121), (11, 123), (17, 57), (17, 59), (17, 83), (17, 89), (17, 91), (17, 97), (17, 99), (17, 105), (17, 107), (17, 113), (17, 115), (17, 121), (17, 123), (19, 57), (19, 59), (19, 83), (19, 89), (19, 91), (19, 97), (19, 99), (19, 105), (19, 107), (19, 113), (19, 115), (19, 121), (19, 123), (25, 57), (25, 59), (25, 83), (25, 89), (25, 91), (25, 97), (25, 99), (25, 105), (25, 107), (25, 113), (25, 115), (25, 121), (25, 123), (27, 57), (27, 59), (27, 83), (27, 89), (27, 91), (27, 97), (27, 99), (27, 105), (27, 107), (27, 113), (27, 115), (27, 121), (27, 123), (33, 57), (33, 59), (33, 83), (33, 89), (33, 91), (33, 97), (33, 99), (33, 105), (33, 107), (33, 113), (33, 115), (33, 121), (33, 123), (35, 57), (35, 59), (35, 83), (35, 89), (35, 91), (35, 97), (35, 99), (35, 105), (35, 107), (35, 113), (35, 115), (35, 121), (35, 123), (41, 57), (41, 59), (41, 83), (41, 89), (41, 91), (41, 97), (41, 99), (41, 105), (41, 107), (41, 113), (41, 115), (41, 121), (41, 123), (43, 57), (43, 59), (43, 83), (43, 89), (43, 91), (43, 97), (43, 99), (43, 105), (43, 107), (43, 113), (43, 115), (43, 121), (43, 123), (49, 57), (49, 59), (49, 83), (49, 89), (49, 91), (49, 97), (49, 99), (49, 105), (49, 107), (49, 113), (49, 115), (49, 121), (49, 123), (51, 57), (51, 59), (51, 83), (51, 89), (51, 91), (51, 97), (51, 99), (51, 105), (51, 107), (51, 113), (51, 115), (51, 121), (51, 123), (65, 57), (65, 59), (65, 83), (65, 89), (65, 91), (65, 97), (65, 99), (65, 105), (65, 107), (65, 113), (65, 115), (65, 121), (65, 123), (67, 57), (67, 59), (67, 83), (67, 89), (67, 91), (67, 97), (67, 99), (67, 105), (67, 107), (67, 113), (67, 115), (67, 121), (67, 123), (73, 57), (73, 59), (73, 83), (73, 89), (73, 91), (73, 97), (73, 99), (73, 105), (73, 107), (73, 113), (73, 115), (73, 121), (73, 123), (75, 57), (75, 59), (75, 83), (75, 89), (75, 91), (75, 97), (75, 99), (75, 105), (75, 107), (75, 113), (75, 115), (75, 121), (75, 123), (81, 57), (81, 59), (81, 83), (81, 89), (81, 91), (81, 97), (81, 99), (81, 105), (81, 107), (81, 113), (81, 115), (81, 121), (81, 123)]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor11 : Lower sliceDomain11 sliceRoots11 target 7 := by
  apply checked_lower (ps := slicePairs11) (by decide +kernel) (by unfold IsConst; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro k
  fin_cases k <;> decide +kernel

private def sliceDomain58 : Nat := 22597220734568157366179999870955294976

private def sliceRoots58 : List Nat := [21267972456064148109345882231487336448, 22596875933604815007552565292017123328, 22597220729306831918986924918380167168, 22597220734568157364955002080327630848]

private def slicePairs58 : List (Nat × Nat) := [(8, 56), (8, 60), (8, 88), (8, 92), (8, 108), (8, 120), (8, 124), (12, 56), (12, 60), (12, 88), (12, 92), (12, 108), (12, 120), (12, 124), (24, 56), (24, 60), (24, 88), (24, 92), (24, 108), (24, 120), (24, 124), (28, 56), (28, 60), (28, 88), (28, 92), (28, 108), (28, 120), (28, 124), (40, 56), (40, 60), (40, 88), (40, 92), (40, 108), (40, 120), (40, 124), (44, 56), (44, 60), (44, 88), (44, 92), (44, 108), (44, 120), (44, 124), (72, 56), (72, 60), (72, 88), (72, 92), (72, 108), (72, 120), (72, 124), (76, 56), (76, 60), (76, 88), (76, 92), (76, 108), (76, 120), (76, 124), (104, 56), (104, 60), (104, 88), (104, 92), (104, 108), (104, 120), (104, 124)]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor58 : Lower sliceDomain58 sliceRoots58 target 5 := by
  apply checked_lower (ps := slicePairs58) (by decide +kernel) (by unfold IsConst; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro k
  fin_cases k <;> decide +kernel

private def sliceDomain55 : Nat := 112986103672840786830899999354776474880

private def sliceRoots55 : List Nat := [90388882938272629464719999483821179904, 106339862280320740546729411157436682240, 112984379668024075037762826460085616640, 112986103646534159594934624591900835840, 112986103672840786824775010401638154240]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor55 : Lower sliceDomain55 sliceRoots55 target 6 := by
  exact lower_slice (dSub := sliceDomain58) (rootsSub := sliceRoots58) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(90388882938272629464719999483821179904, 104, 106)] (by decide +kernel) (by decide +kernel) sliceFloor58

private def sliceDomain54 : Nat := 338958311018522360492699998064329424640

private def sliceRoots54 : List Nat := [225972207345681573661799998709552949760, 271166648814817888394159998451463539712, 319019586840962221640188233472310046720, 338953139004072225113288479380256849920, 338958310939602478784803873775702507520, 338958311018522360474325031204914462720]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor54 : Lower sliceDomain54 sliceRoots54 target 7 := by
  exact lower_slice (dSub := sliceDomain55) (rootsSub := sliceRoots55) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(225972207345681573661799998709552949760, 104, 105)] (by decide +kernel) (by decide +kernel) sliceFloor55

private def sliceDomain167 : Nat := 45370289960440917632351635000378130432

private def sliceRoots167 : List Nat := [42701449374532628359860362353297063936, 45193751867209630015105130584034246656, 45370289949877323820559005271222910976, 45370289960440917629892106653307764736]

private def slicePairs167 : List (Nat × Nat) := [(17, 53), (17, 57), (17, 61), (17, 89), (17, 93), (17, 113), (17, 117), (17, 121), (17, 125), (21, 53), (21, 57), (21, 61), (21, 89), (21, 93), (21, 113), (21, 117), (21, 121), (21, 125), (25, 53), (25, 57), (25, 61), (25, 89), (25, 93), (25, 113), (25, 117), (25, 121), (25, 125), (29, 53), (29, 57), (29, 61), (29, 89), (29, 93), (29, 113), (29, 117), (29, 121), (29, 125), (49, 53), (49, 57), (49, 61), (49, 89), (49, 93), (49, 113), (49, 117), (49, 121), (49, 125), (81, 53), (81, 57), (81, 61), (81, 89), (81, 93), (81, 113), (81, 117), (81, 121), (81, 125), (85, 53), (85, 57), (85, 61), (85, 89), (85, 93), (85, 113), (85, 117), (85, 121), (85, 125)]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor167 : Lower sliceDomain167 sliceRoots167 target 5 := by
  apply checked_lower (ps := slicePairs167) (by decide +kernel) (by unfold IsConst; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro k
  fin_cases k <;> decide +kernel

private def sliceDomain164 : Nat := 226851449802204588161758175001890652160

private def sliceRoots164 : List Nat := [181481159841763670529406540001512521728, 213507246872663141799301811766485319680, 225968759336048150075525652920171233280, 226851449749386619102795026356114554880, 226851449802204588149460533266538823680]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor164 : Lower sliceDomain164 sliceRoots164 target 6 := by
  exact lower_slice (dSub := sliceDomain167) (rootsSub := sliceRoots167) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(181481159841763670529406540001512521728, 81, 83)] (by decide +kernel) (by decide +kernel) sliceFloor167

private def sliceDomain162 : Nat := 340277174703306882242637262502835978240

private def sliceRoots162 : List Nat := [226851449802204588161758175001890652160, 272221739762645505794109810002268782592, 320260870308994712698952717649727979520, 338953139004072225113288479380256849920, 340277174624079928654192539534171832320, 340277174703306882224190799899808235520]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor162 : Lower sliceDomain162 sliceRoots162 target 7 := by
  exact lower_slice (dSub := sliceDomain164) (rootsSub := sliceRoots164) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(226851449802204588161758175001890652160, 112, 113)] (by decide +kernel) (by decide +kernel) sliceFloor164

private def sliceDomain22 : Nat := 21351050473470648687898014583954083856

private def sliceRoots22 : List Nat := [21267972456064148109345882231487336448, 21350724687266314179930181176648531968, 21351050468499469864631028323616555008, 21351050473470648686740571818544857088]

private def slicePairs22 : List (Nat × Nat) := [(4, 52), (4, 60), (4, 92), (4, 100), (4, 108), (4, 116), (4, 124), (12, 52), (12, 60), (12, 92), (12, 100), (12, 108), (12, 116), (12, 124), (20, 52), (20, 60), (20, 92), (20, 100), (20, 108), (20, 116), (20, 124), (28, 52), (28, 60), (28, 92), (28, 100), (28, 108), (28, 116), (28, 124), (36, 52), (36, 60), (36, 92), (36, 100), (36, 108), (36, 116), (36, 124), (44, 52), (44, 60), (44, 92), (44, 100), (44, 108), (44, 116), (44, 124), (68, 52), (68, 60), (68, 92), (68, 100), (68, 108), (68, 116), (68, 124), (76, 52), (76, 60), (76, 92), (76, 100), (76, 108), (76, 116), (76, 124), (84, 52), (84, 60), (84, 92), (84, 100), (84, 108), (84, 116), (84, 124)]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor22 : Lower sliceDomain22 sliceRoots22 target 5 := by
  apply checked_lower (ps := slicePairs22) (by decide +kernel) (by unfold IsConst; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro k
  fin_cases k <;> decide +kernel

private def sliceDomain4 : Nat := 22685491128062564230891640495451214097

private def sliceRoots4 : List Nat := [21351050473470648687898014583954083856, 22597220734568157366179999870955294976, 22685144980220458816175817500189065216, 22685491122780686731170467593842589696, 22685491128062564229661857557203910656]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor4 : Lower sliceDomain4 sliceRoots4 target 6 := by
  exact lower_slice (dSub := sliceDomain22) (rootsSub := sliceRoots22) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(21351050473470648687898014583954083856, 48, 52)] (by decide +kernel) (by decide +kernel) sliceFloor22

private def sliceDomain16 : Nat := 5337762618367662171974503645988520964

private def sliceRoots16 : List Nat := [5316993114016037027336470557871834112, 5337681171816578544982545294162132992, 5337762617124867466157757080904138752, 5337762618367662171685142954636214272]

private def slicePairs16 : List (Nat × Nat) := [(2, 58), (2, 82), (2, 90), (2, 98), (2, 106), (2, 114), (2, 122), (10, 58), (10, 82), (10, 90), (10, 98), (10, 106), (10, 114), (10, 122), (18, 58), (18, 82), (18, 90), (18, 98), (18, 106), (18, 114), (18, 122), (26, 58), (26, 82), (26, 90), (26, 98), (26, 106), (26, 114), (26, 122), (34, 58), (34, 82), (34, 90), (34, 98), (34, 106), (34, 114), (34, 122), (42, 58), (42, 82), (42, 90), (42, 98), (42, 106), (42, 114), (42, 122), (50, 58), (50, 82), (50, 90), (50, 98), (50, 106), (50, 114), (50, 122), (66, 58), (66, 82), (66, 90), (66, 98), (66, 106), (66, 114), (66, 122), (74, 58), (74, 82), (74, 90), (74, 98), (74, 106), (74, 114), (74, 122)]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor16 : Lower sliceDomain16 sliceRoots16 target 5 := by
  apply checked_lower (ps := slicePairs16) (by decide +kernel) (by unfold IsConst; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro k
  fin_cases k <;> decide +kernel

private def sliceDomain7 : Nat := 90741964512250256923566561981804856388

private def sliceRoots7 : List Nat := [85404201893882594751592058335816335424, 90388882938272629464719999483821179904, 90740579920881835264703270000756260864, 90741964491122746924681870375370358784, 90741964512250256918647430228815642624]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor7 : Lower sliceDomain7 sliceRoots7 target 6 := by
  exact lower_slice (dSub := sliceDomain16) (rootsSub := sliceRoots16) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(85404201893882594751592058335816335424, 50, 54)] (by decide +kernel) (by decide +kernel) sliceFloor16

private def sliceDomain10 : Nat := 6672203272959577714968129557485651205

private def sliceRoots10 : List Nat := [5337762618367662171974503645988520964, 6646241392520046284170588197339792640, 6672101464770723181228181617702666240, 6672203271406084332697196351130173440, 6672203272959577714606428693295267840]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor10 : Lower sliceDomain10 sliceRoots10 target 6 := by
  exact lower_slice (dSub := sliceDomain16) (rootsSub := sliceRoots16) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(5337762618367662171974503645988520964, 80, 82)] (by decide +kernel) (by decide +kernel) sliceFloor16

private def sliceDomain19 : Nat := 106755252367353243439490072919770419280

private def sliceRoots19 : List Nat := [85404201893882594751592058335816335424, 106339862280320740546729411157436682240, 106753623436331570899650905883242659840, 106755252342497349323155141618082775040, 106755252367353243433702859092724285440]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor19 : Lower sliceDomain19 sliceRoots19 target 6 := by
  exact lower_slice (dSub := sliceDomain22) (rootsSub := sliceRoots22) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(85404201893882594751592058335816335424, 84, 86)] (by decide +kernel) (by decide +kernel) sliceFloor22

private def sliceDomain17 : Nat := 10675525236735324343949007291977041928

private def sliceRoots17 : List Nat := [10633986228032074054672941115743668224, 10675362343633157089965090588324265984, 10675525234249734932315514161808277504, 10675525236735324343370285909272428544]

private def slicePairs17 : List (Nat × Nat) := [(3, 59), (3, 83), (3, 91), (3, 99), (3, 107), (3, 115), (3, 123), (11, 59), (11, 83), (11, 91), (11, 99), (11, 107), (11, 115), (11, 123), (19, 59), (19, 83), (19, 91), (19, 99), (19, 107), (19, 115), (19, 123), (27, 59), (27, 83), (27, 91), (27, 99), (27, 107), (27, 115), (27, 123), (35, 59), (35, 83), (35, 91), (35, 99), (35, 107), (35, 115), (35, 123), (43, 59), (43, 83), (43, 91), (43, 99), (43, 107), (43, 115), (43, 123), (51, 59), (51, 83), (51, 91), (51, 99), (51, 107), (51, 115), (51, 123), (67, 59), (67, 83), (67, 91), (67, 99), (67, 107), (67, 115), (67, 123), (75, 59), (75, 83), (75, 91), (75, 99), (75, 107), (75, 115), (75, 123)]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor17 : Lower sliceDomain17 sliceRoots17 target 5 := by
  apply checked_lower (ps := slicePairs17) (by decide +kernel) (by unfold IsConst; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro k
  fin_cases k <;> decide +kernel

private def sliceDomain8 : Nat := 181483929024500513847133123963609712776

private def sliceRoots8 : List Nat := [170808403787765189503184116671632670848, 180777765876545258929439998967642359808, 181481159841763670529406540001512521728, 181483928982245493849363740750740717568, 181483929024500513837294860457631285248]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor8 : Lower sliceDomain8 sliceRoots8 target 6 := by
  exact lower_slice (dSub := sliceDomain17) (rootsSub := sliceRoots17) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(170808403787765189503184116671632670848, 51, 55)] (by decide +kernel) (by decide +kernel) sliceFloor17

private def sliceDomain23 : Nat := 42702100946941297375796029167908167712

private def sliceRoots23 : List Nat := [42535944912128296218691764462974672896, 42701449374532628359860362353297063936, 42702100936998939729262056647233110016, 42702100946941297373481143637089714176]

private def slicePairs23 : List (Nat × Nat) := [(5, 53), (5, 61), (5, 93), (5, 101), (5, 109), (5, 117), (5, 125), (13, 53), (13, 61), (13, 93), (13, 101), (13, 109), (13, 117), (13, 125), (21, 53), (21, 61), (21, 93), (21, 101), (21, 109), (21, 117), (21, 125), (29, 53), (29, 61), (29, 93), (29, 101), (29, 109), (29, 117), (29, 125), (37, 53), (37, 61), (37, 93), (37, 101), (37, 109), (37, 117), (37, 125), (45, 53), (45, 61), (45, 93), (45, 101), (45, 109), (45, 117), (45, 125), (69, 53), (69, 61), (69, 93), (69, 101), (69, 109), (69, 117), (69, 125), (77, 53), (77, 61), (77, 93), (77, 101), (77, 109), (77, 117), (77, 125), (85, 53), (85, 61), (85, 93), (85, 101), (85, 109), (85, 117), (85, 125)]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor23 : Lower sliceDomain23 sliceRoots23 target 5 := by
  apply checked_lower (ps := slicePairs23) (by decide +kernel) (by unfold IsConst; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro k
  fin_cases k <;> decide +kernel

private def sliceDomain20 : Nat := 213510504734706486878980145839540838560

private def sliceRoots20 : List Nat := [170808403787765189503184116671632670848, 212679724560641481093458822314873364480, 213507246872663141799301811766485319680, 213510504684994698646310283236165550080, 213510504734706486867405718185448570880]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor20 : Lower sliceDomain20 sliceRoots20 target 6 := by
  exact lower_slice (dSub := sliceDomain23) (rootsSub := sliceRoots23) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(170808403787765189503184116671632670848, 85, 87)] (by decide +kernel) (by decide +kernel) sliceFloor23

private def sliceDomain35 : Nat := 706163147955254917693124995967352968

private def sliceRoots35 : List Nat := [664624139252004628417058819733979264, 706152372925150468986017665375535104, 706163147790838497468341403699380224, 706163147955254917654843815010238464]

private def slicePairs35 : List (Nat × Nat) := [(3, 55), (3, 83), (3, 87), (3, 99), (3, 103), (3, 115), (3, 119), (7, 55), (7, 83), (7, 87), (7, 99), (7, 103), (7, 115), (7, 119), (19, 55), (19, 83), (19, 87), (19, 99), (19, 103), (19, 115), (19, 119), (23, 55), (23, 83), (23, 87), (23, 99), (23, 103), (23, 115), (23, 119), (35, 55), (35, 83), (35, 87), (35, 99), (35, 103), (35, 115), (35, 119), (39, 55), (39, 83), (39, 87), (39, 99), (39, 103), (39, 115), (39, 119), (51, 55), (51, 83), (51, 87), (51, 99), (51, 103), (51, 115), (51, 119), (67, 55), (67, 83), (67, 87), (67, 99), (67, 103), (67, 115), (67, 119), (71, 55), (71, 83), (71, 87), (71, 99), (71, 103), (71, 115), (71, 119)]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor35 : Lower sliceDomain35 sliceRoots35 target 5 := by
  apply checked_lower (ps := slicePairs35) (by decide +kernel) (by unfold IsConst; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro k
  fin_cases k <;> decide +kernel

private def sliceDomain29 : Nat := 882703934944068647116406244959191210

private def sliceRoots29 : List Nat := [706163147955254917693124995967352968, 830780174065005785521323524667474080, 882690466156438086232522081719418880, 882703934738548121835426754624225280, 882703934944068647068554768762798080]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor29 : Lower sliceDomain29 sliceRoots29 target 6 := by
  exact lower_slice (dSub := sliceDomain35) (rootsSub := sliceRoots35) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(706163147955254917693124995967352968, 81, 83)] (by decide +kernel) (by decide +kernel) sliceFloor35

private def sliceDomain14 : Nat := 2668881309183831085987251822994260482

private def sliceRoots14 : List Nat := [2658496557008018513668235278935917056, 2668840585908289272491272647081066496, 2668881308562433733078878540452069376, 2668881309183831085842571477318107136]

private def slicePairs14 : List (Nat × Nat) := [(1, 57), (1, 89), (1, 97), (1, 105), (1, 113), (1, 121), (9, 57), (9, 89), (9, 97), (9, 105), (9, 113), (9, 121), (17, 57), (17, 89), (17, 97), (17, 105), (17, 113), (17, 121), (25, 57), (25, 89), (25, 97), (25, 105), (25, 113), (25, 121), (33, 57), (33, 89), (33, 97), (33, 105), (33, 113), (33, 121), (41, 57), (41, 89), (41, 97), (41, 105), (41, 113), (41, 121), (49, 57), (49, 89), (49, 97), (49, 105), (49, 113), (49, 121), (65, 57), (65, 89), (65, 97), (65, 105), (65, 113), (65, 121), (73, 57), (73, 89), (73, 97), (73, 105), (73, 113), (73, 121), (81, 57), (81, 89), (81, 97), (81, 105), (81, 113), (81, 121)]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor14 : Lower sliceDomain14 sliceRoots14 target 5 := by
  apply checked_lower (ps := slicePairs14) (by decide +kernel) (by unfold IsConst; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro k
  fin_cases k <;> decide +kernel

private def sliceDomain12 : Nat := 4003321963775746628980877734491390723

private def sliceRoots12 : List Nat := [2668881309183831085987251822994260482, 3987744835512027770502352918403875584, 4003260878862433908736908970621599744, 4003321962843650599618317810678104064, 4003321963775746628763857215977160704]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor12 : Lower sliceDomain12 sliceRoots12 target 6 := by
  exact lower_slice (dSub := sliceDomain14) (rootsSub := sliceRoots14) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(2668881309183831085987251822994260482, 96, 97)] (by decide +kernel) (by decide +kernel) sliceFloor14

private def sliceDomain57 : Nat := 67791662203704472098539999612865884928

private def sliceRoots57 : List Nat := [45194441469136314732359999741910589952, 63803917368192444328037646694462009344, 67790627800814445022657695876051369984, 67791662187920495756960774755140501504, 67791662203704472094865006240982892544]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor57 : Lower sliceDomain57 sliceRoots57 target 6 := by
  exact lower_slice (dSub := sliceDomain58) (rootsSub := sliceRoots58) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(45194441469136314732359999741910589952, 104, 105)] (by decide +kernel) (by decide +kernel) sliceFloor58

private def sliceDomain165 : Nat := 68055434940661376448527452500567195648

private def sliceRoots165 : List Nat := [45370289960440917632351635000378130432, 64052174061798942539790543529945595904, 67790627800814445022657695876051369984, 68055434924815985730838507906834366464, 68055434940661376444838159979961647104]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor165 : Lower sliceDomain165 sliceRoots165 target 6 := by
  exact lower_slice (dSub := sliceDomain167) (rootsSub := sliceRoots167) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(45370289960440917632351635000378130432, 112, 113)] (by decide +kernel) (by decide +kernel) sliceFloor167

private def sliceDomain64 : Nat := 6646241392520046284170588197339792640

private def sliceRoots64 : List Nat := [5316993114016037027336470557871834112, 6646139980472004413986048615299153920, 6646241390972597623231448505405931520, 6646241392520046283810294729508126720]

private def slicePairs64 : List (Nat × Nat) := [(8, 56), (8, 58), (8, 88), (8, 90), (8, 106), (8, 120), (8, 122), (10, 56), (10, 58), (10, 88), (10, 90), (10, 106), (10, 120), (10, 122), (24, 56), (24, 58), (24, 88), (24, 90), (24, 106), (24, 120), (24, 122), (26, 56), (26, 58), (26, 88), (26, 90), (26, 106), (26, 120), (26, 122), (40, 56), (40, 58), (40, 88), (40, 90), (40, 106), (40, 120), (40, 122), (42, 56), (42, 58), (42, 88), (42, 90), (42, 106), (42, 120), (42, 122), (72, 56), (72, 58), (72, 88), (72, 90), (72, 106), (72, 120), (72, 122), (74, 56), (74, 58), (74, 88), (74, 90), (74, 106), (74, 120), (74, 122), (104, 56), (104, 58), (104, 88), (104, 90), (104, 106), (104, 120), (104, 122)]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor64 : Lower sliceDomain64 sliceRoots64 target 5 := by
  apply checked_lower (ps := slicePairs64) (by decide +kernel) (by unfold IsConst; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro k
  fin_cases k <;> decide +kernel

private def sliceDomain63 : Nat := 19938724177560138852511764592019377920

private def sliceRoots63 : List Nat := [13292482785040092568341176394679585280, 15950979342048111082009411673615502336, 19938419941416013241958145845897461760, 19938724172917792869694345516217794560, 19938724177560138851430884188524380160]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor63 : Lower sliceDomain63 sliceRoots63 target 6 := by
  exact lower_slice (dSub := sliceDomain64) (rootsSub := sliceRoots64) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(13292482785040092568341176394679585280, 104, 105)] (by decide +kernel) (by decide +kernel) sliceFloor64

private def sliceDomain173 : Nat := 13344202929541446362456363235405332480

private def sliceRoots173 : List Nat := [10675362343633157089965090588324265984, 13292279960944008827972097230598307840, 13344202926434507006046766256242032640, 13344202929541446361732972545090519040]

private def slicePairs173 : List (Nat × Nat) := [(17, 57), (17, 59), (17, 83), (17, 89), (17, 91), (17, 113), (17, 115), (17, 121), (17, 123), (19, 57), (19, 59), (19, 83), (19, 89), (19, 91), (19, 113), (19, 115), (19, 121), (19, 123), (25, 57), (25, 59), (25, 83), (25, 89), (25, 91), (25, 113), (25, 115), (25, 121), (25, 123), (27, 57), (27, 59), (27, 83), (27, 89), (27, 91), (27, 113), (27, 115), (27, 121), (27, 123), (49, 57), (49, 59), (49, 83), (49, 89), (49, 91), (49, 113), (49, 115), (49, 121), (49, 123), (51, 57), (51, 59), (51, 83), (51, 89), (51, 91), (51, 113), (51, 115), (51, 121), (51, 123), (81, 57), (81, 59), (81, 83), (81, 89), (81, 91), (81, 113), (81, 115), (81, 121), (81, 123)]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor173 : Lower sliceDomain173 sliceRoots173 target 5 := by
  apply checked_lower (ps := slicePairs173) (by decide +kernel) (by unfold IsConst; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro k
  fin_cases k <;> decide +kernel

private def sliceDomain171 : Nat := 20016304394312169543684544853107998720

private def sliceRoots171 : List Nat := [13344202929541446362456363235405332480, 16013043515449735634947635882486398976, 19938419941416013241958145845897461760, 20016304389651760509070149384363048960, 20016304394312169542599458817635778560]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor171 : Lower sliceDomain171 sliceRoots171 target 6 := by
  exact lower_slice (dSub := sliceDomain173) (rootsSub := sliceRoots173) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(13344202929541446362456363235405332480, 112, 113)] (by decide +kernel) (by decide +kernel) sliceFloor173

private def sliceDomain490 : Nat := 22685491122780686731170467593842589696

private def sliceRoots490 : List Nat := [21351050468499469864631028323616555008, 22597220729306831918986924918380167168, 22685144974938661910279502635611455488, 22685491122780686729940684655881617408]

private def slicePairs490 : List (Nat × Nat) := [(32, 52), (32, 56), (32, 60), (32, 100), (32, 108), (32, 116), (32, 120), (32, 124), (36, 52), (36, 56), (36, 60), (36, 100), (36, 108), (36, 116), (36, 120), (36, 124), (40, 52), (40, 56), (40, 60), (40, 100), (40, 108), (40, 116), (40, 120), (40, 124), (44, 52), (44, 56), (44, 60), (44, 100), (44, 108), (44, 116), (44, 120), (44, 124), (48, 52), (48, 56), (48, 60), (48, 100), (48, 108), (48, 116), (48, 120), (48, 124), (96, 52), (96, 56), (96, 60), (96, 100), (96, 108), (96, 116), (96, 120), (96, 124), (104, 52), (104, 56), (104, 60), (104, 100), (104, 108), (104, 116), (104, 120), (104, 124), (112, 52), (112, 56), (112, 60), (112, 100), (112, 108), (112, 116), (112, 120), (112, 124)]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor490 : Lower sliceDomain490 sliceRoots490 target 4 := by
  apply checked_lower (ps := slicePairs490) (by decide +kernel) (by unfold IsConst; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro k
  fin_cases k <;> decide +kernel

private def sliceDomain487 : Nat := 113427455613903433655852337969212948480

private def sliceRoots487 : List Nat := [90741964491122746924681870375370358784, 106755252342497349323155141618082775040, 112986103646534159594934624591900835840, 113425724874693309551397513178057277440, 113427455613903433649703423279408087040]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor487 : Lower sliceDomain487 sliceRoots487 target 5 := by
  exact lower_slice (dSub := sliceDomain490) (rootsSub := sliceRoots490) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(90741964491122746924681870375370358784, 96, 98)] (by decide +kernel) (by decide +kernel) sliceFloor490

private def sliceDomain486 : Nat := 340282366841710300967557013907638845440

private def sliceRoots486 : List Nat := [226854911227806867311704675938425896960, 272225893473368240774045611126111076352, 320265757027492047969465424854248325120, 338958310939602478784803873775702507520, 340277174624079928654192539534171832320, 340282366841710300949110269838224261120]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor486 : Lower sliceDomain486 sliceRoots486 target 6 := by
  exact lower_slice (dSub := sliceDomain487) (rootsSub := sliceRoots487) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(226854911227806867311704675938425896960, 96, 97)] (by decide +kernel) (by decide +kernel) sliceFloor487

private def sliceDomain1468 : Nat := 6672203272959577714606428693295267840

private def sliceRoots1468 : List Nat := [5337762618367662171685142954636214272, 6646241392520046283810294729508126720, 6672101464770723180866486272545259520, 6672203271406084332335495487024005120]

private def slicePairs1468 : List (Nat × Nat) := [(64, 82), (64, 88), (64, 90), (64, 98), (64, 106), (64, 114), (64, 120), (64, 122), (66, 82), (66, 88), (66, 90), (66, 98), (66, 106), (66, 114), (66, 120), (66, 122), (72, 82), (72, 88), (72, 90), (72, 98), (72, 106), (72, 114), (72, 120), (72, 122), (74, 82), (74, 88), (74, 90), (74, 98), (74, 106), (74, 114), (74, 120), (74, 122), (80, 82), (80, 88), (80, 90), (80, 98), (80, 106), (80, 114), (80, 120), (80, 122), (96, 82), (96, 88), (96, 90), (96, 98), (96, 106), (96, 114), (96, 120), (96, 122), (104, 82), (104, 88), (104, 90), (104, 98), (104, 106), (104, 114), (104, 120), (104, 122), (112, 82), (112, 88), (112, 90), (112, 98), (112, 106), (112, 114), (112, 120), (112, 122)]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor1468 : Lower sliceDomain1468 sliceRoots1468 target 4 := by
  apply checked_lower (ps := slicePairs1468) (by decide +kernel) (by unfold IsConst; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro k
  fin_cases k <;> decide +kernel

private def sliceDomain1459 : Nat := 113427455640312821148309287786019553280

private def sliceRoots1459 : List Nat := [90741964512250256918647430228815642624, 106755252367353243433702859092724285440, 112986103672840786824775010401638154240, 113425724901102294074730266633269411840, 113427455613903433649703423279408087040]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor1459 : Lower sliceDomain1459 sliceRoots1459 target 5 := by
  exact lower_slice (dSub := sliceDomain1468) (rootsSub := sliceRoots1468) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(106755252367353243433702859092724285440, 96, 100)] (by decide +kernel) (by decide +kernel) sliceFloor1468

private def sliceDomain1458 : Nat := 340282366920938463444927863358058659840

private def sliceRoots1458 : List Nat := [226854911280625642296618575572039106560, 272225893536750770755942290686446927872, 320265757102059730301108577278172856320, 338958311018522360474325031204914462720, 340277174703306882224190799899808235520, 340282366841710300949110269838224261120]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor1458 : Lower sliceDomain1458 sliceRoots1458 target 6 := by
  exact lower_slice (dSub := sliceDomain1459) (rootsSub := sliceRoots1459) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(226854911280625642296618575572039106560, 96, 97)] (by decide +kernel) (by decide +kernel) sliceFloor1459

private def sliceDomain75 : Nat := 63803917368192444328037646694462009344

private def sliceRoots75 : List Nat := [42535944912128296218691764462974672896, 63802943812531242374266066706871877632, 63803917353336937183021905651896942592, 63803917368192444324578829403278016512]

private def slicePairs75 : List (Nat × Nat) := [(12, 60), (12, 61), (12, 92), (12, 93), (12, 108), (12, 109), (12, 124), (12, 125), (13, 60), (13, 61), (13, 92), (13, 93), (13, 108), (13, 109), (13, 124), (13, 125), (28, 60), (28, 61), (28, 92), (28, 93), (28, 108), (28, 109), (28, 124), (28, 125), (29, 60), (29, 61), (29, 92), (29, 93), (29, 108), (29, 109), (29, 124), (29, 125), (44, 60), (44, 61), (44, 92), (44, 93), (44, 108), (44, 109), (44, 124), (44, 125), (45, 60), (45, 61), (45, 92), (45, 93), (45, 108), (45, 109), (45, 124), (45, 125), (76, 60), (76, 61), (76, 92), (76, 93), (76, 108), (76, 109), (76, 124), (76, 125), (77, 60), (77, 61), (77, 92), (77, 93), (77, 108), (77, 109), (77, 124), (77, 125)]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor75 : Lower sliceDomain75 sliceRoots75 target 4 := by
  apply checked_lower (ps := slicePairs75) (by decide +kernel) (by unfold IsConst; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro k
  fin_cases k <;> decide +kernel

private def sliceDomain21 : Nat := 64053151420411946063694043751862251568

private def sliceRoots21 : List Nat := [42702100946941297375796029167908167712, 63803917368192444328037646694462009344, 64052174061798942539790543529945595904, 64053151405498409593893084970849665024, 64053151420411946060221715455634571264]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor21 : Lower sliceDomain21 sliceRoots21 target 5 := by
  exact lower_slice (dSub := sliceDomain75) (rootsSub := sliceRoots75) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(63803917368192444328037646694462009344, 84, 92)] (by decide +kernel) (by decide +kernel) sliceFloor75

private def sliceDomain516 : Nat := 264811180421564436550628026387267584

private def sliceRoots516 : List Nat := [176540786947709624367085350924845056, 249234052161472410871179318952722432, 264807139785276209069410536602468352, 264811180421564436536272583531692032]

private def slicePairs516 : List (Nat × Nat) := [(32, 52), (32, 53), (32, 97), (32, 100), (32, 101), (32, 113), (32, 116), (32, 117), (33, 52), (33, 53), (33, 97), (33, 100), (33, 101), (33, 113), (33, 116), (33, 117), (36, 52), (36, 53), (36, 97), (36, 100), (36, 101), (36, 113), (36, 116), (36, 117), (37, 52), (37, 53), (37, 97), (37, 100), (37, 101), (37, 113), (37, 116), (37, 117), (48, 52), (48, 53), (48, 97), (48, 100), (48, 101), (48, 113), (48, 116), (48, 117), (49, 52), (49, 53), (49, 97), (49, 100), (49, 101), (49, 113), (49, 116), (49, 117), (96, 52), (96, 53), (96, 97), (96, 100), (96, 101), (96, 113), (96, 116), (96, 117), (112, 52), (112, 53), (112, 97), (112, 100), (112, 101), (112, 113), (112, 116), (112, 117)]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor516 : Lower sliceDomain516 sliceRoots516 target 4 := by
  apply checked_lower (ps := slicePairs516) (by decide +kernel) (by unfold IsConst; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro k
  fin_cases k <;> decide +kernel

private def sliceDomain30 : Nat := 264811180483220594134921873487757363

private def sliceRoots30 : List Nat := [176540786988813729423281248991838242, 249234052219501735656397057400242224, 264807139846931425869756624515825664, 264811180421564436550628026387267584, 264811180483220594120566430628839424]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor30 : Lower sliceDomain30 sliceRoots30 target 5 := by
  exact lower_slice (dSub := sliceDomain516) (rootsSub := sliceRoots516) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(264811180421564436550628026387267584, 20, 52)] (by decide +kernel) (by decide +kernel) sliceFloor516

private def sliceDomain489 : Nat := 68056473368342060193511402781527769088

private def sliceRoots489 : List Nat := [45370982245561373462340935187685179392, 64053151405498409593893084970849665024, 67791662187920495756960774755140501504, 68055434924815985730838507906834366464, 68056473368342060189822053967644852224]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor489 : Lower sliceDomain489 sliceRoots489 target 5 := by
  exact lower_slice (dSub := sliceDomain490) (rootsSub := sliceRoots490) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(45370982245561373462340935187685179392, 96, 97)] (by decide +kernel) (by decide +kernel) sliceFloor490

private def sliceDomain69 : Nat := 15950979342048111082009411673615502336

private def sliceRoots69 : List Nat := [10633986228032074054672941115743668224, 15950735953132810593566516676717969408, 15950979338334234295755476412974235648, 15950979342048111081144707350819504128]

private def slicePairs69 : List (Nat × Nat) := [(10, 58), (10, 59), (10, 90), (10, 91), (10, 106), (10, 107), (10, 122), (10, 123), (11, 58), (11, 59), (11, 90), (11, 91), (11, 106), (11, 107), (11, 122), (11, 123), (26, 58), (26, 59), (26, 90), (26, 91), (26, 106), (26, 107), (26, 122), (26, 123), (27, 58), (27, 59), (27, 90), (27, 91), (27, 106), (27, 107), (27, 122), (27, 123), (42, 58), (42, 59), (42, 90), (42, 91), (42, 106), (42, 107), (42, 122), (42, 123), (43, 58), (43, 59), (43, 90), (43, 91), (43, 106), (43, 107), (43, 122), (43, 123), (74, 58), (74, 59), (74, 90), (74, 91), (74, 106), (74, 107), (74, 122), (74, 123), (75, 58), (75, 59), (75, 90), (75, 91), (75, 106), (75, 107), (75, 122), (75, 123)]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor69 : Lower sliceDomain69 sliceRoots69 target 4 := by
  apply checked_lower (ps := slicePairs69) (by decide +kernel) (by unfold IsConst; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro k
  fin_cases k <;> decide +kernel

private def sliceDomain15 : Nat := 16013287855102986515923510937965562892

private def sliceRoots15 : List Nat := [10675525236735324343949007291977041928, 15950979342048111082009411673615502336, 16013043515449735634947635882486398976, 16013287851374602398473271242712416256, 16013287855102986515055428863908642816]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor15 : Lower sliceDomain15 sliceRoots15 target 5 := by
  exact lower_slice (dSub := sliceDomain69) (rootsSub := sliceRoots69) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(15950979342048111082009411673615502336, 50, 58)] (by decide +kernel) (by decide +kernel) sliceFloor69

private def sliceDomain51 : Nat := 996936208878006942625588229600968896

private def sliceRoots51 : List Nat := [664624139252004628417058819733979264, 996920997070800662097907292294873088, 996936208645889643484717275810889728, 996936208878006942571544209426219008]

private def slicePairs51 : List (Nat × Nat) := [(6, 54), (6, 55), (6, 86), (6, 87), (6, 102), (6, 103), (6, 118), (6, 119), (7, 54), (7, 55), (7, 86), (7, 87), (7, 102), (7, 103), (7, 118), (7, 119), (22, 54), (22, 55), (22, 86), (22, 87), (22, 102), (22, 103), (22, 118), (22, 119), (23, 54), (23, 55), (23, 86), (23, 87), (23, 102), (23, 103), (23, 118), (23, 119), (38, 54), (38, 55), (38, 86), (38, 87), (38, 102), (38, 103), (38, 118), (38, 119), (39, 54), (39, 55), (39, 86), (39, 87), (39, 102), (39, 103), (39, 118), (39, 119), (70, 54), (70, 55), (70, 86), (70, 87), (70, 102), (70, 103), (70, 118), (70, 119), (71, 54), (71, 55), (71, 86), (71, 87), (71, 102), (71, 103), (71, 118), (71, 119)]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor51 : Lower sliceDomain51 sliceRoots51 target 4 := by
  apply checked_lower (ps := slicePairs51) (by decide +kernel) (by unfold IsConst; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro k
  fin_cases k <;> decide +kernel

private def sliceDomain33 : Nat := 1059244721932882376539687493951029452

private def sliceRoots33 : List Nat := [706163147955254917693124995967352968, 996936208878006942625588229600968896, 1059228559387725703479026498063302656, 1059244721686257746202512105549070336, 1059244721932882376482265722515357696]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor33 : Lower sliceDomain33 sliceRoots33 target 5 := by
  exact lower_slice (dSub := sliceDomain51) (rootsSub := sliceRoots51) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(996936208878006942625588229600968896, 50, 54)] (by decide +kernel) (by decide +kernel) sliceFloor51

private def sliceDomain1494 : Nat := 77885641318594292388401891361423360

private def sliceRoots1494 : List Nat := [51923760879062861592267927574282240, 62308513054875433910721513089138688, 77884452896156301722176882558894080, 77885641300460128393021348097556480]

private def slicePairs1494 : List (Nat × Nat) := [(64, 82), (64, 83), (64, 97), (64, 98), (64, 99), (64, 113), (64, 114), (64, 115), (65, 82), (65, 83), (65, 97), (65, 98), (65, 99), (65, 113), (65, 114), (65, 115), (66, 82), (66, 83), (66, 97), (66, 98), (66, 99), (66, 113), (66, 114), (66, 115), (67, 82), (67, 83), (67, 97), (67, 98), (67, 99), (67, 113), (67, 114), (67, 115), (80, 82), (80, 83), (80, 97), (80, 98), (80, 99), (80, 113), (80, 114), (80, 115), (81, 82), (81, 83), (81, 97), (81, 98), (81, 99), (81, 113), (81, 114), (81, 115), (96, 82), (96, 83), (96, 97), (96, 98), (96, 99), (96, 113), (96, 114), (96, 115), (112, 82), (112, 83), (112, 97), (112, 98), (112, 99), (112, 113), (112, 114), (112, 115)]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor1494 : Lower sliceDomain1494 sliceRoots1494 target 4 := by
  apply checked_lower (ps := slicePairs1494) (by decide +kernel) (by unfold IsConst; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro k
  fin_cases k <;> decide +kernel

private def sliceDomain36 : Nat := 77885641318594292392624080437575695

private def sliceRoots36 : List Nat := [51923760879062861595082720291717130, 62308513054875433914099264350060556, 77884452896156301726399007210536960, 77885641300460128397243537172725760, 77885641318594292388401891361423360]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor36 : Lower sliceDomain36 sliceRoots36 target 5 := by
  exact lower_slice (dSub := sliceDomain1494) (rootsSub := sliceRoots1494) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(77885641318594292388401891361423360, 18, 82)] (by decide +kernel) (by decide +kernel) sliceFloor1494

private def sliceDomain1467 : Nat := 20016609818878733143819286079885803520

private def sliceRoots1467 : List Nat := [13344406545919155429212857386590535680, 16013287855102986515055428863908642816, 19938724177560138851430884188524380160, 20016304394312169542599458817635778560, 20016609814218252997006486461072015360]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor1467 : Lower sliceDomain1467 sliceRoots1467 target 5 := by
  exact lower_slice (dSub := sliceDomain1468) (rootsSub := sliceRoots1468) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(13344406545919155429212857386590535680, 96, 97)] (by decide +kernel) (by decide +kernel) sliceFloor1468

private def sliceDomain45 : Nat := 1246170261097508678281985287001211120

private def sliceRoots45 : List Nat := [830780174065005785521323524667474080, 996936208878006942625588229600968896, 1246151246338500827622384115368591360, 1246170260807362054355896594763612160, 1246170261097508678214430261782773760]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor45 : Lower sliceDomain45 sliceRoots45 target 5 := by
  exact lower_slice (dSub := sliceDomain51) (rootsSub := sliceRoots51) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(996936208878006942625588229600968896, 84, 86)] (by decide +kernel) (by decide +kernel) sliceFloor51

private def sliceDomain191 : Nat := 882690466156438086232522081719418880

private def sliceRoots191 : List Nat := [706152372925150468986017665375535104, 830767497559000551748256076912394240, 882690465950920696898035122008227840, 882690466156438086184671335667466240]

private def slicePairs191 : List (Nat × Nat) := [(17, 53), (17, 55), (17, 83), (17, 87), (17, 113), (17, 115), (17, 117), (17, 119), (19, 53), (19, 55), (19, 83), (19, 87), (19, 113), (19, 115), (19, 117), (19, 119), (21, 53), (21, 55), (21, 83), (21, 87), (21, 113), (21, 115), (21, 117), (21, 119), (23, 53), (23, 55), (23, 83), (23, 87), (23, 113), (23, 115), (23, 117), (23, 119), (49, 53), (49, 55), (49, 83), (49, 87), (49, 113), (49, 115), (49, 117), (49, 119), (51, 53), (51, 55), (51, 83), (51, 87), (51, 113), (51, 115), (51, 117), (51, 119), (81, 53), (81, 55), (81, 83), (81, 87), (81, 113), (81, 115), (81, 117), (81, 119), (85, 53), (85, 55), (85, 83), (85, 87), (85, 113), (85, 115), (85, 117), (85, 119)]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor191 : Lower sliceDomain191 sliceRoots191 target 4 := by
  apply checked_lower (ps := slicePairs191) (by decide +kernel) (by unfold IsConst; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro k
  fin_cases k <;> decide +kernel

private def sliceDomain189 : Nat := 1324035699234657129348783122579128320

private def sliceRoots189 : List Nat := [882690466156438086232522081719418880, 1059228559387725703479026498063302656, 1246151246338500827622384115368591360, 1324035698926381045347052683012341760, 1324035699234657129277007003501199360]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor189 : Lower sliceDomain189 sliceRoots189 target 5 := by
  exact lower_slice (dSub := sliceDomain191) (rootsSub := sliceRoots191) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(882690466156438086232522081719418880, 112, 113)] (by decide +kernel) (by decide +kernel) sliceFloor191

private def sliceDomain514 : Nat := 441351967369274060917713377312112640

private def sliceRoots514 : List Nat := [353081573895419248734170701849690112, 415390086935787351451965531587870720, 441345232975460348449017561004113920, 441351967369274060893787639219486720]

private def slicePairs514 : List (Nat × Nat) := [(32, 52), (32, 54), (32, 98), (32, 100), (32, 102), (32, 114), (32, 116), (32, 118), (34, 52), (34, 54), (34, 98), (34, 100), (34, 102), (34, 114), (34, 116), (34, 118), (36, 52), (36, 54), (36, 98), (36, 100), (36, 102), (36, 114), (36, 116), (36, 118), (38, 52), (38, 54), (38, 98), (38, 100), (38, 102), (38, 114), (38, 116), (38, 118), (48, 52), (48, 54), (48, 98), (48, 100), (48, 102), (48, 114), (48, 116), (48, 118), (50, 52), (50, 54), (50, 98), (50, 100), (50, 102), (50, 114), (50, 116), (50, 118), (96, 52), (96, 54), (96, 98), (96, 100), (96, 102), (96, 114), (96, 116), (96, 118), (112, 52), (112, 54), (112, 98), (112, 100), (112, 102), (112, 114), (112, 116), (112, 118)]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor514 : Lower sliceDomain514 sliceRoots514 target 4 := by
  apply checked_lower (ps := slicePairs514) (by decide +kernel) (by unfold IsConst; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro k
  fin_cases k <;> decide +kernel

private def sliceDomain513 : Nat := 1324055902107822182753140131936337920

private def sliceRoots513 : List Nat := [882703934738548121835426754624225280, 1059244721686257746202512105549070336, 1246170260807362054355896594763612160, 1324035698926381045347052683012341760, 1324055902107822182681362917658460160]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor513 : Lower sliceDomain513 sliceRoots513 target 5 := by
  exact lower_slice (dSub := sliceDomain514) (rootsSub := sliceRoots514) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(882703934738548121835426754624225280, 96, 97)] (by decide +kernel) (by decide +kernel) sliceFloor514

private def sliceDomain1486 : Nat := 441351967472034323534277384381399040

private def sliceRoots1486 : List Nat := [353081573977627458827421907505119232, 415390087032502892738143420594257920, 441345233078219043092335667833733120, 441351967369274060893787639219486720]

private def slicePairs1486 : List (Nat × Nat) := [(64, 82), (64, 86), (64, 98), (64, 100), (64, 102), (64, 114), (64, 116), (64, 118), (66, 82), (66, 86), (66, 98), (66, 100), (66, 102), (66, 114), (66, 116), (66, 118), (68, 82), (68, 86), (68, 98), (68, 100), (68, 102), (68, 114), (68, 116), (68, 118), (70, 82), (70, 86), (70, 98), (70, 100), (70, 102), (70, 114), (70, 116), (70, 118), (80, 82), (80, 86), (80, 98), (80, 100), (80, 102), (80, 114), (80, 116), (80, 118), (84, 82), (84, 86), (84, 98), (84, 100), (84, 102), (84, 114), (84, 116), (84, 118), (96, 82), (96, 86), (96, 98), (96, 100), (96, 102), (96, 114), (96, 116), (96, 118), (112, 82), (112, 86), (112, 98), (112, 100), (112, 102), (112, 114), (112, 116), (112, 118)]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor1486 : Lower sliceDomain1486 sliceRoots1486 target 4 := by
  apply checked_lower (ps := slicePairs1486) (by decide +kernel) (by unfold IsConst; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro k
  fin_cases k <;> decide +kernel

private def sliceDomain1485 : Nat := 1324055902416102970602832153144197120

private def sliceRoots1485 : List Nat := [882703934944068647068554768762798080, 1059244721932882376482265722515357696, 1246170261097508678214430261782773760, 1324035699234657129277007003501199360, 1324055902107822182681362917658460160]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor1485 : Lower sliceDomain1485 sliceRoots1485 target 5 := by
  exact lower_slice (dSub := sliceDomain1486) (rootsSub := sliceRoots1486) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(882703934944068647068554768762798080, 96, 97)] (by decide +kernel) (by decide +kernel) sliceFloor1486

private def cutData : Array (Nat × List Nat × Nat) := #[(sliceDomain1, sliceRoots1, 9),
  (sliceDomain2, sliceRoots2, 8),
  (sliceDomain3, sliceRoots3, 8),
  (sliceDomain9, sliceRoots9, 8),
  (sliceDomain27, sliceRoots27, 8),
  (sliceDomain5, sliceRoots5, 7),
  (sliceDomain11, sliceRoots11, 7),
  (sliceDomain54, sliceRoots54, 7),
  (sliceDomain162, sliceRoots162, 7),
  (sliceDomain4, sliceRoots4, 6),
  (sliceDomain7, sliceRoots7, 6),
  (sliceDomain10, sliceRoots10, 6),
  (sliceDomain19, sliceRoots19, 6),
  (sliceDomain55, sliceRoots55, 6),
  (sliceDomain8, sliceRoots8, 6),
  (sliceDomain20, sliceRoots20, 6),
  (sliceDomain29, sliceRoots29, 6),
  (sliceDomain164, sliceRoots164, 6),
  (sliceDomain12, sliceRoots12, 6),
  (sliceDomain57, sliceRoots57, 6),
  (sliceDomain165, sliceRoots165, 6),
  (sliceDomain63, sliceRoots63, 6),
  (sliceDomain171, sliceRoots171, 6),
  (sliceDomain486, sliceRoots486, 6),
  (sliceDomain1458, sliceRoots1458, 6),
  (sliceDomain487, sliceRoots487, 5),
  (sliceDomain1459, sliceRoots1459, 5),
  (sliceDomain21, sliceRoots21, 5),
  (sliceDomain30, sliceRoots30, 5),
  (sliceDomain489, sliceRoots489, 5),
  (sliceDomain15, sliceRoots15, 5),
  (sliceDomain33, sliceRoots33, 5),
  (sliceDomain36, sliceRoots36, 5),
  (sliceDomain1467, sliceRoots1467, 5),
  (sliceDomain45, sliceRoots45, 5),
  (sliceDomain189, sliceRoots189, 5),
  (sliceDomain513, sliceRoots513, 5),
  (sliceDomain1485, sliceRoots1485, 5)]

private theorem cutData_ok (i : Fin cutData.size) :
    let p := cutData[i]
    p.1 &&& mask256 = p.1 ∧ p.1 &&& domain = p.1 ∧ isConstB p.1 target = false ∧
      Lower p.1 p.2.1 target p.2.2 := by
  fin_cases i
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor1⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor2⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor3⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor9⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor27⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor5⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor11⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor54⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor162⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor4⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor7⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor10⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor19⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor55⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor8⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor20⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor29⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor164⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor12⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor57⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor165⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor63⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor171⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor486⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor1458⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor487⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor1459⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor21⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor30⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor489⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor15⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor33⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor36⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor1467⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor45⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor189⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor513⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor1485⟩

private def hintData (i : Nat) : Nat :=
  if i < 128 then
    if i < 64 then
      if i < 32 then
        if i < 16 then
          if i < 8 then
            if i < 4 then
              if i < 2 then
                if i < 1 then
                  0x2f2288798000000000cec7104bc000024e2c0bc900001c8b00000137e60000000000000000000000041825916464160000047484eac002d748fd40000345d9ffee076d0952e
                else
                  0x1077000000f6a80db35e99c096a00001bd7e162fc000000d680920105b8ada200001dd9a0000207de5bd5c00002588800000000000000000000008616c000000000a61e059906364
              else
                if i < 3 then
                  0x4e3bc3f922d834d5e23aad0933409760334329a9811470d6dc25b00f61a11fb19a64d0732860416600244cabe652780443100898990f2196ce32d350d0032f5934433fc00d21d40c
                else
                  0x2ae4c8efd00f9428ee3bf1c45f31315800002f9912c4c84bac0350871cc041b043d4a3fb3c410da0e0000000000bda8f3851f8f00d76043b02e41186200d9d231cc341523da8a602
            else
              if i < 6 then
                if i < 5 then
                  0x23bfc0131289f62126342d83e8b0000000006d21c17131e8bcf3d20000009230000000000000000000000000000000000004b1f0000032d1c0000000000000024e400000fb0ce56b
                else
                  0xd4300a3c019c607600dda895d80000027b03ade88b4ca645000000175006f0f6a300a240b401f230054600fd946c535758163c87db8000023c9c03bc32c3c04ae0191536d4
              else
                if i < 7 then
                  0x7ee9e1efa00539312d3c75028ab026cdd21f354443ba30a5c83df00200c57c01df04126c0999192ee05f0422394c8e82811547043a17865048ab300002153100000be8c0d3e80000
                else
                  0xda80067e4e9b0000000000000000000000000cc801c54e49c6f193ba504e146bf1e355a00000f57e022d8000000001a08c0df00096804ef912f50238c6f5117fe09ab9367d42314
          else
            if i < 12 then
              if i < 10 then
                if i < 9 then
                  0x137a1104c444bc000003b120d77df90529bfc03fa1611c23bd66ddc158a00001fc5730d9809220052c0000000000b921abc45e940000016bb2310804a20de2004c13dbf92d08
                else
                  0xbb1d3d6d404b500001aa14025c457d01ad9181740f06c0beb47ba4000038b1c44f452b40c25302a7c00000000000000000000000280dd23c0000012a905bac08bb000000000
              else
                if i < 11 then
                  0xce800000ccc802b65ece1d16165178000000fc416f16833c4ef784c505e710250016c34a46014f42319856c64145401e412b0e0d3d025443f55101b08f9516e0401614efac0000
                else
                  0x861624bf293580b080279cc5b50e824000010438000000000d6ef00000000000f3c014e000004e8600000ea7c1b75009ec000000000000000000028200000884acc391034480b77
            else
              if i < 14 then
                if i < 13 then
                  0x4a29d4287568d214712adc8d2940a34fcbb1b07815082158c8ee021d1992821fda4042e230b8984d0f384f53700e78496774894a01f847993ba815b321b537ab54b6eb000012662
                else
                  0x207da6a6293cd9d51097f838153e59c0d17000008d2f0000000000000001ec05861f11300000606b23d241b273c5dc0cb8005d8109f66f58081c53960e95030054dbbf
              else
                if i < 15 then
                  0x16e1c3d14c4cd4000002eb80277daf67000000000000000000000003ad260548d2c23e9bcd60c313b803be01b5800000000001bc008140000212e40000010ddaab1004cc744e
                else
                  0x5e91f97b00001d22121e840def5a8508f3d6bcbca69f05c74000035d587f5476ae19b9300000d9b03dd6400004b13c0000238bc03a40000003e100000f83474b68000000000d281
        else
          if i < 24 then
            if i < 20 then
              if i < 18 then
                if i < 17 then
                  0x5a500000000000000447f88608000000000011200000da9a00000c28588568096c10668dd5a1b3c5d10905b7c126c23998041e04d1d753a04c64f38e017740925
                else
                  0x39f145738606b499ec29b7c000029a59c4eb7e660000000000ecdd883403ae200ba86bdb23910f80031d982c7402d30d05035b18cec421e6979b8299d08f7815dc20faa000000000
              else
                if i < 19 then
                  0x3ccd40000417400000000000000107443de183534f4ef00fc4145e0043400004a74c162a0f2c02bf102780bbd800000017e110c621ee000000dbe016cc12e900000bf2b
                else
                  0x5458000050eea20fe0000093236f8c60ae500000094658b3cb79f012fc00003ae6000000000044a500000052300000049000ed0fddb000008d39000000000389d9e7e905b1c0000
            else
              if i < 22 then
                if i < 21 then
                  0x29360057c08af000000000025000000009c400000e931000000d290204c6b6885f085ea80eac992b12be14bf9224080586d0569ca41b292440baa11dc063370596c000006cc803cf
                else
                  0x4184bed00000557200001fb8401694040a752f4364f0000005440cf7cd8ba02d521c7d0217401f3017982c110000000000f970c48e296a8000000001cf8d000000000000000000
              else
                if i < 23 then
                  0xcc40000721d88d0c00000000000000000006c0c00000108192ad078c1512623a84bee71b3d87ac405a40c43805ba9a0691135405e80048914703115804b4921fd81b27edc425ad
                else
                  0xe0334b1440b830000009b73636811ee3cdbc00002b5e4ec64530a8e98f1563c13016585801262eb283a5a377e830320563c042f00000000024df8084e10ce4d4bd65ad089d7
          else
            if i < 28 then
              if i < 26 then
                if i < 25 then
                  0x2218d83334b9c4ba723a800b3b0587c09c301d35fa3c3524004e5025754d3f18f100408004a409b405854663323b109736022686fea02275f936501add21023c7c415d1ead40000
                else
                  0x23f8088465c7844f405d34a439000000000727cc000010fc023ac05aa0081b17e54140d000020ca67e5f401cf00000042c8ee90124d00000000001fa5d17f058c18522020e80360
              else
                if i < 27 then
                  0x168e037903d74cd6fa30b9810467bb30174d65e94b83815ab80000053600000111a0000072bd86f2139e0099812db2017cd02cd404cd0000000000f854cec400000000033b940435
                else
                  0x221a813320082b10731fea4015a400000000008fd00000000000000037b0000000003885805752320c038e012d4a67400000ddc2355200d4d811cc0000
            else
              if i < 30 then
                if i < 29 then
                  0x23444000008c1c00000000096e700000000000000000059df80000795d08eff1984800007d8940000032980b4700000140800000000035b41866600ec4d5600000039325dc7c0000
                else
                  0x5d1cd8fc33790000017aa8552d1e9fcd583356f45f7e0000015be239bc1581016b8000083045e8b90581c017f00000f46f0000000001aff0000013e6c00000209e0e1d000000000
              else
                if i < 31 then
                  0x10794172718e1895b408f2dc6ad309b0ce86031e807e200dcc5e94155d0000000b200977347e6238735b9012de23850160f00000162700000013f37cacea8f16ac443fc00a240000
                else
                  0x953404ac6bc008ea5329444fbb39abe0bc6000003dcd0f28d080c3ef18af99796dc0000239c0d506281a59ffe3547408bd28245fb192d64c3ed105afc564602efc042c17cc4b11b
      else
        if i < 48 then
          if i < 40 then
            if i < 36 then
              if i < 34 then
                if i < 33 then
                  0x6a88c5aec085a8043f6f3704328059bc00000254443b300000000002fb800002990c175d90810355800000000013c50066c0000000003c32815170000000002e77c3bb501bc15b3a
                else
                  0x58f0ae423d36409680159400000cd908a8e02c80ab527e5b0019623aa800000f2e014aa2fec000000000008b200000aa1d0555cf100338bc6081014fc11eb08a4874981d300a063
              else
                if i < 35 then
                  0x88700000007d48373d302b6544d28010129239c2099850175c000017b8c6fa52c65123b912f6c09760116cceef05bf4046936e581b2e01244000000000035702e300b18013a40000
                else
                  0x7594c01c53659cabfb00000436b0000005ad15dd4ae3e309ec05fc1ae240dcc04f784a4118b04e95705b0cd0e96c908f6040000014780db287d3077d5c0000346f02870885ac0941
            else
              if i < 38 then
                if i < 37 then
                  0x181ee05b3c000015d0000006bee405770f13800002b65c021c00000000034865abaf2394800001bb44000000c40000000000902602fd8000005c45adac7225003d1026a40000
                else
                  0x1dad2b82037c84afe00d3c5e33298600443013a8870a3006c3887145605fe6518b53a2b016d00b834aee405cc0842800008855c167004f28bdbe667600939000000000000008c2b
              else
                if i < 39 then
                  0x2339ca436301f44bce699a013011638ce44137c30572f05b104bc510a488fc7355945e993093631ce3109c05ae0d75008b70b82dca8713f7532a22120d87ef85664a093042fd3570
                else
                  0x10fac100e12b9e0a0204ee465bb00000000068008000005fd8000000001a23b00000000023ebc049002638d116011684e56087747d1543310556304c740dfa0745508c728cc4f3ca
          else
            if i < 44 then
              if i < 42 then
                if i < 41 then
                  0xb588f8400000c45e4dc241412005288e6d35a482c83236288fea000013b6d23c9009633764c09537e7dc00000223c0bb41267525932db90ea8d0169c3a1119a951d6d4eb51533e
                else
                  0x1a620f31c000017c0c08c40000013d338b8c3d6b04d91b6d80143c08e102130f1bb138e000000000087a73e9a81775270d80000000008ced000000000000000000000000545
              else
                if i < 43 then
                  0xe9510de9402af000003f140000000000000037dd286b0a0b70e36000000112442543adfc01be0f5c4000000000ecae107f00000287b8000000d1c0000000008f6d000000000
                else
                  0x94c03486a92441194afdc010702e0de551022b0fe1100000000019bbc000000914c2200d5280d572325809bc7793ce86328520ecd62b4c981b301474047405a0000000f5342f34
            else
              if i < 46 then
                if i < 45 then
                  0x8c5602290040600000e9660bcc03a9100000047a045fda05b05d9c098e24f9c085d790409c650e8708c1630080a32c35dd00b430b43c04e701630d8080f4a03eef66d600b78
                else
                  0xba80000000001513000000000037f04255021b404d305ed0be7100000086c3d329f17b15f640000000000000020b80d8200000a2391f0c0094f00000d96f39b3400000055014c7
              else
                if i < 47 then
                  0x865e05fba11200c762000000bce03475c71d17fa13075000000000013f4d1d90000000000000000000e8e8000022df861a63b58a26f200fe03aa5014b416980000015560000221f7
                else
                  0xecc3000000b42017bc3ade6f2e0be2e016b4000002c4800000000003b200000000000000015804268d91805ee1a7770000000000078c10e230d9c3b6a74908e91f4e2d810e9
        else
          if i < 56 then
            if i < 52 then
              if i < 50 then
                if i < 49 then
                  0x1005cb73543f74c39844ba4000045a40e4305e480164b058f0036500ce013cf66c6d1d2835bd4051f0d884938400000bb973658c01d64a649d61b026e808907feb400003c4404305
                else
                  0x18694931d0000000000000000000000000006d028b6c223f30ce1e4bff0476c000008e4e0049c0cb327c040b370726c00000457400000ef6403c425c3400000000001054e68441bf
              else
                if i < 51 then
                  0x2720dc04752c803c52d998a066000000000373dc096128b3841b7026ac8d012d8c4bb400136c0000217fa2b613c50d293b013480000000018d3008dc01b7a0000033db000000000
                else
                  0x18e7400000000000000254000000b2a44e5577254ef9e2b8a4fecc0b15809bc30da20a4d291380000176080000005201adb035cd014b00f6421380241c0000107f841dc23b350538
            else
              if i < 54 then
                if i < 53 then
                  0x2afa9e7df3d3d9cff5700d8464f026e43ca8049ac1ccb03544f6767979866846abe00d643d938ab2f000009aa700000cd461d654b9498350c00000000016f2026e4a4f904d22172a
                else
                  0x3c719239c0bc515f500000000000000004bd971902b9c12783b3f0276704dcc05cd215ddc0953a2080000281e0000000001aada00000160320050b6d2339e40ba1186ecea19
              else
                if i < 55 then
                  0x34368036f00000000000000033a025bcdb4f000000de61dadc00006904400000000000001adcc000006d0c000010ad5328c00001d553042b0059508c34000074380444360c482c46
                else
                  0x39cfc1fa000000a6693ae740465005688cf3037f97c2229b74168705a20c71d13b3800000265c33fc75aecead600c5809fe265d86c110ea64000018f3043c8514e0f927
          else
            if i < 60 then
              if i < 58 then
                if i < 57 then
                  0x439a0000192492286000003e48c0af94eb0c35ca132007c4d3127827aa00000000030c8400006330405ea000003c441116c0000481180b64072d8ab4512f59d6837e67852a6
                else
                  0x2469500000f5ba00000e204000003d8f648392b72000000dcb92a19cc56105e8017664a089c2a00000000000000000030ad9395c16cdc00000000000000dcf80000000000000
              else
                if i < 59 then
                  0x8ba9403253ca788f2a0000000001afe000003578803dc00000ea7c02ca40d3000000f38c00000339639fa0a2961064c0b627b8d033cc29acc41c1847f12c4105c38000011c9c0000
                else
                  0x31d1c2c5838884ca2c024510106049d47c0b8378dfb0e285e4ad9604270457a04d407a3e000000da322b557787107b411400ddd8167a01dd4099605bbc000000001480d00000da16
            else
              if i < 62 then
                if i < 61 then
                  0x4994083e00000000004a1809a800001e747005683da8280180000020d0738f004a00000000020dab1784c87192f529170e3ce848cbc00000f46623329a0f34e87887f13cfe59b38
                else
                  0x16f20b63a00000ecab2392c8d2c012b80000044f055950782072f429b7c05a70877006f81eb9c049479dfc09dd1480e13ea0000000000000000007504c0cd00000006a801ba8b672
              else
                if i < 63 then
                  0xceec000005a5a2f9b23bb01310293fc000006508253b51c28042e04c7809ce0da941b240000181fd00c8000000345181250000029736473dc0d66aa600000010d8000002dc837ad
                else
                  0x551b0e40d0104817ac000009940000008e516838889e023380f69c651305e9b000013e520e8a416d105fc43a6e0e980ad7b029ec00004a6601e5155580059d00000098d
    else
      if i < 96 then
        if i < 80 then
          if i < 72 then
            if i < 68 then
              if i < 66 then
                if i < 65 then
                  0xc7c00000000021fa2c3f000007e7f400007f45d96d6000000000302a408ae315c00d504e47c166605b60000009560000000000d907339800000222952cdf3543c108a10d740df0
                else
                  0x60ac5923d000000000004b91e9f00000b0c400000015a0000009f20000000004c538000023010f8eb00000000000000030500001fddf086a8e91f0000000000cdbd3eff
              else
                if i < 67 then
                  0x3a844a5bc0499380d40d67023dc3aee114f4049000000384a007b00000000001753000000000105280000106c0000000000000012b0ce2bf05a000000348540884918d48e2f
                else
                  0x98eb05fa0ce1e0000062eb00ee8f3da24fd81ea73fe5803901aece23113658804f100000084400e7c93ce23c855a7c0cc7810315220c09a800000176a025f8045b1638ce206
            else
              if i < 70 then
                if i < 69 then
                  0x6cdb8000000002271213bf9024300000029e085c4ce3149d75f77d74b6802020ad58f45409d1027b718e440b950f4cc6c9d000013c7002f80000000910a3af00e088ff74bb04bb2f
                else
                  0x143833eb043c40df230b5dd4a80155c16b40db9d2074058c000000000001bc430b00d825f980000000000f1700000000003bfe41214000023136000000000000000000000011131
              else
                if i < 71 then
                  0x47cf41102d40d631097d8f244279ec00005e1048e1690d840d310159929852ee2815480257c440a0b3e0000000000d54a0000000000046c0000000012bea0118400008e6c4c273
                else
                  0x2db9082f0000015aa3b12c94820983ccb1c7acccf5d80fa600b5f36334140a16115d202017587e5b0130801de21cfcd9e50000004d601e183d9b114c0f17a1e05c00002991803ec
          else
            if i < 76 then
              if i < 74 then
                if i < 73 then
                  0x3ef50000000003e43805db040f4e4a20edf12c9a59e0017ea179f8000002541d6540115422970f7b4c0640000000003d92c3c6a00000df0402210095602310253d011e4011d
                else
                  0x87900000000003cba03500749300000b491607e1b4fb000011f7100000e70e00001814b01674237f00000f12300ccc0000006a404cb4b384222e025dc000008d5c0000000000000
              else
                if i < 75 then
                  0x368c3c7f19b08a4bd0de5404b953fa54cf9000001dc836e608ca103700000000000d2d00000000001bc980b2064994e71c33b88495c000000b803240c00000216c0d45807b93db9
                else
                  0x28300f9f0000001d380000000013d66520f817af01ec8000000000051f077700000000008c3a3d9e4000039f5c000038bd40000000008db88a7500000
            else
              if i < 78 then
                if i < 77 then
                  0x256d2c56268d4000030dcca0c4883d800002fbce235900000000000000000088794000063848000000fe95a1c01588099f790bc259e0057c0b2c56251f4583395000000000005a9
                else
                  0x2050083e23b24d764483a9f93610b842f8f3d5f8b60b04ba8bdc0026c0095749fc827d974ac801b00d5f052f23597c560800000000000b1c030d4bf5c094875abc16b713848240b
              else
                if i < 79 then
                  0x37a164b760053dea440000017fa00710931c1484804be88408d45b00000082a3737c00001eb584b1200da0048e71e1556e3339fc45f336238384e23f6404c964a48e73291529d73a
                else
                  0x9d3000000000000000000000000000235ac000002f88000021fb800000000000006f082303f00000000004a148c9887508000054bb00000836cc00005512413c700b889a29
        else
          if i < 88 then
            if i < 84 then
              if i < 82 then
                if i < 81 then
                  0x23ec4daeb04718016d22a38000010c4c2fbf0274000003cd68000000000000005798000005b511d908c860000028520046106f2e33f000000000000ff0a40f00000000000000b642
                else
                  0x1e8c400007540cd56718768f6eb010c014b616e3df40d607e805a67976cfa542d1c88de3016d4ab4b281380bc7000002e230000003c102cbc614700000dab900001fdd50135cb7cf
              else
                if i < 83 then
                  0x2cc4fa557571407a319a1cbbfe02db5a9bf32ad8c0ec8d8d223ee3a9243c8e1c078029a5e079af3c1143996bd05cd83d321798db1f4024d00464006e000001047c03094b340578b
                else
                  0x117e02eda625f4058e46ef2204b0000000000000061e40000110640fad414eb016c9acb208654c50d006e4a69f0854400003ccb44d630d8f808a7154b400000892c0320007fc0000
            else
              if i < 86 then
                if i < 85 then
                  0x368a03a58025e21c3e88680ca735fca194230fad8161b2123c3def04be057451391400002c330000008d4823a500000000000000000001444000029010ea9b3f8d00d33016f00000
                else
                  0x33d04f6f000004b4017f1809e510e3c02cf79fd809d63a5a221e712edc362f1c25cc04e01d84d1a205e3e0d5a54254c7dc3d8148c49024d13a24013f804ce7b20c04c029fe03ae3
              else
                if i < 87 then
                  0x7aab000005b04c33f824f2d6cec000008cbb0000012cb000008e5e000000000729c8162d6b3d4d6e50112c10463ab5871bb1b66622b94829414dd008842cb64907ccddb293d0013a
                else
                  0x187643aed0000000004fa3000000685c000011f988a9a024a40000048f98b7c1bd10168700000da6e026b4047d00000c785000000000833b4000005d0c492c0e805568320d99eae4
          else
            if i < 92 then
              if i < 90 then
                if i < 89 then
                  0x1754176700d9d9648233991adf0127cc4637f391147d0e5a80805283b400000dbb0000001545aaf71af2554de10da8fbd5076180d77139e800000cd55e6890347c09ad02e7c0000
                else
                  0x257810bf0f2c8f1573051c08ee655d0ce9502748878e3e60805de3c5264aee732f804ed308d40a920090cbfb16db0c03910487841e28da2539c4164e504f63e3cc216103778d150
              else
                if i < 91 then
                  0xd70800000000000007d2b416dc107e8021700000081b116ec13bd057acf112000000480116609cfb0264c1add0064401690cff80be81fef808c911e3c0b952dbb1af123635c09de
                else
                  0xdd6c00002e87578aa000000000013ac0000000000000309288f4310c14000000d8800007e23e238300001016e0288608af000000000115802e121656400003773ca0f4359708ee4
            else
              if i < 94 then
                if i < 93 then
                  0x280440000023240457365a04352000007423058d4000008d504d486e6c9aa8603a3066aa0086543f3185e414d37f084000000002216303610155d0130859b204b6408580ea280000
                else
                  0x7bf600de700ed8029f12f1a21d6700f813360000000000a05c00003c5b4000000000ee650000000000000031f6031be1352650c8f8140cecd408a5ba3c2fca005f17a1e000008fce
              else
                if i < 95 then
                  0x166e1f2e5b6520000021d435a100000368c400000267800000000000006aa8c0d5d0f0e00000000000d47709042e5501130000078ec0000000f1c000007b3057790376429d9
                else
                  0xd2a2ee4043f03e334911900000000064bf0000011548000002ff40000000001bf80000000000137c0000000000000000000000000006e0e10cb4000000000000002180e267
      else
        if i < 112 then
          if i < 104 then
            if i < 100 then
              if i < 98 then
                if i < 97 then
                  0x5a243c0b05ed805ca19938092104c28037233b0400004e61df9650130400001fee98126148d96071007a0689e28b880000284c000004a62d92873d3e000005d3801bba000000000
                else
                  0x242ce7224ae24015c04bfc09aa02e5592a515d8c0333012706e185994c03fd130f0a8aa02de4797c0269836c202c8800001bfdc012c02374cec9165ec4fb81adc93e6724dac0d66
              else
                if i < 99 then
                  0x20e5ebc202efc3cf8012160e3066e90cef11156d667a010253df36b23c1ac61cf14105d3995cf4841148c099d013a596bd3477041bd028703d56247ac153624b71d2d63889e469d
                else
                  0xf3cd5a204e1e38011fe943aa03d7781643056b87f3381b04000018d640b045696d030630c8c000000f2c00000000000000000000003d358e79b00e1c00001614d04b1000006b1b
            else
              if i < 102 then
                if i < 101 then
                  0xb4f9aa4103474e6ce79020abbd00000056613704f3a378b48000030ff40000035140000022f00a41027e0ab95287204b650b398a0f6110a80b1b282bc093e3d6143ef001050b818
                else
                  0x6ad68617e312040d9a6aa2000000000159583925c000000000057f00000019b000001de6230484cd1035a48d5b05d60017700000636200001543b00000cf7d00000089d000021510
              else
                if i < 103 then
                  0x35c804b80276401110567845153d594255e7fe04000002c901253368fc01b016048ec390b00c000088789742718528055730ee800000ccec000000ec8dc693008c9ab3025ec7425
                else
                  0x3267c303702c1d3a66027b80000017d85f240e8d4157a106dc5e5700000000001b991d4900002376f6d21005fa3e0140d930373c91be39ce00b8c1ea68a48d10ecc00000119c7f1e
          else
            if i < 108 then
              if i < 106 then
                if i < 105 then
                  0x10e160e080257000000000000000000001f3000000000000013a963754000000068ca34931dd000002641d979e02e28ec5604b9d2c0237098c0cc34a3d3a6e0ebc1d4a0377b4d06b
                else
                  0xe480000000000d7e00001eab423b80000000000029e0000000000000006f9000000000005cc41bc50064035e0bda80b7e0000194dc0000000000000000002635c0000000000000
              else
                if i < 107 then
                  0x6b79456501748170472ea740ae0348e0477e2def412a200a91335401680418700000000000000148c012f9d29100c301e5309f380000000000000000014d71133dc1080006bc0000
                else
                  0x1130574e0f30033450000000000e92d94af7aa8c0aa00000045314f738c7cf00001ac2452298f253015a00d1a113b433ed05ca1368b040e1f9320e0440000000007a37388080000
            else
              if i < 110 then
                if i < 109 then
                  0x33b102eef00e902ca100000177e302b403c9025e0b6fc23ae6205e012c8a45c17bb07c501387dc1d03b908a0e540f04c43511bb4035b56a110f262316000000000000006fed80000
                else
                  0x35ccdaf56a9dc04f400000052300dc037b204e7ca2b10071003ae0b6e80000112d5a0840b3a0000000000ae6e05fcde503015315acf2995daad8000003dfa236cc3c845d1f0ce17
              else
                if i < 111 then
                  0x5e20417a025b8440c05b1c0b136013809a50d258ecf475680334800ee5fe4e1f7148f090000000006f8d43584924140b430000000000000156c20000047d9115a245b292f799a54
                else
                  0x9d10ea5d10d2005d30c27c06f066cec000000000a448163ccc20300000000000ff0ec3b00c5ceb9e0eb5004ed0000030d70245630a7044943afc2361889a868404e74e6e12c6c19
        else
          if i < 120 then
            if i < 116 then
              if i < 114 then
                if i < 113 then
                  0xf6d05529114b42d9f0596800004e58400003aabc00000000000000000045ea00000359900ab822bf000009c5a000008f053db64d9b21797cabe336768f9e48b5f40000000008de4
                else
                  0x56e880000000000000227aca4ee04cb9a8701004d3ac8000019bc90f6b428bb0faf0412a00000000000000000000000012b00001708e036b00000000000000328e0000002328041e
              else
                if i < 115 then
                  0x2ef68085f83320f1d664a50000002dcce746117d00000000000b7d037b0c905292e0000000000000064b6403963dbd800000000000008da70094a02df80000000000000000000000
                else
                  0x36513646052000281469bc09ed000000d7e00000da6600000421e7e7b4104c0d4bc00002ec083da90ba1203843194c41900f205cded042c022ce0bd15e66404cbc8b9d4a7f40103
            else
              if i < 118 then
                if i < 117 then
                  0x1d6a45534c33d68a318000088420054800000cec600d7400001d3f00000000000000000000cbb00000000079bb017160c5a198f9000005774054fd48050000004421ac2801f8
                else
                  0x57ec217800001d2e600000167704ea008480b35c0d390d5f80000299780a34356248d34000000339000000bbd3bb5cf95d00001572b00000030f000023da3000000000000000000
              else
                if i < 119 then
                  0x15e7156eb00dfc0b3b0712c4bc13c5cc00005b1511ab20ee90157807dd809c65f09495858521858020000005e812fe4d64b132b4f8e200c54cbeb02ce0631164bbc44a24803436b1
                else
                  0x37fbcc63b558d80000000000b4a82e5c00000000170e33b0aa51617f3f0e2bf00000d634021a80000004186b65000000000000000832000000000230ad811e015bc8c7e08ec80000
          else
            if i < 124 then
              if i < 122 then
                if i < 121 then
                  0x91db1d228014f88f435b9a809190000001362c724000006cfc00003da50000005f7c040502e54364c107b401f800791761d88de0877c48b205e1a7e7900000303c8ab920000056e6
                else
                  0x57e900dd005a20efe82382217505f0487a8921f1000008d4906d400565593700d850403c157430000f6db7cf1040d600000c0bb1579095c80000001a787f080593000005f35
              else
                if i < 123 then
                  0x3b00000000000000009ca75a4037d01b3a1f41548e2803e439e08000005bb83acf39ea80000000003a2259290366f04040fdf2051bc0d1e000000286000000000606208799
                else
                  0x57445b2f00001d3748872c00000000000000000000004e9ac058800e240000000000000000000000000000000000000be13489cd9000d824a21d18b5800000cdc800000000063c1
            else
              if i < 126 then
                if i < 125 then
                  0x17b208e1b00d00a6ba4c92c01c421535df110000237d80265422665a0ce2c1f4a4bc8f097e5d40550065e800007363466290f9f001290736c046c0000190dc000000000000000000
                else
                  0x2eca1d4773f20013db7bd02254902cf40000037e83c0102f94d7c82038cb68d026581bec1bbcc8e3d00f94108911194331b473b02c3448f3466ac0219404ce89604031a010c8ea5b
              else
                if i < 127 then
                  0x948b57672053b4cc898e6a4d2823d765f9de00000fa2b3a95c09520000061a704b140000006f43a8c1b66c0000154b0f18900000c0161eaa4103e012c92c9a3a0d87a8105d580461
                else
                  0x2290000000000000000000000012c540b3c007781b205e0e40000230b4492e0000093590433c09b600001e7540000000005f2c5206c3e1dc89857e508227d3748a0db800c7c4b2c
  else
    if i < 192 then
      if i < 160 then
        if i < 144 then
          if i < 136 then
            if i < 132 then
              if i < 130 then
                if i < 129 then
                  0x2ff47a5a9bfa617e74000000000000000000c75000000000000000000000000000021cdc00000000006580000000000212000000c1c00000030d8000023934b647315e00974
                else
                  0xce2417841ecd443632d640ab3229a24108f0124400000000122fa0000166bb2214000002340d624621df8000005460937611088555541064090f4e31c4b910e4c4000000000c32d
              else
                if i < 131 then
                  0x1aa08f970f1e4a6f7304c8210a027d004240eb44066c0c29c083705b6002e506b3005d66987e0aa7298b8c37f6050cead8606ac01a06c77e4fc8059f8d09f010b8983b3db280926
                else
                  0x7f7b0046501088a01733e7433b1000000c7c016b03e5600000c24c0000000000891931f200000000011d09815c06f8c3d94366bd11b300000000046931818a086980c0e3f6b45811
            else
              if i < 134 then
                if i < 133 then
                  0xe9444ea90d9340f306aaa41474791c1bb3600000159131f55d2050590000000d548b0d1086dcaff0233ec043c8d078ba3b373ae10e23add0876405c1dd4de005724c8305af00000
                else
                  0x1264045f5cff40482095a409d800f88dfe500ee009ce39f40448c06cdc9562754a8e77d106cc000000000078f5134000000000000000232c23e2012d46cee04468e29a7148c07f3
              else
                if i < 135 then
                  0x6f88f456bc800bff00e1c0820049280000005e596892e96ca6c400000023c0000000000136cde23015c9fbd32ef5c4dc8000000162024ad748f0170007a6396a804f9000000000
                else
                  0x75ab8334e00000bb3e000000000000009314292b4bab4000020f610000003ef00000085e682e0697535a4c47df82dd00b9b08ac57e590816529d202730c76801388891a
          else
            if i < 140 then
              if i < 138 then
                if i < 137 then
                  0x10c9800006a8d000002911400001b0ac0000086f41679250b40000000005eff00000000024d6cd8e60042c045d7579ce9af00f1008d2749400af200000c377712885f2b0000022a0
                else
                  0x1eb3c018b12f240359006683d1f0249c08e07605506b113ad12367354b41eba0178c000021db633e8648c016ce17d608ccd000001738014b0084f7d69c054e356600000000000000
              else
                if i < 139 then
                  0x1d55f00000000000000080c00000000000000150b678e4000000000f1e54cef2321063855d2f90072c60558314857b05a17a21a079bb8b67b0123c087002e023e9305690f1bd
                else
                  0x31facaf90353a9032906fa17d5581cfa258946b8409e865c180b1b014d42efd587500000605e400000000000000000000000e73c1bc400000000010df4000002408414c64969d5bc
            else
              if i < 142 then
                if i < 141 then
                  0xcd0417b132ceca6871113c2320041b014ac4c614ba7d0fadc3fb100f29e6ab79dc88d043d2583a71105d8af58234260dd6823b16f3204340a3188303cf1c64d61d7352079a40d74
                else
                  0x7713c0b3c00000000000000239d00f0c0d5439dfc96b83c9c40000105b80d380000084bf0231404ae26b24da883653c145f23858a4071af38fa0d055408210619fc3a67000002c09
              else
                if i < 143 then
                  0x5a1e4000033891df5403250ec5c7f218166008f90000001734d79c3a908000002ca803f375988f492092d8214a12dd008e7257dc00004b210044100000000074a44334f0000010b1
                else
                  0x5bd882c24d1710ded0000000d080000292c0011e5f18c8d466fa7409e704c780000238605bbb02e1592f56d8f46f4502c68336446fe4000000000330a00000096119ab00000
        else
          if i < 152 then
            if i < 148 then
              if i < 146 then
                if i < 145 then
                  0x7f10c000013720000000000584d24d28f58715f7858e31adac0000000000000000004307049501e12000000000020c80dd64a5c800002b450567f2eddc4fc7758553282017594137
                else
                  0x23ef40bdf3e5e547641e9f9d43000dc0c07f011a80b2a02414590d013e8b1e902c4035550cd9549e202cd401072d84d70f623d91aaef7e6b0a47002df00d12051a401e6024100cd8
              else
                if i < 147 then
                  0x28628abf6020c4434000001066c004bd818a025800a661db0150a30592d23fc1b0d0d95f111f499f50000092fc23788410f00c54eecc3416403f146c0c0a123690803f8
                else
                  0x70009e435a2c085063a84000000760000031afc618d148b84a364dab8094d0a1050124280040000292e94c7f7e55400000000000005a3cc00006ab2c00002d4100000160c40acc
            else
              if i < 150 then
                if i < 149 then
                  0x3f600000000049198073f00001e20f00000413115f953542198b208a71f72c17cb0f21c3d08299a2002e000000000035046e7d158748f940000066b300001486d000000000
                else
                  0xd9f00813023b001f400000c01c0bbbc0b250eaec094e199c000008be5815820000000001a2c40000000000b03000000000006acf1b80b3923d0b33244e2bb239f8eacd3c42c58bf
              else
                if i < 151 then
                  0x5c4f0d53b071c9b129b9c0000048a0000000000153a017ed920b000000000000000000107d8000008f4c0000000000891139f400001dafd465201510000039650350c17b640368
                else
                  0x4443c9c0f4e00c4e0eb0c16f105d6033f3087bce71f3c2748c8131c7e21f523abc0d6112f9404f9681c802ce04e34c7fe6bd6dd0702b5300000010fc00000db386e3a853b855a3
          else
            if i < 156 then
              if i < 154 then
                if i < 153 then
                  0x1553044400000000000000084571f394a0af8922c05d1031c43a9b3ae2549a500000359b3dbf001520000008ba17a0805d10183401310225012f331d1cd2888deb01235051dcf3ea
                else
                  0x7aae425f22322c0000000005764878288cb100000fad5007e8000000001768507f81f32c02da4172800000c0ff000000000004fc00002353c0000
              else
                if i < 155 then
                  0x7370000000a84b9f50000000001169c00005947c09fc013dc0b5d0f14c09520000008d94ce986c426a90400000f5d04729000002eda51c7c03f77fb7403b4821b40000000000000
                else
                  0x73fd0000004b8000003ae46b2c8000000d8405f94b258000000000000036cc47a1e00c143a4f049f44b6c74ba0eed5000000000312ec00000000000000ce6000000000033c0
            else
              if i < 158 then
                if i < 157 then
                  0x14f101210af290e8bc0000000019b2904fe80000005540000000003d7000e10173401840041e058bc000000000000079680000023e6c663e61f40f86c737d40000000001ff7
                else
                  0x1518456d02cbc1f5a0b0cc000000000c482015793b591655817a900000012e389d841b93dce816a20000017bf359a54d2635744000078b28c03247f2cce5411d4480292380c149d
              else
                if i < 159 then
                  0x945000000fa548e8b4d0948ee70e258344c48352391110cfc000000001d24305b08000000e9118580000000000000001520000001af19a5402b512374f47d0000100f000000c37a
                else
                  0x29390000000000b60b377b9e28809ef1ff7926bd0000000c09076f3aad84bdd0000000000536178a17f4e84251000009ad1650ac09df2d9d88fa90000000000000001f6036d40461
      else
        if i < 176 then
          if i < 168 then
            if i < 164 then
              if i < 162 then
                if i < 161 then
                  0x1cbed000021bad0318056fe3e9d40d4668e6017c501280096a66d100d062c888000023c0c435400000a49f2ac8000002cbd4879f00000000010618000000000000001468f90d
                else
                  0x899b000000000000000f22c0bf001704fa3d238a800001b3e0e5850117411e019f4800002674800002ebdd226205ec00000266244cb4011b0000010ccc0000340d80000024b80000
              else
                if i < 163 then
                  0x23584000001719923f339ac039a0eba5f2f2035921ab036da4fd152acf48f200efc59267606ad31b80b28404be187e825ad33ac150a6010748c1d000000dbc05db40ded000000e00
                else
                  0x1854c4e4a933ac580504b71e477000006bdd000015c6b00000a4fa0f0640c9d809d06bb50166874e780dbd210c05f20c76d1267cbf0f2997c2e6f2601cce075f101cb14000000000
            else
              if i < 166 then
                if i < 165 then
                  0xb1c44ab290079d6b43b3d0ce9204d0c629c89d50f408000003f236133c00000000000002694df9440000000000000040786394cb8db756b000004ebe4038b88f7c890f4b1459711
                else
                  0x8e000000000047e18a6a7606d0e9012f6452b8c11ddcce9932530000001534ce0f000003cc85cd94000000002192f2dbac744a329e416c4510e03cce43c78453012d288ee4
              else
                if i < 167 then
                  0x270810d17ab5c082c2684000003e334bb6b00e6405982b4a433ce00000000000001d64933ca000006813cce56000023a06289910a890000013131085192f300000d54b0cf99d479
                else
                  0x710280909232ec00004c58000000cf8e219c10c5dfe4600001f99f83f24937c402ac0000155d41b901b1a649fd02584ae9a0c92cf15a0079400007dde800002acb85f170000015a4
          else
            if i < 172 then
              if i < 170 then
                if i < 169 then
                  0x39f74166f006bc1ed7799c1bd1d30199ad2c23ce0abdb1101c032e25c611ad605a2c000083352446341ca809a481df48d1336121817f67e1004eb7511443f67af1c022d39da85ecf
                else
                  0x4c24553b0ec5e3c224e238acf4233623efb0103c09213678800000000001298cd41d62f25f80ab228c9e000000000000004a70835c573cb48f2a302387dd2058045fc000e140116
              else
                if i < 171 then
                  0xe97c03f600cf8000073a1c04eb34b4803f500000336b06eb88f4b65c901362110a8084205744ffad024e89967264f4d14c00000bdd0027e4000000f4c0b1b00000d0a149264cecb
                else
                  0x5c348cd502594000000000097d364f4138f014f8d64623a103bb712dccc33f0ce30d5b3042f400006061997ec8459c128b104b4d95805e78c71c113103a98257b0458b0123cd2fa
            else
              if i < 174 then
                if i < 173 then
                  0x3a7c605dc02e006d208f3f079d409fe01968000000000c11a0000000004ead00000000001256000004b3b000008ecc0b050099e000000000000003fe600e5000000f56c0835
                else
                  0x571408e7b18568bbb5107588ec402019fc0863d54559601ccc5ac66d419928d000008e59372ad3afb15f7c000000000c33b271320bfe4de2c15f946f78e939056448c6e000000000
              else
                if i < 175 then
                  0x1ac0c01a4000000b4f04ffcf6944a580050d3c12cbb6500000c4438a74403bd08c14017000000ce45000000000015d4339500d900bbc44a50d95a82d04042615e9c010d11c980797
                else
                  0x4f295067c05f5026080196007c597de02d70000002f1425a70000011841f6d59fe4026a4097d49104a4bb3e188168a04c20dca72b6f9fbd53d3c4088b02701cd2b34e180000
        else
          if i < 184 then
            if i < 180 then
              if i < 178 then
                if i < 177 then
                  0xce0c2950000000000000000002ee09297d016f55f597ab099c8c3daf0e977467dc2f8c0f78ca1d211328e45c035a400008855c8c7600000e97c651b0d52b230001f56022b9ec1b
                else
                  0x7488001be0ce05380400000000000000db462ac45d2840f1a106d4000008d8f00000d75d8441c00003ce2039cb00c0c0b6f00000b1a90000005af00000000050a8800006a95c8cbd
              else
                if i < 179 then
                  0x6adc6eff0000030ac6626404480572cf38506e3c585f0df44156b041b1d2583fda000003bf7c0000107c0d20a0000022e88473c44873e838454e000000d20034ae47645402c0000
                else
                  0x302d0f4d900dec03d3004c01e5a052c016a5021519221000000b8100000073b000000000048dc00000000000000000000000e869e9c712c9dd2c439174119d12a500000158461407
            else
              if i < 182 then
                if i < 181 then
                  0xd5c8430d364fc00008203cbd6e6f7e808ba02538178c021000000620c88d740eccd35aa58ca403f605ed403cc00001d4c900002246600000c0619572c0000367e03a61006d00000
                else
                  0x46685923c00000b6b205ef008c121cdc04c752d8400000db8dbb7300000097d0000000003afc8053b05948000008454f33c02d392b6901028279300000c7bc042b400000e8e00461
              else
                if i < 183 then
                  0x348800000000004e0b00fb80b5a30a4c8e592e4c1c447000019bb70546c29463aef4a0ab0438002bf3b0940daf02eacfa6934b348f1a0056c419939c34114500000096a042b842ac
                else
                  0x4a588bc39638c19bab128301e95749241fe800001814317230000005f4063b33c460166b010c843e0887583b1800000297e0000016b405a4400004a46c0000000006bb22ec800000
          else
            if i < 188 then
              if i < 186 then
                if i < 185 then
                  0x7849042820590804b80eab0c27602cf0e50f000012a3401ed004e70216c042502f0c5777009e414127ee98bb670ccd4159409ca474da000004e490896c47c602430e72a7d995aa3d
                else
                  0x1e83000000228c3cfd0000009661344062f402fb8044305309ecbb138f8095d04aa821af011d44bce546bc0b99359888cac0f6f8a4636059010272bfb40201160b40b71014080750
              else
                if i < 187 then
                  0xb1c0000000efa7e7808f9215ecc000036f6c0000000000000000000000036b403b600000188100000000051e1d38bf027300000000010b6b135d01f4b3622c57ca
                else
                  0x2e79443d00d5947a29651ad97bd75928385964a5c000017f5e21ac027f0000027b70000000000000000000e23502c18000000000000016d246698000000000016346ddc00000e5cc
            else
              if i < 190 then
                if i < 189 then
                  0x2e83de23229000ea91015f09cef1e1e111ab3cdd0e91600f5cf97f27e7c97e8681045f737ce16076d051ae26934f10c3a5023ed8c06302d784c5f4f1ec03e6162fc2f0c2db8076f3
                else
                  0x33dd6ecb8a4d54aff8014a000008f0a0000000002f40c0000021fca46c0251415e8364b893140f73ce2de107f00171000016d9702fc8c326592c41e5e285a01338
              else
                if i < 191 then
                  0xa0666eb687e664c7aa53320000016ed0000033b539fbc16ee34b3c155239f2041c5705140000577607c1503558000093464163e23860000000000b5060045cdacd1042805c1
                else
                  0x1570dd1eb00000256c64b7014c439c3c7e2e3a384f3b7552604d0925bf5ffe102cb8115700000010c00000ab6806364dc9200000000000d080000015753a590200e054700000fbec
    else
      if i < 224 then
        if i < 208 then
          if i < 200 then
            if i < 196 then
              if i < 194 then
                if i < 193 then
                  0x12d0c57af027d414b60485800001611c1eb818bca2556000000dce0000000006c91074950da380d3b04ec5a6221da4c2f7675abdaaf802ecc2c9d2ed58f17210914d6b70361c0315
                else
                  0x35b000008e7b027f05f6c1521c0000454a041203b3c000000d1a5f9a54b040d1d607b540000475540000520d000005ae980000026cd31a70000000001ae2de0e4563d46b52
              else
                if i < 195 then
                  0x8d217ca82b9d400004440000007d95000000144000000000000000000000000061c00000da2855ff00000217e1eb1c0000000002215000000dd75247c0000011100000094540000
                else
                  0x14df013f08fc904d740991185e03c1a0e7412cb930ec41479021500d12017143aad17b7227aa1e8387be002efc0c56179e84df526b56233d05818d64008e740bf3
            else
              if i < 198 then
                if i < 197 then
                  0x21630056000000000040f7c09ef6b41d1fee79688ea6c23959925200000082e3fbe40d460000041bf79dcc4d598006423be0eaac00000108800001d0bc059b013fe0dd77c3240799
                else
                  0x1049400000000008500000004b5026600b863c5205ed210620222f5a650b6665a5b47cca068a40000000000a640ebd8ce778665c06cc00000e9ab43e186c4546da0d7c70089008c3
              else
                if i < 199 then
                  0x3520442705f68d08300d5611c60000000000484da8d90b24058c67d3851b250264400004932c000006e05962e0141c6356110dcc0030000100130000013b22841c0b0e5b5f00000
                else
                  0x12f99079205e30db3826a600000010d4f1bc05448ce7b3c594173307a180d5039ff9feae2cd6044892933c03fc925943e5c84654991f1542cbbb30f5b429173ee9d405c0aa6c559c
          else
            if i < 204 then
              if i < 202 then
                if i < 201 then
                  0xff433037f42c33b00069443567ce700000000000b56000001de3000008a6b026e0ab43748b409bb8250412ce7f110d26f000000000132b8149f0b3682c582e9600000035d04591
                else
                  0x4c5f00ce800004a70219070000008a02c3c1a6ae290b124882fc70000009d30294e1078c3e9300000159f01578569701984080f00ea81b87007340571000001bb2
              else
                if i < 203 then
                  0x74aec00000062c053200001d2933d33149da000000000000000000114604b213275833002dc243c5215c49188100000b1c900000000005b2d94363522802281da6155fe00000ecab
                else
                  0x2358016df000005965026de24f072000f3510000035e20000096ff4d58c047e3da40e2d81ebf5f15119dc4021100000a327364dc00000000005a24826c40231c054000002f240000
            else
              if i < 206 then
                if i < 205 then
                  0x6498c00000000000000096400000078800000000066b404f953a1c035ec4ea843669a09c020ccc36900000024a024f8000024b1c038e2b6cc5f4b1f128000000001d6200bd9c566c
                else
                  0x29d2211605e40d6f006d8a24ad045c40b780000216a70d53c16cd4861800000e87dd56c113e8815814a34019200000047a05bf400007e4fc000000f803fa5107a0056f00000d111
              else
                if i < 207 then
                  0xc4db40c66cd4f14a5c58400001265800002373e2f8e23b48000012cc4d6b81113005023c4dc44ea02c64e2cd025b80000013740b450152c00003c40cc39a3bee8e8f00000008e6
                else
                  0x4b058a44a00000000000000000000001ef1223c10f45d755a000000000000003cc58083d0000066090357c000005534af65006bc091b0000000000000000001155000003c8701b2c
        else
          if i < 216 then
            if i < 212 then
              if i < 210 then
                if i < 209 then
                  0x87a000002fef000000000000000000000000dfdc00000000003c80d64800000000092e200cdce91f0000221bf000000000424a84319291c88cde339f46cbc00c8ca252
                else
                  0xd9d647cc2fe1045db0000000000f1d8615800d31499d0000008ae3e168b6f500fac080e0a220000000000000000eb800000000000000000000000000033b20000005aa020b40000
              else
                if i < 211 then
                  0x82b1f8d88ce209524000000000000002ee40000388a002a90000000000000000000dcdc08813ff40000000000000074a2000001606c000000000000000001af00
                else
                  0x3d92dd0e206cac0000297f9f9ef00774739b000000d562e76001af31ea800000e898000004fdc63be0ea08000021ccc000000000000000001acde3b0cc0000835f8619c7a4bc2504
            else
              if i < 214 then
                if i < 213 then
                  0x366ac000000000000000001409503400f15800000037d3cf98129f040b800000000014d30f96c015e00000000004accc2e53d29c00007e45c9ab50000001a007b64d960000000000
                else
                  0x3a4300001405d000019618767f8014d31f1c0a702840400005ca2800005c6a1813f485061f82008c4000012f44473d00000000000001cc67074f594f6398e427380000013a0
              else
                if i < 215 then
                  0x2eb002730cc8cbb8800f4800001059981f100af8000000000c0c100000019428f2c000011ed000001b5b000004a76000000957c00001e77400000000000002393c4b9900001d2e1
                else
                  0x3a4018e9836f4224cf4b00dfaa35e6fc0828024c8000000001455e0746c0bef127fc400604f184189004745f1039644d6c04ee14088801618570a1268c08a00f3c8f13907ba017aa
          else
            if i < 220 then
              if i < 218 then
                if i < 217 then
                  0x75a9400000000098f036868000008bf8e45e0000000000000129830f6a9d12442794360005d0800000000000000000057a90000000000312c47d1916480000025240d363e5680000
                else
                  0x615100e4039921543832b0179100000000006daf0f0bcc9b30b344a4a40200d91b90b4ec000002880877a0b8908b6400ddc00002867c8ec40000008ff000002e2904a21ec23
              else
                if i < 219 then
                  0x10498138624c4000000b8f96e6582bb00a57006548ce4013ec49424e09cbdf801481877000ec8000000000f0aa6998055e60000002dd00000334033894063d0202caeff1319ca0c0
                else
                  0x31d94d514463d400000e97487ee0000171fd02724a994308740b1c000006083000000000022683efb059c800006b644000000000ce0f6076021b62926000000cd4a26640000016b9
            else
              if i < 222 then
                if i < 221 then
                  0xef4c87e17b40d5b90d4b03bfa2be0cc7ac049f5d287697883a280fb0c16752baf17c6a2809521048aaa05f804444ce6d90f1a016f90f92c000005c0400000224c14540eb844124
                else
                  0x212b0051400e25964b7dde005276ee581fdd89d3181fa04cfc0f91035ec00008bfdc09a015a68000000000046536bb400003ba46259e00688558139a84095b338c015363a7ce4886
              else
                if i < 223 then
                  0x606b0172c35a240ddb7ab606b5b103242ecc28338018303468476f11d7c068f1d150e730309808eaf009e192ca05afdd2903c659ad4e0000008b300c4401da0548c8d7e2af6c0000
                else
                  0x13f4000000000000001030000011ed82ed40230c6b4000000488800000000005ca9d6f70000005100000012ec0cf788f065146405017554df93d0429ce11a6aadc2a0d
      else
        if i < 240 then
          if i < 232 then
            if i < 228 then
              if i < 226 then
                if i < 225 then
                  0xf14ca635042f4d96405a0874fd3ac241b393559c0450049a48ce468f9408150408415af035a45e8208e653fdf64b9c000023c7800008b07005c90d3dcea796a9800805210b40000
                else
                  0x3c8bc44796f4551ec500001960933b3437bd01a1207750cc9415b000001dc22074f800000122ca6571ad7468de35b000b5a005c057e80000009e5886b816004cd95d61e5ac380583
              else
                if i < 227 then
                  0x24f2c099b0000003324e2180000000001cec14f34f57c343d876c10f311f6bc32520daf200000166e000000000104f000001e8bc092d05fc400002926841e93a680bf5500c180000
                else
                  0xe4c000001805c000024f8c99c704a6004f0058941302042680000000000000017bc000046fa8000069d880000000021e6e24fb400000000036e9340ac1e970e9042ff115d64458c
            else
              if i < 230 then
                if i < 229 then
                  0x5084c173f0bc50b6cc0000000000104c4ea5154d0566b0000194d3409a4fc9751704152900000091e720e6171a040d8fa4a88424dc100000167366c26ca447012e9799c64ae80000
                else
                  0x23cdc039f500b802592c4e811fe13ab08c763dcb82c1702038c0f15a754000000000056f000002fae025541a3f1c2b0000031e6c09c50da083a173bd10562901e8008a405918a19d
              else
                if i < 231 then
                  0x50a50e2005648dce606099285125c4a18027560000023910c00e2386a119112770000000000000023dec499315b14361902490b6b500d4800001b52435c100000d684000017a92
                else
                  0x6803ceba93adc46bfb136b496da0b301e705234a0037d64b31f9ec3bc0447a5027080000051c40aca44a30f831079808d8c0416c0b7105b00000000000ce727b6d4d25d3ec3d816f
          else
            if i < 236 then
              if i < 234 then
                if i < 233 then
                  0x15ee00328823541b0500d181ad08d27a02738d1ec0e869db8e000008c462c814630c29054027e0000000003b1a9d23000000000000000000075a65939e0cc500bb228b10135f
                else
                  0x891c85f820f3a0ec1317c4016c747a00000000000000000e340279000000000357e80253367e04ba1000000c510d4d000000435000000151cb1b36053dd69a4f3600000000000000
              else
                if i < 235 then
                  0x4d303f1f388b8045a000008ba800000c2fa010d00000000000000000000d4826fa4038b016654942000000dc31153c8e740000000003554c000033b6cc37500000000077e09d6bd
                else
                  0x2cbd00d0c09721922d0174400000000000001671c0000160b00b5504da43aea749280000000000b9907ae88b700cc400000287b88fdf00000000000000cef903d04584000000cc00
            else
              if i < 238 then
                if i < 237 then
                  0xa18e233f3f149022401d4cbb2000d98179164865181d000003e9400000d0110131802bb0176c601901ede31d5180fc000074af142f4207ac04a83a4040d3610c80b94979d443a74
                else
                  0xf16b00000091e0000003fe05e05d55c511c5a9a90000003561578c00002939c0000399c90ccb35485946804d2c0b8501119658777fecc0ac58c8005ea5e4a0a0f705b5c97ed
              else
                if i < 239 then
                  0x10c8000000000000000001fc3a5dc0e2ff6054d4c1c500ce089d4016b8d56e3dafc04651b7780000105c0056f03714049f01364419804028224c0000016cc04f1597f9303cda63d
                else
                  0x61360d25f0143800000356c03f97ab902565000000000125c421a6348608ce90598867c40534017ac0095c017723a10f9e40077814d50fb2d1e2812d20086c15f14000006800f544
        else
          if i < 248 then
            if i < 244 then
              if i < 242 then
                if i < 241 then
                  0x15ed0000012b6c00001acc4a51e0000005790d5b03e5a00000444900001c31803700000000001b79200000179839a181a840bbddd5c700000000002708000000000a0bd0193c0000
                else
                  0x1709128d08cd93d828422400db42eca02174f3db3e9a00474524141cf54b0243e4d6bf6874ec648dcf9a101025f98c04c0015eb02c0801ab00000f113000018e5a036f00277
              else
                if i < 243 then
                  0x13b6001650168828060000000000167a04cb18ae60000000000000000000000128b3000000000000004445041f8000005ee000000716400000fa4003f34ea780000000008f16
                else
                  0xea34e7c810aa8031475164043105370c28f3daccd0d4000000dd300000084a012a8e96b0dc501f2b017280b2d0d6be376305f54d96b00bd4c35013728086f04128125e2d4a01e74
            else
              if i < 246 then
                if i < 245 then
                  0x4310058dc84770a6472310805e30597c0000000008fba0000013a13e5d800001fd20000000c91aaaa357946650244500000000014351265c00000058b8046746a6d339c23d840392
                else
                  0x256c400000490001b500001f9060000003fb28884415b07620082e000000000306021c148ffa9ae0517cb41e3e2d85001f6073800553486a409fd5c441b64e23a4ce996036544133
              else
                if i < 247 then
                  0x19810000039e60048701788000064860f1460000008780267001260040000006f2fc0c3e037809cfc02741d4123d791aace292940000546f59b4b1362002c43038855f612fc814de
                else
                  0x3e871778f0138c0000000002ce600000a193022f076a700000000082f0c00000c32c00001fcce214a00000000000000ba6745fb8086a7e5f0f5ac17aac3d051560c00000f13c0000
          else
            if i < 252 then
              if i < 250 then
                if i < 249 then
                  0x7e590000000000000000001e17117fad9693143ec6c88425340ded2ba0417f104c2141d893a442cf43382c7ac705a288f8802409be7d34938131c631cc06753ad09c78c110300985
                else
                  0x1c98a000008fd5000002fcc0000014d500000440800598334002130000021eb41c7415094a6980a54c41be0241417ce01110416b683b4000010b9c000000000c657
              else
                if i < 251 then
                  0x18ea408583b00a26cc3d17c037810460000000000000000000000000000000000000000000000eb790000123b6055dc100d035200000719f800000972c15520d260082500000034e
                else
                  0x2af5c439d21d59ace031f340d8a0e924120a3ccf0a67100c0017fe9050c0ddb05bf417d10cd7410223445ddcc065c5cdac265940a49b3e3a8be0b6bff813c900000213c000001744
            else
              if i < 254 then
                if i < 253 then
                  0x16a0b15f84f51400000d7df00000000000a083e2200000000013878000000000f1460000003de000000000000004ac600000000024a08035c485b010c40b02981b91995c0567
                else
                  0x13b4416c20b0ba27b4605889a2c88e86210f02070807505c35d44a01284e73b23c2852e83d18c00000000000000591009932e474000002384167a1895d4609000011343000000000
              else
                if i < 255 then
                  0xcd1805d843a6c00007bac414d66045000001ebdc000000000039f25990026a6e89c4bed00c3047d733b68f1ca22de1dc3938a80e27800ffd00c93b1740dc300b4857cc0f818b8dd
                else
                  0x83d54c93d03540000000dcc04950242009df043f48e920d5243cb91bec0b3f63486c4e2803111458102dbc0bd72368c14d50094000004f140109b04e3800001f3d83d6e23d300000
private def hintShift (i : Nat) : Nat :=
  if i < 32 then
    if i < 16 then
      if i < 8 then
        if i < 4 then
          if i < 2 then
            if i < 1 then
              0x2410102080001c0010206000900008193026808500105800010087
            else
              0x101c000060c1060610380080c0090600000001810210001812800113
          else
            if i < 3 then
              0x3001200000110c0000502082810000580000c28c000460a0204498
            else
              0x1408404088060c0c005020860e0808104000400124001851000280
        else
          if i < 6 then
            if i < 5 then
              0x5c080020c100063c0811600183000c285101400c02181800008280
            else
              0x4003050604880062c302000000002084821a1800e040010c0a0c087
          else
            if i < 7 then
              0x4080080800c021c68008082011410e00120468e08001930014180
            else
              0x640000020000200042800038289080c40010000010464003080440d
      else
        if i < 12 then
          if i < 10 then
            if i < 9 then
              0x80000214403000600010080400a0010000024400038180030400300
            else
              0x60c1042018181040400000144070208184021c09108092000000180
          else
            if i < 11 then
              0x18101100c50000001000000007001c130020020210100080200882
            else
              0xa002000004080080c28100007090660b85000008704004000000109
        else
          if i < 14 then
            if i < 13 then
              0x20c0000d1e000050018008164c3000ebc0002008288001c013
            else
              0x21040800c041c00c000c10600000010e0000006103010a40383
          else
            if i < 15 then
              0xe0088600002840200080000400002040151a00200000c2011010682
            else
              0xa38000180c20354001810200781220c0800608001040c2020000000
    else
      if i < 24 then
        if i < 20 then
          if i < 18 then
            if i < 17 then
              0x80080e040050c102830228500000000004383901a101030808082
            else
              0x61028004040053a45005060800306140061800b0306240860200208
          else
            if i < 19 then
              0x9931e001000e182040c1408e1e2000f080c60106040000e0018a
            else
              0x1438500000030a0438481020060c002400002000800e001800020080
        else
          if i < 22 then
            if i < 21 then
              0x80848a0a0418300340061e003000800186020020040241280e00682
            else
              0x300011c080090a1c000021028024100003000005000c0000c38302
          else
            if i < 23 then
              0x1a00f94002810c0404190020c02e060450800dc98a1e04c010204100
            else
              0x608602020c08014000000e0418404000000400000029418a0604813
      else
        if i < 28 then
          if i < 26 then
            if i < 25 then
              0x12007000204107004418002080060214281261409500006810040e81
            else
              0x14003811e285801e001800200000382c101040cc010c280850a08085
          else
            if i < 27 then
              0xc6020c0c58b00140833e005010018300005c09300000820000000
            else
              0x1414c01000028c121c200040088100042b80014080000c0850000084
        else
          if i < 30 then
            if i < 29 then
              0xa002020008180162411f16000180000583000000318340030074300
            else
              0x1214086080000c1600300082c5101628088040c00b0408b01120c000
          else
            if i < 31 then
              0x22142951e30106160018410040020004000201c4800638a033804000
            else
              0xc00930240bc0044300001c02300405010e0c2120000482040401b
  else
    if i < 48 then
      if i < 40 then
        if i < 36 then
          if i < 34 then
            if i < 33 then
              0x60ce09026810800381890000a0d0800005040c60418040001424002
            else
              0x201c5040e7c8050c000000c002860604005260058106180011004199
          else
            if i < 35 then
              0xa0000d002018306082021c0c4111804583020820302801803258101
            else
              0x8005041e001800a1008400503000078001080000d0e482020200980
        else
          if i < 38 then
            if i < 37 then
              0xc806241028100001000010185080c2830400081000800e0818003
            else
              0x80808e001801210000830014201481000802003b7000028c0614b05
          else
            if i < 39 then
              0x20c802080801218082000448402101010c3218f810a0c4001e36181
            else
              0xd1f0a0000008540060c1000d0c1890002040943a043870028600
      else
        if i < 44 then
          if i < 42 then
            if i < 41 then
              0x180010804000000c00a0e10103060809706201801a040010024619
            else
              0x65460022044020e38103003c70d240950e02a418204a01020800501
          else
            if i < 43 then
              0x1880041850d10380070630302060440c0004800061c3a40424282
            else
              0x2702010c0000402ac680160829600203860004f03040009a00083a0
        else
          if i < 46 then
            if i < 45 then
              0xe0430006383872a0401330008150608606120c084080440b2208300
            else
              0x8049810a001013a182810678e81000c00008240121a280030e10b0a
          else
            if i < 47 then
              0x1048a0a4c080083c4801e3c305000800000046806604282062099d
            else
              0x12202003894011340c18414c800022001000c8cc86021c3891890705
    else
      if i < 56 then
        if i < 52 then
          if i < 50 then
            if i < 49 then
              0x180c4050410200023c181000c080023c005000418202140031ed8008
            else
              0x16003000c9028104102b50a301833601086061500c0e10308980c784
          else
            if i < 51 then
              0x81020110101070c001000c60100000c01f00140050400280002010c
            else
              0x2600020a38004000000200bc1010204d00144ce0002002881c04580
        else
          if i < 54 then
            if i < 53 then
              0xe2000a02001016c00507061c085000012304000052c1818c0a000c1
            else
              0x40010308b408328040010010003047d106020410130001080000d81
          else
            if i < 55 then
              0x1a2cb0a181840f280008d1a0000e1a64001002028210980220e08118
            else
              0x6181122a1008ec20438004685080c5008b120c8320609084020408d
      else
        if i < 60 then
          if i < 58 then
            if i < 57 then
              0x600001180411d3412086260038702100880048a1b0820000005488a
            else
              0x1008101000820b1c8818028041801222a90140801a0010d843a04000
          else
            if i < 59 then
              0x910e0048002000540c04a010a08081124d211163c1b10e0c991
            else
              0x80810e04d012c34185383860010212990040013060490f004160d
        else
          if i < 62 then
            if i < 61 then
              0x126c4940a0080710445110c001072430081001810e1000822000c185
            else
              0x8282000428893320018300140823c514a1001c29b0c5000a0208106
          else
            if i < 63 then
              0x5004382043c08000181821670b8702000811600a020200110005c00e
            else
              0x80834c00180060080824510002604e05004c38018c4298082003a

private def packedLookup (bank : Nat → Nat) (width i : Nat) : Nat :=
  fld (bank (i / 32)) width (i % 32)

private def hintRecipe (i : Nat) : Nat :=
  if i < 9 then
    if i < 4 then
      if i < 2 then
        if i < 1 then
          0x118000000008800000000420000000020000000000f800000000740000000038000000001a000000000c80000000060000000002e0000000016000000000a800000000500000000026000000001200000000088000000003c000000001c000000000c00000000058000000002800000000120000000008000000000380000000018000000000a000000000400000000018000000000800000000020000000000
        else
          0x908300000048414000002420800000121030000009081000000484040000024200000000e106000000708280000038410000001c206000000e102000000708080000038400000001420c000000a10500000050820000002840c0000014204000000a101000000508000000018418000000c20a0000006104000000308180000018408000000c2020000006100000000108080000008400000000004a0000000024
      else
        if i < 3 then
          0x4208480000210418000010820a00000841000000040892800002044600000102222000008110800000408838000020441000001022020000081100000004008000000104490000008222e000004110f000002088700000104420000008220e00000411060000020882800001044100000082206000004110200000208808000010440000000802000000016104000000b08180000058408000002c2020000016100
        else
          0x6208000000304444000018222000000c110c000006088300000304404000018220000000c0115000006008980000300448000018021400000c0109000006008280000300400000010a22a0000085113000004288880000214410000010a20600000851020000042880800002144000000108244000008411f000004208f0000021046c0000108224000008410f0000042087000002104300000108216000008410a
    else
      if i < 6 then
        if i < 5 then
          0x80880000004004540000200226000010011200000800860000040041800002002060000100102000008008000000324410000019220600000c9102000006488080000324400000019020c00000c810500000640820000032040c000019020400000c8101000006408000000314410000018a20600000c5102000006288080000314400000018823e00000c4114000006208980000310418000018820a00000c4104
        else
          0x8608000000424410000021220600001091020000084880800004244000000210210000010810700000840830000042041400002102080000108103000008408100000420400000020a23e0000105111000008288800000414410000020a20600001051020000082880800004144000000208244000010410600000820828000041041000002082040000104101000008208000000404428000020220a0000101101
      else
        if i < 7 then
          0xa4081800005204080000290200000014510400000a288180000514408000028a202000014510000000a20840000051041c0000288208000014410300000a2080000005044040000282200000014010300000a0081000005004040000280200000010d106000008688280000434410000021a206000010d102000008688080000434400000021820c000010c10500000860820000043040c0000218204000010c101
        else
          if i < 8 then
            0xc05100000020588000001024400000080e20000004051000000201880000002a2208000015110300000a88810000054440400002a2200000015010400000a80818000054040800002a0202000015010000000a68820000053440c000029a204000014d10100000a6880000005304100000298206000014c10200000a6080800005304000000292208000014910300000a48810000052440400002922000000148104
          else
            0x19009100000c8038800006400c40000320022000010aa21000008510480c004288240400211002060010860102800814208100040a0040000204c820400082a210200041310810000d2a2400000695020000034a69000001a530800000d280400000690d20000034861000001a410800000d19040000048162000001c0b1000000e048800000502c40000028122000001407100000060588000003024400000180e200
  else
    if i < 14 then
      if i < 11 then
        if i < 10 then
          0x210a2102001082108180082a8040000414c82000020a209020010510480c008228040000410162000020809100001040388000082014400004100220000202a0100001014108000080990400003214420300190a2100000c850080c0064280404003214020100190a0100000c8410808006420840200321042000019080101800c8400808006420040000320842050019020901800c810480800640824000032016200
        else
          0x2908290f0014840481400a418a43600520c120600290209030014810481400a2a8040000515042000028a801098014540083400a299040000514c02150028a209010014443481800a221a40a005050420000282641000014131083400a0908424005048420600282421028014104881800a081c40a005001620000280091000014003880000a0014400005000620000218a01000010c410800008619040400430c8200
      else
        if i < 12 then
          0x302091020018104880c00c0824404006041220000300a89000018051480000a8aa04000054540200002a2821000015132080000a82984000054144204002a0a01000015043080000a82104080054104200002a0641000015030484000a818240c005404120600298a01000014c43080000a620a420005310420000298809028014c32080c00a6190400005304120500292409020014843481800a421a40a005210521f
        else
          if i < 13 then
            0x30aa01010018550080000c2a1840000615082040030a841000018540080c00c299040600614c82020030a641000018505881000c282c40600614162000030a091010018504880400c2824400006115120400308a89018018454480800c22a2400006110120000302a81000018153080000c0a90400006050c20000302841000018141080000c09904000060416204003020b1018018105880800c082c4020060416200
          else
            0x318429000018c20480400c6102400006301620000318091000018c02880000c4aa0400006254c20000312a21020018951080000c4a80400006250c20000312821000018940080000c498840000624c0200003120b1000018904881000c4824400006240e20300312071010018903880400c481c400006215120400310a89018018854480800c42a2400006214d20000310869000018554080000c2a984000061548200
    else
      if i < 16 then
        if i < 15 then
          0x31aa41000018d51082000c6a8840000635402000031a841040018d42080000c6a0840000635002000031a0b1000018d04880000c62a2408006315120300318a89010018c54480400c62a2400006314920400318a49018018c52480000c628a402006314520000318a09000018c50080000c6212404006310920000318829020018c41480000c6208400006310120100318809000018c21480c00c610a4040063085201
        else
          0x322601000019105880000c881c400006414d20400320a69018019053480800c829a402006414d20000320a49020019052480c00c8292400006414520100320a29000019050480000c828040000640c920000320641000019031480000c8182400006408520100320429000019020481c00c8102408006408120000320209038019010481000c80824060064041202003200b1000019003880000c800c4000063550200
      else
        if i < 17 then
          0x328861000019442480800ca212400006510520400328829000019441080000ca202402006510120000328801000019432480000ca19040000650c520000328609000019421480000ca10240e006508120400328409008019420480000ca08240e006504120400328209018019410480800ca024400006500e20000328011000019153080000c8a90400006454420000322a01008019150080000c899040000644c4200
        else
          if i < 18 then
            0xc4a888218062500500c0310c22a26018860151300c4280a898062104544c030ac62806018550012300c0b18821805418c544c02a0a62186014821041306a410820982c1181058c0190c2824600c86041630064208a01800019543080000caa1040000655042010032a821000019540080000ca99040000654c42000032a601000019504880000ca81c400006510d20400328869018019443480800ca21a402006510d200
          else
            0x1945010d300ca20886980650c8434c032820a0a609905014d300c8208a6980640c8534c032040a926098d32150300c6310a898063184544c0318c02a26018c50151300c6208a8980630c8544c03186428a6018c32101300c6102a498263041414c13182090a6078c10485302

private def salt (s : Nat) (ws : List Nat) : Nat :=
  (hz 0 ws + s * 2654435761) &&& 4294967295

private def hintFor (s : Nat) (ws : List Nat) : Nat :=
  let h := salt s ws
  let delta := packedLookup hintShift 7 (h &&& 2047)
  let slot := ((h >>> 11) + delta) &&& 8191
  let word := packedLookup hintData 18 slot
  if word != 0 && (word &&& 255) == (h >>> 24) then packedLookup hintRecipe 41 ((word >>> 8) - 1) else 255

private def projectCut (s : Nat) (ws : List Nat) : Bool :=
  let hint := hintFor s ws
  let index := hint &&& 255
  if h : index < cutData.size then
    let entry := cutData[index]
    checkCutEntry entry.1 entry.2.1 entry.2.2 s ws hint
  else false

private theorem projectCut_no {s : Nat} {ws : List Nat}
    (hr : RunD domain (target &&& domain) s ws) : projectCut s ws = false := by
  unfold projectCut
  dsimp only
  split
  · rename_i hi
    have hv := cutData_ok ⟨_, hi⟩
    apply Bool.eq_false_of_not_eq_true
    intro he
    exact checkCutEntry_sound hv.1 hv.2.1 rfl hv.2.2.1 hv.2.2.2 _ he hr
  · rfl

private def recipeData : Array Nat := #[0x4d0ee6cb67000005faff268f22d16b29a7a4f0e60001815b0d0001426b25268ee4f0fe222a6268f1608b20a8f22d0fe17a310783f238357cbe706bb9,
  0x7936269ed0793512093078ee0d80e07bb94f00e0786d148a70796d07836178352986e67b3f1db4607be126a011686e0db1e0000c4f1e63e1f306c09,
  0x7bb60d89607b29078ed0798d81c0f4f27b000030785507a7a298ee06837000046e0354db8107a99769122680d0d8f23186e1d8f2068b61188f069d1,
  0x768e63f00e839353e8ee3211207c0d2680e2986d079f12693707b01121350db624f0564880d1f18d0d9560001026aad07afd159350aa0236912,
  0x1d80e07c09078011b8561d8da07b2500000502830000006a4106a7973245000001186e460566614559acf783c3000002686d069350a80e2d056069ed,
  0x368fe0686d000004f0f24f24a079d11f21576bb7120ed00000068ee4f0c661935123b90000060b074f34e06b8106945429352d27a0798e60b817c86e,
  0x318ee1d8ef41a0f000006093600000608ee731350696a00008000000000007a15609454f0ee000004da6f0000007a7d0000007b0907b8106936168b7,
  0x682d00000268712512b0000074ba707c293180e1202d8542b078f2490f21f135663331206d16a7a000003e80e0db7a000000d86f06905068551d806,
  0x7a0d4f3aa4f022178f107819000000680d620f2158356086e000001f03500000768ee0d8ee2d2a61f16d1598d000000794506a7a3198f078350686e,
  0x123a126a7a321b6609561dbc6078f1730352686e06b250786e7318d0000000000168f2489dd1d85617b0106a2d26b2907956768fe168ee07b0d2994f,
  0x680e5a9357d3eb2a153601350da7a000002190f0000031a7a1227960a7a122010782d07a45069561daa60000026c093b8563205676aa60698907ba1,
  0x340ee06ba17685600000]

private def recipeShift : Array Nat := #[0x5800500706010180400808080f0580400000180402000701c0400,
  0x58040c14910182c000f03c471b009301a0d8b80624040d0000414,
  0x10303a09204f410000ace421330001e600d9280e460501084000f,
  0xad15ca7d000811]

private def heads3 : Array Nat := #[0x2ff0]

private def codes3 : Array Nat := #[0x1f586b002cc86e001dfd1e0]

private def heads4 : Array Nat := #[0x401c70]

private def codes4 : Array Nat := #[0x8bf93e4e0159adca2e058808017fe8030803bb6a60b88da45c89f0786e104df8077e5804fbcbf18a0c16ca3802fdd801ca3803892c44fedbc]

private def heads5 : Array Nat := #[0x1c71]

private def codes5 : Array Nat := #[0x4ca0f16a800183fb800394858008bea3e58038808024928005e0a88980118f01dfffeef10190c880800cc9f2e0f812804fdf8813fffe149280648132800e80359e3ad4e14a983f8047c8e208948707ecfd53fefc4fe0870feff97b8017b6c323ffc403ddf902be26d0019c9bf90fdd80148785219003faeb2d8104fc4fe0806480b820818013c40196c980018fff08]

private def heads6 : Array Nat := #[0x1c2ca2a6c000023c93e4000000007f]

private def codes6 : Array Nat := #[0x29862b98039de321fe0e9018f0200ee009802180401bdfdf0fd0cc0496b503c9de668003b98e219019e407be8504108bfc27f4842491f8082a8a03c2eb13831ff38d16f401fc200ee0098021804003c1cb01fd02ff2039a013bacc07f682048007feed249082039f0ee0068024c002a2889a19a203830dfc1c800680268b2af5388213870bd602a404fc, 0x198c5807bffd05fda8604c6fa2fb98602bfd0828c01adc7fed318808013fffa7c8080688082248084348080108efa038208a8b101dfb7c6f004effc8cf902cfdbe08002b0e8938b01d08080800afae7a9a931800fb2c347801fb3870208fe188103815efe038204ff039f10e028804007fff72bacc01f95ed30c395158020d08003be8507cefb2ffe018711fc2dff02fe379a8220b58907edfd11fc27ee830fc7f9598023bd8002be07c21f8e46f20fc483, 0xfcac0808083019080808410c7fff934808160ec8fc3dba34cc7fedf0183c0a5a102cc9fd9fe]

private def heads7 : Array Nat := #[0x20656296a611908b74f063023c00421a47c00cd22fd002accbcc007e12fe000e408f40000007f]

private def codes7 : Array Nat := #[0x10809028a0b00bffe233faee4e81d00180018004801180028c740780038003800780107003a00de00a800280018001800180018004800d800e800480088501fb07800d80058002800280058001800a800183018776038006c0400480038605fa028006800980200ae005800280018005800380028006800d804001c0, 0x400395c3099436f813bff60984780b8003801013f404fc200ee010aac017afc21008f007800b820c959a17cfe8100ff00b8203e58609803e802bd6c003e2b81007fff8078813fa048bae03dbc1100cf110038203fc01a00ee00b801180068008c007bfb111801a840ffc0bcc872017e021804007c6e039a01fbfba0c8b8414809c14fe10a0a2, 0x10f2089e39a00ef6c2398c17effe13f5f4098437b807d9d01bcdf32186780e9018f0200ee00980218040038bc1048a82098412f90d810fe08a780e801010f214fe028002801880088008804013afbe1007d4f108b9ff178e0bbff4098412f90880058120de07bfa9780e9019900ee02a8040039ec8780e9016f401fc200ee00980, 0x6810dff2b8d1391f116884780780e9016f401fc200ee02ac0038bc1048a82098412f90d8103859e24e1088006830dfd018003df21028105be1ed02020101004981cd8068002e005e00b8018800388e2549e2b96e45fbc26c107a2977811f50cfd07bd8833fe1017a8f417fd06830dfd01800681248e1af2159e02fcde4286, 0x149e61118010a48f02e8f5478005fd248e13a1fc5df8100b92ac03db802580168832f81590279038e0028002bfe00cefe5248b10aab102c1ff08c9c2248e0f9ed063a103ee9f03d6e414fe248e07c6f417bafd0f800d801a820afe1080048201fe08821efe100ff00d802a820ecbbd0cdcc81ffa17be03d9d008979404808007fffd0fcee3098401980bfee8019811e50cfd, 0xffff140808314809c019edfbeac089e10e028804003beba178e37e982089e39a043c6d20ee02ac020809e018ee3d5b404aab133c6ef39a00fc6b12017e021804033c1c504fc2039a00bc6e239a013fcdd03bf0fabc49d118c3480810fbcaabf64809001cfabc4b4029c39a00bc6e739a027c1be059c39a00bc6e239a013fcdd03bf3ff7c695200ee02ac008809c01cfebc6c539a014809c3080808251d7fffd07c7eec1bf0bf0c0, 0x20101038898008808007e59511bc34808109a00c8082028fbff6a14dabc089188c13f4059c39a067c6e254b99e27add210f2089e39a02bfffd33b1d00d810382059c39a00fc6d139a033c1c5059c39a00bc6e239a013fcdd03bf4dbfc6be7bd7e80f88199039a023c1c8059c39a03bc1cc059c39a04fc6d439a014809c039ecbc6a3201480873c80880fffd12034808120b5ff03bf02cebbffe224808407fff9, 0x200ee009802180404cbfdf9f0fffd2a10182a8cdfe4002bdb6c1c05e800e9018f0200ee009802180401ee1c01c802186019836a057d7d8199039a00f9fba6ca7a21bd8de0e9019900ee02a804037ffc0404bc6c62017e021804003d5c837f1a039a064809003cedfbea91dcca0de18808013fffa0bbfb670c0ca67bfaa01981ee217be09a023c0c411e10d8117be09a003d2b90d81, 0x2f88080388090]

private def heads8 : Array Nat := #[0x1ba56dec1177f4310bd9585dbc5c04fe00007f]

private def codes8 : Array Nat := #[0x880800480800880800ff7c008c063ffc0402df8c003800480098001804040038005800680018002800b800380088002800380088101ff03800a800280098409fc0580098101ff048408fc0380028101807f028003827e04801e8001801004f8028001f807800b8201fe0480068003800680200ae00c80048008800180, 0x6f01020f010301007deb01007e5f501fc200ee0098021804033c1c502fc0280200ee0098021804003d5be07f184200ee0028007802180400bc6bc200ee02ac007cde0028003e02001e02001e020078010e02007e020038001e12002df20202017ffe00fd5c00c80902ab007d7c0078007801a80, 0x2a00ee02a80402b9fc00ce080023e02279eca780e9010f207fe200ee002800780218040239fc40e9003f10d81038202fc0280200ee00280078021804003adc803f10d817e028402fc02802007e007801001f0078021804003ffc14027ffbf400bb1d102ff0809fa038202fc01f01010100ee0, 0x402bc6c0201097e803f6f813878a0cfe08800c80188409fc0e801003f10d81038202fc0280200ce002800280078019800880400f9fb803f6860984780e9013f402fc0280200ee00980218040339ec6780e9018f0200ee009802180401f9fd0279038e04003d5c00ff180041c041497de07b7820984780e9013f4, 0x24aac00ac1c01480805e800e9018f0200ee0098021804016c1c0168804fa4286780e9010f2089e0ee00280288040039fc003a380158804fa02fe0280088008800c8005801384098478200de01003f10d817e028402fc0280200ce002804001c0078020202018a0088040039fc00e801019900ce00280, 0x4012c1c05e800e9003f514fb200ee009802180400f9fc004bf8402e2fc10ec902793f016886ef82017e02180400fc6e006fae00185802017e021804006c1c030802e800e801018f0200ee02ac016b9c307fe168825fa2186780e9018f0200ee009802180400fadcf]

private def heads9 : Array Nat := #[0x7f]

private def codes9 : Array Nat := #[0x148006800280068116ff068002800180158804fa0cfe08800c8018840984780e801003f10d81038202fc0280200ce0028002800780198008804003c0]

private def heads10 : Array Nat := #[0x7f]

private def codes10 : Array Nat := #[0x0]

private def stateCount : Nat → Nat
  | 3 => 4
  | 4 => 19
  | 5 => 50
  | 6 => 137
  | 7 => 515
  | 8 => 373
  | 9 => 33
  | 10 => 1
  | _ => 0

private def headWidth : Nat → Nat
  | 3 => 24
  | 4 => 33
  | 5 => 33
  | 6 => 42
  | 7 => 34
  | 8 => 25
  | 9 => 16
  | 10 => 7
  | _ => 0

private def headArray : Nat → Array Nat
  | 3 => heads3
  | 4 => heads4
  | 5 => heads5
  | 6 => heads6
  | 7 => heads7
  | 8 => heads8
  | 9 => heads9
  | 10 => heads10
  | _ => #[]

private def codeArray : Nat → Array Nat
  | 3 => codes3
  | 4 => codes4
  | 5 => codes5
  | 6 => codes6
  | 7 => codes7
  | 8 => codes8
  | 9 => codes9
  | 10 => codes10
  | _ => #[]

private def packedAt (arr : Array Nat) (width block index : Nat) : Nat :=
  fld (arr[index / block]!) width (index % block)

private def recipeHash (seed w : Nat) : Nat :=
  ((w ^^^ (w >>> (31 + seed))) * (11400714819323198485 + seed * 2)) % 18446744073709551557

private def wireSlot (w : Nat) : Nat :=
  let h := recipeHash 4 w
  let step := packedAt recipeShift 9 24 (h % 79)
  if step ≥ 269 then step - 269 else
    (recipeHash 5 w + step * (1 + h % (269 - 1))) % 269

private def wireValue : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, slot =>
    let recipe := packedAt recipeData 20 24 slot
    let a := fld (recipe >>> 2) 9 0
    let b := fld (recipe >>> 2) 9 1
    match recipe &&& 3 with
    | 0 => roots.getD a 0
    | 1 => andD domain (wireValue fuel a) (wireValue fuel b)
    | 2 => orD domain (wireValue fuel a) (wireValue fuel b)
    | _ => negD domain (wireValue fuel a)

private def codeWires : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, code =>
    if code = 0 then [] else
      let i := (code &&& 511) - 1
      wireValue 10 i :: codeWires fuel (code >>> 9)

private def keyOf (ws : List Nat) : Nat :=
  let selected := (List.range 7).foldl (fun acc i =>
    if ws.contains (roots.getD i 0) then acc ||| (1 <<< i) else acc) 0
  let gen := (ws.filter fun w => !roots.contains w).map wireSlot
  let ordered := gen.insertionSort (· ≤ ·)
  selected ||| (ordered.foldr (fun i acc => (i + 1) ||| (acc <<< 9)) 0 <<< 7)

private def readDelta : Nat → Nat → Nat × Nat
  | 0, data => (0, data)
  | fuel + 1, data =>
    let v := data &&& 127
    let next := data >>> 8
    if data.testBit 7 then
      let (r, tail) := readDelta fuel next
      (v + 128 * r, tail)
    else (v, next)

private def advanceCode : Nat → Nat → Nat → Nat
  | 0, key, _ => key
  | offset + 1, key, packed =>
    let (delta, rest) := readDelta 24 packed
    advanceCode offset (key + delta) rest

private def seekCode (goal : Nat) : Nat → Nat → Nat → Nat → Option Nat
  | 0, _, _, _ => none
  | count + 1, key, packed, i =>
    if key == goal then some i
    else if goal < key then none
    else
      let (delta, rest) := readDelta 24 packed
      seekCode goal count (key + delta) rest (i + 1)

private def headCode (s i : Nat) : Nat := packedAt (headArray s) (headWidth s) 16 i

private def stateAt (s i : Nat) : List Nat :=
  let block := i / 64
  let key := advanceCode (i % 64) (headCode s block) ((codeArray s)[block]!)
  let liveRoots := (List.range 7).filterMap (fun j => if key.testBit j then some (roots.getD j 0) else none)
  liveRoots ++ codeWires 10 (key >>> 7)

private def codeIndex (s key : Nat) : Option Nat :=
  if stateCount s = 0 then none
  else
    let block := bsr (headCode s) key 18 0 ((stateCount s + 63) / 64)
    let start := block * 64
    seekCode key (min 64 (stateCount s - start)) (headCode s block) ((codeArray s)[block]!) start

private def known (s : Nat) (ws : List Nat) : Bool :=
  match codeIndex s (keyOf ws) with
  | none => false
  | some i => decide (i < stateCount s) && ws.isPerm (stateAt s i)

private theorem known_row {s : Nat} {ws : List Nat} (h : known s ws = true) :
    ∃ i, i < stateCount s ∧ ws.Perm (stateAt s i) := by
  cases he : codeIndex s (keyOf ws) with
  | none => simp [known, he] at h
  | some i =>
    simp only [known, he, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨i, h.1, List.isPerm_iff.1 h.2⟩

private def escapes (s : Nat) (ws : List Nat) : Bool :=
  if s = 0 then ws == [target &&& domain] else !projectCut s ws && !known s ws

private def caseClosed : Nat → Nat → Bool
  | 0, i => stateAt 0 i != [target &&& domain]
  | s + 1, i =>
    let ws := stateAt (s + 1) i
    !(nextD_cov domain (maskP pairs.length) s (s + 2 - ws.length)
      (ws.map (decorate pairs)) (fun zs => escapes s (zs.map Prod.fst)))

private def layerBlock (s n i : Nat) : Bool := span (caseClosed s) n i

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c3_0 : layerBlock 3 4 0 = true := by decide +kernel

private theorem layer3 : ∀ i, 0 ≤ i → i < stateCount 3 → caseClosed 3 i = true :=
  (span_ok c3_0)

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c4_0 : layerBlock 4 4 0 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c4_4 : layerBlock 4 4 4 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c4_8 : layerBlock 4 4 8 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c4_12 : layerBlock 4 4 12 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c4_16 : layerBlock 4 3 16 = true := by decide +kernel

private theorem layer4 : ∀ i, 0 ≤ i → i < stateCount 4 → caseClosed 4 i = true :=
  (range_split (range_split (span_ok c4_0) (span_ok c4_4)) (range_split (span_ok c4_8) (range_split (span_ok c4_12) (span_ok c4_16))))

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c5_0 : layerBlock 5 4 0 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c5_4 : layerBlock 5 4 4 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c5_8 : layerBlock 5 4 8 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c5_12 : layerBlock 5 4 12 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c5_16 : layerBlock 5 4 16 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c5_20 : layerBlock 5 4 20 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c5_24 : layerBlock 5 4 24 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c5_28 : layerBlock 5 4 28 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c5_32 : layerBlock 5 4 32 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c5_36 : layerBlock 5 4 36 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c5_40 : layerBlock 5 4 40 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c5_44 : layerBlock 5 4 44 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c5_48 : layerBlock 5 2 48 = true := by decide +kernel

private theorem layer5 : ∀ i, 0 ≤ i → i < stateCount 5 → caseClosed 5 i = true :=
  (range_split (range_split (range_split (span_ok c5_0) (range_split (span_ok c5_4) (span_ok c5_8))) (range_split (span_ok c5_12) (range_split (span_ok c5_16) (span_ok c5_20)))) (range_split (range_split (span_ok c5_24) (range_split (span_ok c5_28) (span_ok c5_32))) (range_split (range_split (span_ok c5_36) (span_ok c5_40)) (range_split (span_ok c5_44) (span_ok c5_48)))))

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_0 : layerBlock 6 4 0 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_4 : layerBlock 6 4 4 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_8 : layerBlock 6 4 8 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_12 : layerBlock 6 4 12 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_16 : layerBlock 6 4 16 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_20 : layerBlock 6 4 20 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_24 : layerBlock 6 4 24 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_28 : layerBlock 6 4 28 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_32 : layerBlock 6 4 32 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_36 : layerBlock 6 4 36 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_40 : layerBlock 6 4 40 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_44 : layerBlock 6 4 44 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_48 : layerBlock 6 4 48 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_52 : layerBlock 6 4 52 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_56 : layerBlock 6 4 56 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_60 : layerBlock 6 4 60 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_64 : layerBlock 6 4 64 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_68 : layerBlock 6 4 68 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_72 : layerBlock 6 4 72 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_76 : layerBlock 6 4 76 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_80 : layerBlock 6 4 80 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_84 : layerBlock 6 4 84 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_88 : layerBlock 6 4 88 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_92 : layerBlock 6 4 92 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_96 : layerBlock 6 4 96 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_100 : layerBlock 6 4 100 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_104 : layerBlock 6 4 104 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_108 : layerBlock 6 4 108 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_112 : layerBlock 6 4 112 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_116 : layerBlock 6 4 116 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_120 : layerBlock 6 4 120 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_124 : layerBlock 6 4 124 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_128 : layerBlock 6 4 128 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_132 : layerBlock 6 4 132 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_136 : layerBlock 6 1 136 = true := by decide +kernel

private theorem layer6 : ∀ i, 0 ≤ i → i < stateCount 6 → caseClosed 6 i = true :=
  (range_split (range_split (range_split (range_split (range_split (span_ok c6_0) (span_ok c6_4)) (range_split (span_ok c6_8) (span_ok c6_12))) (range_split (range_split (span_ok c6_16) (span_ok c6_20)) (range_split (span_ok c6_24) (span_ok c6_28)))) (range_split (range_split (range_split (span_ok c6_32) (span_ok c6_36)) (range_split (span_ok c6_40) (span_ok c6_44))) (range_split (range_split (span_ok c6_48) (span_ok c6_52)) (range_split (span_ok c6_56) (range_split (span_ok c6_60) (span_ok c6_64)))))) (range_split (range_split (range_split (range_split (span_ok c6_68) (span_ok c6_72)) (range_split (span_ok c6_76) (span_ok c6_80))) (range_split (range_split (span_ok c6_84) (span_ok c6_88)) (range_split (span_ok c6_92) (range_split (span_ok c6_96) (span_ok c6_100))))) (range_split (range_split (range_split (span_ok c6_104) (span_ok c6_108)) (range_split (span_ok c6_112) (span_ok c6_116))) (range_split (range_split (span_ok c6_120) (span_ok c6_124)) (range_split (span_ok c6_128) (range_split (span_ok c6_132) (span_ok c6_136)))))))

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_0 : layerBlock 7 1 0 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_1 : layerBlock 7 1 1 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_2 : layerBlock 7 1 2 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_3 : layerBlock 7 1 3 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_4 : layerBlock 7 1 4 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_5 : layerBlock 7 1 5 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_6 : layerBlock 7 1 6 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_7 : layerBlock 7 1 7 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_8 : layerBlock 7 1 8 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_9 : layerBlock 7 1 9 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_10 : layerBlock 7 1 10 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_11 : layerBlock 7 1 11 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_12 : layerBlock 7 1 12 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_13 : layerBlock 7 1 13 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_14 : layerBlock 7 1 14 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_15 : layerBlock 7 1 15 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_16 : layerBlock 7 1 16 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_17 : layerBlock 7 1 17 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_18 : layerBlock 7 1 18 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_19 : layerBlock 7 1 19 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_20 : layerBlock 7 1 20 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_21 : layerBlock 7 1 21 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_22 : layerBlock 7 1 22 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_23 : layerBlock 7 1 23 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_24 : layerBlock 7 1 24 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_25 : layerBlock 7 1 25 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_26 : layerBlock 7 1 26 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_27 : layerBlock 7 1 27 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_28 : layerBlock 7 1 28 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_29 : layerBlock 7 1 29 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_30 : layerBlock 7 1 30 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_31 : layerBlock 7 1 31 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_32 : layerBlock 7 1 32 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_33 : layerBlock 7 1 33 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_34 : layerBlock 7 1 34 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_35 : layerBlock 7 1 35 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_36 : layerBlock 7 1 36 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_37 : layerBlock 7 1 37 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_38 : layerBlock 7 1 38 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_39 : layerBlock 7 1 39 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_40 : layerBlock 7 1 40 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_41 : layerBlock 7 1 41 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_42 : layerBlock 7 1 42 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_43 : layerBlock 7 1 43 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_44 : layerBlock 7 1 44 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_45 : layerBlock 7 1 45 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_46 : layerBlock 7 1 46 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_47 : layerBlock 7 1 47 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_48 : layerBlock 7 1 48 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_49 : layerBlock 7 1 49 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_50 : layerBlock 7 1 50 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_51 : layerBlock 7 1 51 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_52 : layerBlock 7 1 52 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_53 : layerBlock 7 1 53 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_54 : layerBlock 7 1 54 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_55 : layerBlock 7 1 55 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_56 : layerBlock 7 1 56 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_57 : layerBlock 7 1 57 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_58 : layerBlock 7 1 58 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_59 : layerBlock 7 1 59 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_60 : layerBlock 7 1 60 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_61 : layerBlock 7 1 61 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_62 : layerBlock 7 1 62 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_63 : layerBlock 7 1 63 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_64 : layerBlock 7 1 64 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_65 : layerBlock 7 1 65 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_66 : layerBlock 7 1 66 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_67 : layerBlock 7 1 67 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_68 : layerBlock 7 1 68 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_69 : layerBlock 7 1 69 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_70 : layerBlock 7 1 70 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_71 : layerBlock 7 1 71 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_72 : layerBlock 7 1 72 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_73 : layerBlock 7 1 73 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_74 : layerBlock 7 1 74 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_75 : layerBlock 7 1 75 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_76 : layerBlock 7 1 76 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_77 : layerBlock 7 1 77 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_78 : layerBlock 7 1 78 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_79 : layerBlock 7 1 79 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_80 : layerBlock 7 1 80 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_81 : layerBlock 7 1 81 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_82 : layerBlock 7 1 82 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_83 : layerBlock 7 1 83 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_84 : layerBlock 7 1 84 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_85 : layerBlock 7 1 85 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_86 : layerBlock 7 1 86 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_87 : layerBlock 7 1 87 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_88 : layerBlock 7 1 88 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_89 : layerBlock 7 1 89 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_90 : layerBlock 7 1 90 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_91 : layerBlock 7 1 91 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_92 : layerBlock 7 1 92 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_93 : layerBlock 7 1 93 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_94 : layerBlock 7 1 94 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_95 : layerBlock 7 1 95 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_96 : layerBlock 7 1 96 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_97 : layerBlock 7 1 97 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_98 : layerBlock 7 1 98 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_99 : layerBlock 7 1 99 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_100 : layerBlock 7 1 100 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_101 : layerBlock 7 1 101 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_102 : layerBlock 7 1 102 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_103 : layerBlock 7 1 103 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_104 : layerBlock 7 1 104 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_105 : layerBlock 7 1 105 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_106 : layerBlock 7 1 106 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_107 : layerBlock 7 1 107 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_108 : layerBlock 7 1 108 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_109 : layerBlock 7 1 109 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_110 : layerBlock 7 1 110 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_111 : layerBlock 7 1 111 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_112 : layerBlock 7 1 112 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_113 : layerBlock 7 1 113 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_114 : layerBlock 7 1 114 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_115 : layerBlock 7 1 115 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_116 : layerBlock 7 1 116 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_117 : layerBlock 7 1 117 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_118 : layerBlock 7 1 118 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_119 : layerBlock 7 1 119 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_120 : layerBlock 7 1 120 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_121 : layerBlock 7 1 121 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_122 : layerBlock 7 1 122 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_123 : layerBlock 7 1 123 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_124 : layerBlock 7 1 124 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_125 : layerBlock 7 1 125 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_126 : layerBlock 7 1 126 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_127 : layerBlock 7 1 127 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_128 : layerBlock 7 1 128 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_129 : layerBlock 7 1 129 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_130 : layerBlock 7 1 130 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_131 : layerBlock 7 1 131 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_132 : layerBlock 7 1 132 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_133 : layerBlock 7 1 133 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_134 : layerBlock 7 1 134 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_135 : layerBlock 7 1 135 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_136 : layerBlock 7 1 136 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_137 : layerBlock 7 1 137 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_138 : layerBlock 7 1 138 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_139 : layerBlock 7 1 139 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_140 : layerBlock 7 1 140 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_141 : layerBlock 7 1 141 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_142 : layerBlock 7 1 142 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_143 : layerBlock 7 1 143 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_144 : layerBlock 7 1 144 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_145 : layerBlock 7 1 145 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_146 : layerBlock 7 1 146 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_147 : layerBlock 7 1 147 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_148 : layerBlock 7 1 148 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_149 : layerBlock 7 1 149 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_150 : layerBlock 7 1 150 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_151 : layerBlock 7 1 151 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_152 : layerBlock 7 1 152 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_153 : layerBlock 7 1 153 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_154 : layerBlock 7 1 154 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_155 : layerBlock 7 1 155 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_156 : layerBlock 7 1 156 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_157 : layerBlock 7 1 157 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_158 : layerBlock 7 1 158 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_159 : layerBlock 7 1 159 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_160 : layerBlock 7 1 160 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_161 : layerBlock 7 1 161 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_162 : layerBlock 7 1 162 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_163 : layerBlock 7 1 163 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_164 : layerBlock 7 1 164 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_165 : layerBlock 7 1 165 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_166 : layerBlock 7 1 166 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_167 : layerBlock 7 1 167 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_168 : layerBlock 7 1 168 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_169 : layerBlock 7 1 169 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_170 : layerBlock 7 1 170 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_171 : layerBlock 7 1 171 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_172 : layerBlock 7 1 172 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_173 : layerBlock 7 1 173 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_174 : layerBlock 7 1 174 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_175 : layerBlock 7 1 175 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_176 : layerBlock 7 1 176 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_177 : layerBlock 7 1 177 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_178 : layerBlock 7 1 178 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_179 : layerBlock 7 1 179 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_180 : layerBlock 7 1 180 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_181 : layerBlock 7 1 181 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_182 : layerBlock 7 1 182 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_183 : layerBlock 7 1 183 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_184 : layerBlock 7 1 184 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_185 : layerBlock 7 1 185 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_186 : layerBlock 7 1 186 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_187 : layerBlock 7 1 187 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_188 : layerBlock 7 1 188 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_189 : layerBlock 7 1 189 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_190 : layerBlock 7 1 190 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_191 : layerBlock 7 1 191 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_192 : layerBlock 7 1 192 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_193 : layerBlock 7 1 193 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_194 : layerBlock 7 1 194 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_195 : layerBlock 7 1 195 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_196 : layerBlock 7 1 196 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_197 : layerBlock 7 1 197 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_198 : layerBlock 7 1 198 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_199 : layerBlock 7 1 199 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_200 : layerBlock 7 1 200 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_201 : layerBlock 7 1 201 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_202 : layerBlock 7 1 202 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_203 : layerBlock 7 1 203 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_204 : layerBlock 7 1 204 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_205 : layerBlock 7 1 205 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_206 : layerBlock 7 1 206 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_207 : layerBlock 7 1 207 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_208 : layerBlock 7 1 208 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_209 : layerBlock 7 1 209 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_210 : layerBlock 7 1 210 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_211 : layerBlock 7 1 211 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_212 : layerBlock 7 1 212 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_213 : layerBlock 7 1 213 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_214 : layerBlock 7 1 214 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_215 : layerBlock 7 1 215 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_216 : layerBlock 7 1 216 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_217 : layerBlock 7 1 217 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_218 : layerBlock 7 1 218 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_219 : layerBlock 7 1 219 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_220 : layerBlock 7 1 220 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_221 : layerBlock 7 1 221 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_222 : layerBlock 7 1 222 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_223 : layerBlock 7 1 223 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_224 : layerBlock 7 1 224 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_225 : layerBlock 7 1 225 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_226 : layerBlock 7 1 226 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_227 : layerBlock 7 1 227 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_228 : layerBlock 7 1 228 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_229 : layerBlock 7 1 229 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_230 : layerBlock 7 1 230 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_231 : layerBlock 7 1 231 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_232 : layerBlock 7 1 232 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_233 : layerBlock 7 1 233 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_234 : layerBlock 7 1 234 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_235 : layerBlock 7 1 235 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_236 : layerBlock 7 1 236 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_237 : layerBlock 7 1 237 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_238 : layerBlock 7 1 238 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_239 : layerBlock 7 1 239 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_240 : layerBlock 7 1 240 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_241 : layerBlock 7 1 241 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_242 : layerBlock 7 1 242 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_243 : layerBlock 7 1 243 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_244 : layerBlock 7 1 244 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_245 : layerBlock 7 1 245 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_246 : layerBlock 7 1 246 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_247 : layerBlock 7 1 247 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_248 : layerBlock 7 1 248 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_249 : layerBlock 7 1 249 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_250 : layerBlock 7 1 250 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_251 : layerBlock 7 1 251 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_252 : layerBlock 7 1 252 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_253 : layerBlock 7 1 253 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_254 : layerBlock 7 1 254 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_255 : layerBlock 7 1 255 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_256 : layerBlock 7 1 256 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_257 : layerBlock 7 1 257 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_258 : layerBlock 7 1 258 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_259 : layerBlock 7 1 259 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_260 : layerBlock 7 1 260 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_261 : layerBlock 7 1 261 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_262 : layerBlock 7 1 262 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_263 : layerBlock 7 1 263 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_264 : layerBlock 7 1 264 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_265 : layerBlock 7 1 265 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_266 : layerBlock 7 1 266 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_267 : layerBlock 7 1 267 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_268 : layerBlock 7 1 268 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_269 : layerBlock 7 1 269 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_270 : layerBlock 7 1 270 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_271 : layerBlock 7 1 271 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_272 : layerBlock 7 1 272 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_273 : layerBlock 7 1 273 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_274 : layerBlock 7 1 274 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_275 : layerBlock 7 1 275 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_276 : layerBlock 7 1 276 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_277 : layerBlock 7 1 277 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_278 : layerBlock 7 1 278 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_279 : layerBlock 7 1 279 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_280 : layerBlock 7 1 280 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_281 : layerBlock 7 1 281 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_282 : layerBlock 7 1 282 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_283 : layerBlock 7 1 283 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_284 : layerBlock 7 1 284 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_285 : layerBlock 7 1 285 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_286 : layerBlock 7 1 286 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_287 : layerBlock 7 1 287 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_288 : layerBlock 7 1 288 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_289 : layerBlock 7 1 289 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_290 : layerBlock 7 1 290 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_291 : layerBlock 7 1 291 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_292 : layerBlock 7 1 292 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_293 : layerBlock 7 1 293 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_294 : layerBlock 7 1 294 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_295 : layerBlock 7 1 295 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_296 : layerBlock 7 1 296 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_297 : layerBlock 7 1 297 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_298 : layerBlock 7 1 298 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_299 : layerBlock 7 1 299 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_300 : layerBlock 7 1 300 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_301 : layerBlock 7 1 301 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_302 : layerBlock 7 1 302 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_303 : layerBlock 7 1 303 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_304 : layerBlock 7 1 304 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_305 : layerBlock 7 1 305 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_306 : layerBlock 7 1 306 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_307 : layerBlock 7 1 307 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_308 : layerBlock 7 1 308 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_309 : layerBlock 7 1 309 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_310 : layerBlock 7 1 310 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_311 : layerBlock 7 1 311 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_312 : layerBlock 7 1 312 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_313 : layerBlock 7 1 313 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_314 : layerBlock 7 1 314 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_315 : layerBlock 7 1 315 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_316 : layerBlock 7 1 316 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_317 : layerBlock 7 1 317 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_318 : layerBlock 7 1 318 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_319 : layerBlock 7 1 319 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_320 : layerBlock 7 1 320 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_321 : layerBlock 7 1 321 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_322 : layerBlock 7 1 322 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_323 : layerBlock 7 1 323 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_324 : layerBlock 7 1 324 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_325 : layerBlock 7 1 325 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_326 : layerBlock 7 1 326 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_327 : layerBlock 7 1 327 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_328 : layerBlock 7 1 328 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_329 : layerBlock 7 1 329 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_330 : layerBlock 7 1 330 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_331 : layerBlock 7 1 331 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_332 : layerBlock 7 1 332 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_333 : layerBlock 7 1 333 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_334 : layerBlock 7 1 334 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_335 : layerBlock 7 1 335 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_336 : layerBlock 7 1 336 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_337 : layerBlock 7 1 337 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_338 : layerBlock 7 1 338 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_339 : layerBlock 7 1 339 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_340 : layerBlock 7 1 340 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_341 : layerBlock 7 1 341 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_342 : layerBlock 7 1 342 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_343 : layerBlock 7 1 343 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_344 : layerBlock 7 1 344 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_345 : layerBlock 7 1 345 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_346 : layerBlock 7 1 346 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_347 : layerBlock 7 1 347 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_348 : layerBlock 7 1 348 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_349 : layerBlock 7 1 349 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_350 : layerBlock 7 1 350 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_351 : layerBlock 7 1 351 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_352 : layerBlock 7 1 352 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_353 : layerBlock 7 1 353 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_354 : layerBlock 7 1 354 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_355 : layerBlock 7 1 355 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_356 : layerBlock 7 1 356 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_357 : layerBlock 7 1 357 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_358 : layerBlock 7 1 358 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_359 : layerBlock 7 1 359 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_360 : layerBlock 7 1 360 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_361 : layerBlock 7 1 361 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_362 : layerBlock 7 1 362 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_363 : layerBlock 7 1 363 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_364 : layerBlock 7 1 364 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_365 : layerBlock 7 1 365 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_366 : layerBlock 7 1 366 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_367 : layerBlock 7 1 367 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_368 : layerBlock 7 1 368 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_369 : layerBlock 7 1 369 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_370 : layerBlock 7 1 370 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_371 : layerBlock 7 1 371 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_372 : layerBlock 7 1 372 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_373 : layerBlock 7 1 373 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_374 : layerBlock 7 1 374 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_375 : layerBlock 7 1 375 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_376 : layerBlock 7 1 376 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_377 : layerBlock 7 1 377 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_378 : layerBlock 7 1 378 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_379 : layerBlock 7 1 379 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_380 : layerBlock 7 1 380 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_381 : layerBlock 7 1 381 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_382 : layerBlock 7 1 382 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_383 : layerBlock 7 1 383 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_384 : layerBlock 7 1 384 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_385 : layerBlock 7 1 385 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_386 : layerBlock 7 1 386 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_387 : layerBlock 7 1 387 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_388 : layerBlock 7 1 388 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_389 : layerBlock 7 1 389 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_390 : layerBlock 7 1 390 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_391 : layerBlock 7 1 391 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_392 : layerBlock 7 1 392 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_393 : layerBlock 7 1 393 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_394 : layerBlock 7 1 394 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_395 : layerBlock 7 1 395 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_396 : layerBlock 7 1 396 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_397 : layerBlock 7 1 397 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_398 : layerBlock 7 1 398 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_399 : layerBlock 7 1 399 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_400 : layerBlock 7 1 400 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_401 : layerBlock 7 1 401 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_402 : layerBlock 7 1 402 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_403 : layerBlock 7 1 403 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_404 : layerBlock 7 1 404 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_405 : layerBlock 7 1 405 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_406 : layerBlock 7 1 406 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_407 : layerBlock 7 1 407 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_408 : layerBlock 7 1 408 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_409 : layerBlock 7 1 409 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_410 : layerBlock 7 1 410 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_411 : layerBlock 7 1 411 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_412 : layerBlock 7 1 412 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_413 : layerBlock 7 1 413 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_414 : layerBlock 7 1 414 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_415 : layerBlock 7 1 415 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_416 : layerBlock 7 1 416 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_417 : layerBlock 7 1 417 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_418 : layerBlock 7 1 418 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_419 : layerBlock 7 1 419 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_420 : layerBlock 7 1 420 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_421 : layerBlock 7 1 421 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_422 : layerBlock 7 1 422 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_423 : layerBlock 7 1 423 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_424 : layerBlock 7 1 424 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_425 : layerBlock 7 1 425 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_426 : layerBlock 7 1 426 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_427 : layerBlock 7 1 427 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_428 : layerBlock 7 1 428 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_429 : layerBlock 7 1 429 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_430 : layerBlock 7 1 430 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_431 : layerBlock 7 1 431 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_432 : layerBlock 7 1 432 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_433 : layerBlock 7 1 433 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_434 : layerBlock 7 1 434 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_435 : layerBlock 7 1 435 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_436 : layerBlock 7 1 436 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_437 : layerBlock 7 1 437 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_438 : layerBlock 7 1 438 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_439 : layerBlock 7 1 439 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_440 : layerBlock 7 1 440 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_441 : layerBlock 7 1 441 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_442 : layerBlock 7 1 442 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_443 : layerBlock 7 1 443 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_444 : layerBlock 7 1 444 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_445 : layerBlock 7 1 445 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_446 : layerBlock 7 1 446 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_447 : layerBlock 7 1 447 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_448 : layerBlock 7 1 448 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_449 : layerBlock 7 1 449 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_450 : layerBlock 7 1 450 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_451 : layerBlock 7 1 451 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_452 : layerBlock 7 1 452 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_453 : layerBlock 7 1 453 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_454 : layerBlock 7 1 454 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_455 : layerBlock 7 1 455 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_456 : layerBlock 7 1 456 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_457 : layerBlock 7 1 457 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_458 : layerBlock 7 1 458 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_459 : layerBlock 7 1 459 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_460 : layerBlock 7 1 460 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_461 : layerBlock 7 1 461 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_462 : layerBlock 7 1 462 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_463 : layerBlock 7 1 463 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_464 : layerBlock 7 1 464 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_465 : layerBlock 7 1 465 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_466 : layerBlock 7 1 466 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_467 : layerBlock 7 1 467 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_468 : layerBlock 7 1 468 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_469 : layerBlock 7 1 469 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_470 : layerBlock 7 1 470 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_471 : layerBlock 7 1 471 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_472 : layerBlock 7 1 472 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_473 : layerBlock 7 1 473 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_474 : layerBlock 7 1 474 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_475 : layerBlock 7 1 475 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_476 : layerBlock 7 1 476 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_477 : layerBlock 7 1 477 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_478 : layerBlock 7 1 478 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_479 : layerBlock 7 1 479 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_480 : layerBlock 7 1 480 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_481 : layerBlock 7 1 481 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_482 : layerBlock 7 1 482 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_483 : layerBlock 7 1 483 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_484 : layerBlock 7 1 484 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_485 : layerBlock 7 1 485 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_486 : layerBlock 7 1 486 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_487 : layerBlock 7 1 487 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_488 : layerBlock 7 1 488 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_489 : layerBlock 7 1 489 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_490 : layerBlock 7 1 490 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_491 : layerBlock 7 1 491 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_492 : layerBlock 7 1 492 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_493 : layerBlock 7 1 493 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_494 : layerBlock 7 1 494 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_495 : layerBlock 7 1 495 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_496 : layerBlock 7 1 496 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_497 : layerBlock 7 1 497 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_498 : layerBlock 7 1 498 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_499 : layerBlock 7 1 499 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_500 : layerBlock 7 1 500 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_501 : layerBlock 7 1 501 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_502 : layerBlock 7 1 502 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_503 : layerBlock 7 1 503 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_504 : layerBlock 7 1 504 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_505 : layerBlock 7 1 505 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_506 : layerBlock 7 1 506 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_507 : layerBlock 7 1 507 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_508 : layerBlock 7 1 508 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_509 : layerBlock 7 1 509 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_510 : layerBlock 7 1 510 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_511 : layerBlock 7 1 511 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_512 : layerBlock 7 1 512 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_513 : layerBlock 7 1 513 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c7_514 : layerBlock 7 1 514 = true := by decide +kernel

private theorem layer7 : ∀ i, 0 ≤ i → i < stateCount 7 → caseClosed 7 i = true :=
  (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (span_ok c7_0) (span_ok c7_1)) (range_split (span_ok c7_2) (span_ok c7_3))) (range_split (range_split (span_ok c7_4) (span_ok c7_5)) (range_split (span_ok c7_6) (span_ok c7_7)))) (range_split (range_split (range_split (span_ok c7_8) (span_ok c7_9)) (range_split (span_ok c7_10) (span_ok c7_11))) (range_split (range_split (span_ok c7_12) (span_ok c7_13)) (range_split (span_ok c7_14) (span_ok c7_15))))) (range_split (range_split (range_split (range_split (span_ok c7_16) (span_ok c7_17)) (range_split (span_ok c7_18) (span_ok c7_19))) (range_split (range_split (span_ok c7_20) (span_ok c7_21)) (range_split (span_ok c7_22) (span_ok c7_23)))) (range_split (range_split (range_split (span_ok c7_24) (span_ok c7_25)) (range_split (span_ok c7_26) (span_ok c7_27))) (range_split (range_split (span_ok c7_28) (span_ok c7_29)) (range_split (span_ok c7_30) (span_ok c7_31)))))) (range_split (range_split (range_split (range_split (range_split (span_ok c7_32) (span_ok c7_33)) (range_split (span_ok c7_34) (span_ok c7_35))) (range_split (range_split (span_ok c7_36) (span_ok c7_37)) (range_split (span_ok c7_38) (span_ok c7_39)))) (range_split (range_split (range_split (span_ok c7_40) (span_ok c7_41)) (range_split (span_ok c7_42) (span_ok c7_43))) (range_split (range_split (span_ok c7_44) (span_ok c7_45)) (range_split (span_ok c7_46) (span_ok c7_47))))) (range_split (range_split (range_split (range_split (span_ok c7_48) (span_ok c7_49)) (range_split (span_ok c7_50) (span_ok c7_51))) (range_split (range_split (span_ok c7_52) (span_ok c7_53)) (range_split (span_ok c7_54) (span_ok c7_55)))) (range_split (range_split (range_split (span_ok c7_56) (span_ok c7_57)) (range_split (span_ok c7_58) (span_ok c7_59))) (range_split (range_split (span_ok c7_60) (span_ok c7_61)) (range_split (span_ok c7_62) (span_ok c7_63))))))) (range_split (range_split (range_split (range_split (range_split (range_split (span_ok c7_64) (span_ok c7_65)) (range_split (span_ok c7_66) (span_ok c7_67))) (range_split (range_split (span_ok c7_68) (span_ok c7_69)) (range_split (span_ok c7_70) (span_ok c7_71)))) (range_split (range_split (range_split (span_ok c7_72) (span_ok c7_73)) (range_split (span_ok c7_74) (span_ok c7_75))) (range_split (range_split (span_ok c7_76) (span_ok c7_77)) (range_split (span_ok c7_78) (span_ok c7_79))))) (range_split (range_split (range_split (range_split (span_ok c7_80) (span_ok c7_81)) (range_split (span_ok c7_82) (span_ok c7_83))) (range_split (range_split (span_ok c7_84) (span_ok c7_85)) (range_split (span_ok c7_86) (span_ok c7_87)))) (range_split (range_split (range_split (span_ok c7_88) (span_ok c7_89)) (range_split (span_ok c7_90) (span_ok c7_91))) (range_split (range_split (span_ok c7_92) (span_ok c7_93)) (range_split (span_ok c7_94) (span_ok c7_95)))))) (range_split (range_split (range_split (range_split (range_split (span_ok c7_96) (span_ok c7_97)) (range_split (span_ok c7_98) (span_ok c7_99))) (range_split (range_split (span_ok c7_100) (span_ok c7_101)) (range_split (span_ok c7_102) (span_ok c7_103)))) (range_split (range_split (range_split (span_ok c7_104) (span_ok c7_105)) (range_split (span_ok c7_106) (span_ok c7_107))) (range_split (range_split (span_ok c7_108) (span_ok c7_109)) (range_split (span_ok c7_110) (span_ok c7_111))))) (range_split (range_split (range_split (range_split (span_ok c7_112) (span_ok c7_113)) (range_split (span_ok c7_114) (span_ok c7_115))) (range_split (range_split (span_ok c7_116) (span_ok c7_117)) (range_split (span_ok c7_118) (span_ok c7_119)))) (range_split (range_split (range_split (span_ok c7_120) (span_ok c7_121)) (range_split (span_ok c7_122) (span_ok c7_123))) (range_split (range_split (span_ok c7_124) (span_ok c7_125)) (range_split (span_ok c7_126) (span_ok c7_127)))))))) (range_split (range_split (range_split (range_split (range_split (range_split (range_split (span_ok c7_128) (span_ok c7_129)) (range_split (span_ok c7_130) (span_ok c7_131))) (range_split (range_split (span_ok c7_132) (span_ok c7_133)) (range_split (span_ok c7_134) (span_ok c7_135)))) (range_split (range_split (range_split (span_ok c7_136) (span_ok c7_137)) (range_split (span_ok c7_138) (span_ok c7_139))) (range_split (range_split (span_ok c7_140) (span_ok c7_141)) (range_split (span_ok c7_142) (span_ok c7_143))))) (range_split (range_split (range_split (range_split (span_ok c7_144) (span_ok c7_145)) (range_split (span_ok c7_146) (span_ok c7_147))) (range_split (range_split (span_ok c7_148) (span_ok c7_149)) (range_split (span_ok c7_150) (span_ok c7_151)))) (range_split (range_split (range_split (span_ok c7_152) (span_ok c7_153)) (range_split (span_ok c7_154) (span_ok c7_155))) (range_split (range_split (span_ok c7_156) (span_ok c7_157)) (range_split (span_ok c7_158) (span_ok c7_159)))))) (range_split (range_split (range_split (range_split (range_split (span_ok c7_160) (span_ok c7_161)) (range_split (span_ok c7_162) (span_ok c7_163))) (range_split (range_split (span_ok c7_164) (span_ok c7_165)) (range_split (span_ok c7_166) (span_ok c7_167)))) (range_split (range_split (range_split (span_ok c7_168) (span_ok c7_169)) (range_split (span_ok c7_170) (span_ok c7_171))) (range_split (range_split (span_ok c7_172) (span_ok c7_173)) (range_split (span_ok c7_174) (span_ok c7_175))))) (range_split (range_split (range_split (range_split (span_ok c7_176) (span_ok c7_177)) (range_split (span_ok c7_178) (span_ok c7_179))) (range_split (range_split (span_ok c7_180) (span_ok c7_181)) (range_split (span_ok c7_182) (span_ok c7_183)))) (range_split (range_split (range_split (span_ok c7_184) (span_ok c7_185)) (range_split (span_ok c7_186) (span_ok c7_187))) (range_split (range_split (span_ok c7_188) (span_ok c7_189)) (range_split (span_ok c7_190) (span_ok c7_191))))))) (range_split (range_split (range_split (range_split (range_split (range_split (span_ok c7_192) (span_ok c7_193)) (range_split (span_ok c7_194) (span_ok c7_195))) (range_split (range_split (span_ok c7_196) (span_ok c7_197)) (range_split (span_ok c7_198) (span_ok c7_199)))) (range_split (range_split (range_split (span_ok c7_200) (span_ok c7_201)) (range_split (span_ok c7_202) (span_ok c7_203))) (range_split (range_split (span_ok c7_204) (span_ok c7_205)) (range_split (span_ok c7_206) (span_ok c7_207))))) (range_split (range_split (range_split (range_split (span_ok c7_208) (span_ok c7_209)) (range_split (span_ok c7_210) (span_ok c7_211))) (range_split (range_split (span_ok c7_212) (span_ok c7_213)) (range_split (span_ok c7_214) (span_ok c7_215)))) (range_split (range_split (range_split (span_ok c7_216) (span_ok c7_217)) (range_split (span_ok c7_218) (span_ok c7_219))) (range_split (range_split (span_ok c7_220) (span_ok c7_221)) (range_split (span_ok c7_222) (span_ok c7_223)))))) (range_split (range_split (range_split (range_split (range_split (span_ok c7_224) (span_ok c7_225)) (range_split (span_ok c7_226) (span_ok c7_227))) (range_split (range_split (span_ok c7_228) (span_ok c7_229)) (range_split (span_ok c7_230) (span_ok c7_231)))) (range_split (range_split (range_split (span_ok c7_232) (span_ok c7_233)) (range_split (span_ok c7_234) (span_ok c7_235))) (range_split (range_split (span_ok c7_236) (span_ok c7_237)) (range_split (span_ok c7_238) (span_ok c7_239))))) (range_split (range_split (range_split (range_split (span_ok c7_240) (span_ok c7_241)) (range_split (span_ok c7_242) (span_ok c7_243))) (range_split (range_split (span_ok c7_244) (span_ok c7_245)) (range_split (span_ok c7_246) (span_ok c7_247)))) (range_split (range_split (range_split (span_ok c7_248) (span_ok c7_249)) (range_split (span_ok c7_250) (span_ok c7_251))) (range_split (range_split (span_ok c7_252) (span_ok c7_253)) (range_split (span_ok c7_254) (range_split (span_ok c7_255) (span_ok c7_256)))))))))) (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (span_ok c7_257) (span_ok c7_258)) (range_split (span_ok c7_259) (span_ok c7_260))) (range_split (range_split (span_ok c7_261) (span_ok c7_262)) (range_split (span_ok c7_263) (span_ok c7_264)))) (range_split (range_split (range_split (span_ok c7_265) (span_ok c7_266)) (range_split (span_ok c7_267) (span_ok c7_268))) (range_split (range_split (span_ok c7_269) (span_ok c7_270)) (range_split (span_ok c7_271) (span_ok c7_272))))) (range_split (range_split (range_split (range_split (span_ok c7_273) (span_ok c7_274)) (range_split (span_ok c7_275) (span_ok c7_276))) (range_split (range_split (span_ok c7_277) (span_ok c7_278)) (range_split (span_ok c7_279) (span_ok c7_280)))) (range_split (range_split (range_split (span_ok c7_281) (span_ok c7_282)) (range_split (span_ok c7_283) (span_ok c7_284))) (range_split (range_split (span_ok c7_285) (span_ok c7_286)) (range_split (span_ok c7_287) (span_ok c7_288)))))) (range_split (range_split (range_split (range_split (range_split (span_ok c7_289) (span_ok c7_290)) (range_split (span_ok c7_291) (span_ok c7_292))) (range_split (range_split (span_ok c7_293) (span_ok c7_294)) (range_split (span_ok c7_295) (span_ok c7_296)))) (range_split (range_split (range_split (span_ok c7_297) (span_ok c7_298)) (range_split (span_ok c7_299) (span_ok c7_300))) (range_split (range_split (span_ok c7_301) (span_ok c7_302)) (range_split (span_ok c7_303) (span_ok c7_304))))) (range_split (range_split (range_split (range_split (span_ok c7_305) (span_ok c7_306)) (range_split (span_ok c7_307) (span_ok c7_308))) (range_split (range_split (span_ok c7_309) (span_ok c7_310)) (range_split (span_ok c7_311) (span_ok c7_312)))) (range_split (range_split (range_split (span_ok c7_313) (span_ok c7_314)) (range_split (span_ok c7_315) (span_ok c7_316))) (range_split (range_split (span_ok c7_317) (span_ok c7_318)) (range_split (span_ok c7_319) (span_ok c7_320))))))) (range_split (range_split (range_split (range_split (range_split (range_split (span_ok c7_321) (span_ok c7_322)) (range_split (span_ok c7_323) (span_ok c7_324))) (range_split (range_split (span_ok c7_325) (span_ok c7_326)) (range_split (span_ok c7_327) (span_ok c7_328)))) (range_split (range_split (range_split (span_ok c7_329) (span_ok c7_330)) (range_split (span_ok c7_331) (span_ok c7_332))) (range_split (range_split (span_ok c7_333) (span_ok c7_334)) (range_split (span_ok c7_335) (span_ok c7_336))))) (range_split (range_split (range_split (range_split (span_ok c7_337) (span_ok c7_338)) (range_split (span_ok c7_339) (span_ok c7_340))) (range_split (range_split (span_ok c7_341) (span_ok c7_342)) (range_split (span_ok c7_343) (span_ok c7_344)))) (range_split (range_split (range_split (span_ok c7_345) (span_ok c7_346)) (range_split (span_ok c7_347) (span_ok c7_348))) (range_split (range_split (span_ok c7_349) (span_ok c7_350)) (range_split (span_ok c7_351) (span_ok c7_352)))))) (range_split (range_split (range_split (range_split (range_split (span_ok c7_353) (span_ok c7_354)) (range_split (span_ok c7_355) (span_ok c7_356))) (range_split (range_split (span_ok c7_357) (span_ok c7_358)) (range_split (span_ok c7_359) (span_ok c7_360)))) (range_split (range_split (range_split (span_ok c7_361) (span_ok c7_362)) (range_split (span_ok c7_363) (span_ok c7_364))) (range_split (range_split (span_ok c7_365) (span_ok c7_366)) (range_split (span_ok c7_367) (span_ok c7_368))))) (range_split (range_split (range_split (range_split (span_ok c7_369) (span_ok c7_370)) (range_split (span_ok c7_371) (span_ok c7_372))) (range_split (range_split (span_ok c7_373) (span_ok c7_374)) (range_split (span_ok c7_375) (span_ok c7_376)))) (range_split (range_split (range_split (span_ok c7_377) (span_ok c7_378)) (range_split (span_ok c7_379) (span_ok c7_380))) (range_split (range_split (span_ok c7_381) (span_ok c7_382)) (range_split (span_ok c7_383) (range_split (span_ok c7_384) (span_ok c7_385))))))))) (range_split (range_split (range_split (range_split (range_split (range_split (range_split (span_ok c7_386) (span_ok c7_387)) (range_split (span_ok c7_388) (span_ok c7_389))) (range_split (range_split (span_ok c7_390) (span_ok c7_391)) (range_split (span_ok c7_392) (span_ok c7_393)))) (range_split (range_split (range_split (span_ok c7_394) (span_ok c7_395)) (range_split (span_ok c7_396) (span_ok c7_397))) (range_split (range_split (span_ok c7_398) (span_ok c7_399)) (range_split (span_ok c7_400) (span_ok c7_401))))) (range_split (range_split (range_split (range_split (span_ok c7_402) (span_ok c7_403)) (range_split (span_ok c7_404) (span_ok c7_405))) (range_split (range_split (span_ok c7_406) (span_ok c7_407)) (range_split (span_ok c7_408) (span_ok c7_409)))) (range_split (range_split (range_split (span_ok c7_410) (span_ok c7_411)) (range_split (span_ok c7_412) (span_ok c7_413))) (range_split (range_split (span_ok c7_414) (span_ok c7_415)) (range_split (span_ok c7_416) (span_ok c7_417)))))) (range_split (range_split (range_split (range_split (range_split (span_ok c7_418) (span_ok c7_419)) (range_split (span_ok c7_420) (span_ok c7_421))) (range_split (range_split (span_ok c7_422) (span_ok c7_423)) (range_split (span_ok c7_424) (span_ok c7_425)))) (range_split (range_split (range_split (span_ok c7_426) (span_ok c7_427)) (range_split (span_ok c7_428) (span_ok c7_429))) (range_split (range_split (span_ok c7_430) (span_ok c7_431)) (range_split (span_ok c7_432) (span_ok c7_433))))) (range_split (range_split (range_split (range_split (span_ok c7_434) (span_ok c7_435)) (range_split (span_ok c7_436) (span_ok c7_437))) (range_split (range_split (span_ok c7_438) (span_ok c7_439)) (range_split (span_ok c7_440) (span_ok c7_441)))) (range_split (range_split (range_split (span_ok c7_442) (span_ok c7_443)) (range_split (span_ok c7_444) (span_ok c7_445))) (range_split (range_split (span_ok c7_446) (span_ok c7_447)) (range_split (span_ok c7_448) (span_ok c7_449))))))) (range_split (range_split (range_split (range_split (range_split (range_split (span_ok c7_450) (span_ok c7_451)) (range_split (span_ok c7_452) (span_ok c7_453))) (range_split (range_split (span_ok c7_454) (span_ok c7_455)) (range_split (span_ok c7_456) (span_ok c7_457)))) (range_split (range_split (range_split (span_ok c7_458) (span_ok c7_459)) (range_split (span_ok c7_460) (span_ok c7_461))) (range_split (range_split (span_ok c7_462) (span_ok c7_463)) (range_split (span_ok c7_464) (span_ok c7_465))))) (range_split (range_split (range_split (range_split (span_ok c7_466) (span_ok c7_467)) (range_split (span_ok c7_468) (span_ok c7_469))) (range_split (range_split (span_ok c7_470) (span_ok c7_471)) (range_split (span_ok c7_472) (span_ok c7_473)))) (range_split (range_split (range_split (span_ok c7_474) (span_ok c7_475)) (range_split (span_ok c7_476) (span_ok c7_477))) (range_split (range_split (span_ok c7_478) (span_ok c7_479)) (range_split (span_ok c7_480) (span_ok c7_481)))))) (range_split (range_split (range_split (range_split (range_split (span_ok c7_482) (span_ok c7_483)) (range_split (span_ok c7_484) (span_ok c7_485))) (range_split (range_split (span_ok c7_486) (span_ok c7_487)) (range_split (span_ok c7_488) (span_ok c7_489)))) (range_split (range_split (range_split (span_ok c7_490) (span_ok c7_491)) (range_split (span_ok c7_492) (span_ok c7_493))) (range_split (range_split (span_ok c7_494) (span_ok c7_495)) (range_split (span_ok c7_496) (span_ok c7_497))))) (range_split (range_split (range_split (range_split (span_ok c7_498) (span_ok c7_499)) (range_split (span_ok c7_500) (span_ok c7_501))) (range_split (range_split (span_ok c7_502) (span_ok c7_503)) (range_split (span_ok c7_504) (span_ok c7_505)))) (range_split (range_split (range_split (span_ok c7_506) (span_ok c7_507)) (range_split (span_ok c7_508) (span_ok c7_509))) (range_split (range_split (span_ok c7_510) (span_ok c7_511)) (range_split (span_ok c7_512) (range_split (span_ok c7_513) (span_ok c7_514)))))))))))

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_0 : layerBlock 8 1 0 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_1 : layerBlock 8 1 1 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_2 : layerBlock 8 1 2 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_3 : layerBlock 8 1 3 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_4 : layerBlock 8 1 4 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_5 : layerBlock 8 1 5 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_6 : layerBlock 8 1 6 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_7 : layerBlock 8 1 7 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_8 : layerBlock 8 1 8 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_9 : layerBlock 8 1 9 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_10 : layerBlock 8 1 10 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_11 : layerBlock 8 1 11 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_12 : layerBlock 8 1 12 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_13 : layerBlock 8 1 13 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_14 : layerBlock 8 1 14 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_15 : layerBlock 8 1 15 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_16 : layerBlock 8 1 16 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_17 : layerBlock 8 1 17 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_18 : layerBlock 8 1 18 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_19 : layerBlock 8 1 19 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_20 : layerBlock 8 1 20 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_21 : layerBlock 8 1 21 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_22 : layerBlock 8 1 22 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_23 : layerBlock 8 1 23 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_24 : layerBlock 8 1 24 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_25 : layerBlock 8 1 25 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_26 : layerBlock 8 1 26 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_27 : layerBlock 8 1 27 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_28 : layerBlock 8 1 28 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_29 : layerBlock 8 1 29 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_30 : layerBlock 8 1 30 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_31 : layerBlock 8 1 31 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_32 : layerBlock 8 1 32 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_33 : layerBlock 8 1 33 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_34 : layerBlock 8 1 34 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_35 : layerBlock 8 1 35 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_36 : layerBlock 8 1 36 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_37 : layerBlock 8 1 37 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_38 : layerBlock 8 1 38 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_39 : layerBlock 8 1 39 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_40 : layerBlock 8 1 40 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_41 : layerBlock 8 1 41 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_42 : layerBlock 8 1 42 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_43 : layerBlock 8 1 43 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_44 : layerBlock 8 1 44 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_45 : layerBlock 8 1 45 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_46 : layerBlock 8 1 46 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_47 : layerBlock 8 1 47 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_48 : layerBlock 8 1 48 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_49 : layerBlock 8 1 49 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_50 : layerBlock 8 1 50 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_51 : layerBlock 8 1 51 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_52 : layerBlock 8 1 52 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_53 : layerBlock 8 1 53 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_54 : layerBlock 8 1 54 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_55 : layerBlock 8 1 55 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_56 : layerBlock 8 1 56 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_57 : layerBlock 8 1 57 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_58 : layerBlock 8 1 58 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_59 : layerBlock 8 1 59 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_60 : layerBlock 8 1 60 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_61 : layerBlock 8 1 61 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_62 : layerBlock 8 1 62 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_63 : layerBlock 8 1 63 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_64 : layerBlock 8 1 64 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_65 : layerBlock 8 1 65 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_66 : layerBlock 8 1 66 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_67 : layerBlock 8 1 67 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_68 : layerBlock 8 1 68 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_69 : layerBlock 8 1 69 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_70 : layerBlock 8 1 70 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_71 : layerBlock 8 1 71 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_72 : layerBlock 8 1 72 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_73 : layerBlock 8 1 73 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_74 : layerBlock 8 1 74 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_75 : layerBlock 8 1 75 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_76 : layerBlock 8 1 76 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_77 : layerBlock 8 1 77 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_78 : layerBlock 8 1 78 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_79 : layerBlock 8 1 79 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_80 : layerBlock 8 1 80 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_81 : layerBlock 8 1 81 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_82 : layerBlock 8 1 82 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_83 : layerBlock 8 1 83 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_84 : layerBlock 8 1 84 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_85 : layerBlock 8 1 85 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_86 : layerBlock 8 1 86 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_87 : layerBlock 8 1 87 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_88 : layerBlock 8 1 88 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_89 : layerBlock 8 1 89 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_90 : layerBlock 8 1 90 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_91 : layerBlock 8 1 91 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_92 : layerBlock 8 1 92 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_93 : layerBlock 8 1 93 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_94 : layerBlock 8 1 94 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_95 : layerBlock 8 1 95 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_96 : layerBlock 8 1 96 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_97 : layerBlock 8 1 97 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_98 : layerBlock 8 1 98 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_99 : layerBlock 8 1 99 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_100 : layerBlock 8 1 100 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_101 : layerBlock 8 1 101 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_102 : layerBlock 8 1 102 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_103 : layerBlock 8 1 103 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_104 : layerBlock 8 1 104 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_105 : layerBlock 8 1 105 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_106 : layerBlock 8 1 106 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_107 : layerBlock 8 1 107 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_108 : layerBlock 8 1 108 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_109 : layerBlock 8 1 109 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_110 : layerBlock 8 1 110 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_111 : layerBlock 8 1 111 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_112 : layerBlock 8 1 112 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_113 : layerBlock 8 1 113 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_114 : layerBlock 8 1 114 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_115 : layerBlock 8 1 115 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_116 : layerBlock 8 1 116 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_117 : layerBlock 8 1 117 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_118 : layerBlock 8 1 118 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_119 : layerBlock 8 1 119 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_120 : layerBlock 8 1 120 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_121 : layerBlock 8 1 121 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_122 : layerBlock 8 1 122 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_123 : layerBlock 8 1 123 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_124 : layerBlock 8 1 124 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_125 : layerBlock 8 1 125 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_126 : layerBlock 8 1 126 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_127 : layerBlock 8 1 127 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_128 : layerBlock 8 1 128 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_129 : layerBlock 8 1 129 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_130 : layerBlock 8 1 130 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_131 : layerBlock 8 1 131 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_132 : layerBlock 8 1 132 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_133 : layerBlock 8 1 133 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_134 : layerBlock 8 1 134 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_135 : layerBlock 8 1 135 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_136 : layerBlock 8 1 136 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_137 : layerBlock 8 1 137 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_138 : layerBlock 8 1 138 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_139 : layerBlock 8 1 139 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_140 : layerBlock 8 1 140 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_141 : layerBlock 8 1 141 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_142 : layerBlock 8 1 142 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_143 : layerBlock 8 1 143 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_144 : layerBlock 8 1 144 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_145 : layerBlock 8 1 145 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_146 : layerBlock 8 1 146 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_147 : layerBlock 8 1 147 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_148 : layerBlock 8 1 148 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_149 : layerBlock 8 1 149 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_150 : layerBlock 8 1 150 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_151 : layerBlock 8 1 151 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_152 : layerBlock 8 1 152 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_153 : layerBlock 8 1 153 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_154 : layerBlock 8 1 154 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_155 : layerBlock 8 1 155 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_156 : layerBlock 8 1 156 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_157 : layerBlock 8 1 157 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_158 : layerBlock 8 1 158 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_159 : layerBlock 8 1 159 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_160 : layerBlock 8 1 160 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_161 : layerBlock 8 1 161 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_162 : layerBlock 8 1 162 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_163 : layerBlock 8 1 163 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_164 : layerBlock 8 1 164 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_165 : layerBlock 8 1 165 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_166 : layerBlock 8 1 166 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_167 : layerBlock 8 1 167 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_168 : layerBlock 8 1 168 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_169 : layerBlock 8 1 169 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_170 : layerBlock 8 1 170 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_171 : layerBlock 8 1 171 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_172 : layerBlock 8 1 172 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_173 : layerBlock 8 1 173 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_174 : layerBlock 8 1 174 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_175 : layerBlock 8 1 175 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_176 : layerBlock 8 1 176 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_177 : layerBlock 8 1 177 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_178 : layerBlock 8 1 178 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_179 : layerBlock 8 1 179 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_180 : layerBlock 8 1 180 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_181 : layerBlock 8 1 181 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_182 : layerBlock 8 1 182 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_183 : layerBlock 8 1 183 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_184 : layerBlock 8 1 184 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_185 : layerBlock 8 1 185 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_186 : layerBlock 8 1 186 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_187 : layerBlock 8 1 187 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_188 : layerBlock 8 1 188 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_189 : layerBlock 8 1 189 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_190 : layerBlock 8 1 190 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_191 : layerBlock 8 1 191 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_192 : layerBlock 8 1 192 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_193 : layerBlock 8 1 193 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_194 : layerBlock 8 1 194 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_195 : layerBlock 8 1 195 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_196 : layerBlock 8 1 196 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_197 : layerBlock 8 1 197 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_198 : layerBlock 8 1 198 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_199 : layerBlock 8 1 199 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_200 : layerBlock 8 1 200 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_201 : layerBlock 8 1 201 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_202 : layerBlock 8 1 202 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_203 : layerBlock 8 1 203 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_204 : layerBlock 8 1 204 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_205 : layerBlock 8 1 205 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_206 : layerBlock 8 1 206 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_207 : layerBlock 8 1 207 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_208 : layerBlock 8 1 208 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_209 : layerBlock 8 1 209 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_210 : layerBlock 8 1 210 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_211 : layerBlock 8 1 211 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_212 : layerBlock 8 1 212 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_213 : layerBlock 8 1 213 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_214 : layerBlock 8 1 214 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_215 : layerBlock 8 1 215 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_216 : layerBlock 8 1 216 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_217 : layerBlock 8 1 217 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_218 : layerBlock 8 1 218 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_219 : layerBlock 8 1 219 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_220 : layerBlock 8 1 220 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_221 : layerBlock 8 1 221 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_222 : layerBlock 8 1 222 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_223 : layerBlock 8 1 223 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_224 : layerBlock 8 1 224 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_225 : layerBlock 8 1 225 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_226 : layerBlock 8 1 226 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_227 : layerBlock 8 1 227 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_228 : layerBlock 8 1 228 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_229 : layerBlock 8 1 229 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_230 : layerBlock 8 1 230 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_231 : layerBlock 8 1 231 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_232 : layerBlock 8 1 232 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_233 : layerBlock 8 1 233 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_234 : layerBlock 8 1 234 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_235 : layerBlock 8 1 235 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_236 : layerBlock 8 1 236 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_237 : layerBlock 8 1 237 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_238 : layerBlock 8 1 238 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_239 : layerBlock 8 1 239 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_240 : layerBlock 8 1 240 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_241 : layerBlock 8 1 241 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_242 : layerBlock 8 1 242 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_243 : layerBlock 8 1 243 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_244 : layerBlock 8 1 244 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_245 : layerBlock 8 1 245 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_246 : layerBlock 8 1 246 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_247 : layerBlock 8 1 247 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_248 : layerBlock 8 1 248 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_249 : layerBlock 8 1 249 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_250 : layerBlock 8 1 250 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_251 : layerBlock 8 1 251 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_252 : layerBlock 8 1 252 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_253 : layerBlock 8 1 253 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_254 : layerBlock 8 1 254 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_255 : layerBlock 8 1 255 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_256 : layerBlock 8 1 256 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_257 : layerBlock 8 1 257 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_258 : layerBlock 8 1 258 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_259 : layerBlock 8 1 259 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_260 : layerBlock 8 1 260 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_261 : layerBlock 8 1 261 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_262 : layerBlock 8 1 262 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_263 : layerBlock 8 1 263 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_264 : layerBlock 8 1 264 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_265 : layerBlock 8 1 265 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_266 : layerBlock 8 1 266 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_267 : layerBlock 8 1 267 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_268 : layerBlock 8 1 268 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_269 : layerBlock 8 1 269 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_270 : layerBlock 8 1 270 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_271 : layerBlock 8 1 271 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_272 : layerBlock 8 1 272 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_273 : layerBlock 8 1 273 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_274 : layerBlock 8 1 274 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_275 : layerBlock 8 1 275 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_276 : layerBlock 8 1 276 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_277 : layerBlock 8 1 277 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_278 : layerBlock 8 1 278 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_279 : layerBlock 8 1 279 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_280 : layerBlock 8 1 280 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_281 : layerBlock 8 1 281 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_282 : layerBlock 8 1 282 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_283 : layerBlock 8 1 283 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_284 : layerBlock 8 1 284 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_285 : layerBlock 8 1 285 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_286 : layerBlock 8 1 286 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_287 : layerBlock 8 1 287 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_288 : layerBlock 8 1 288 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_289 : layerBlock 8 1 289 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_290 : layerBlock 8 1 290 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_291 : layerBlock 8 1 291 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_292 : layerBlock 8 1 292 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_293 : layerBlock 8 1 293 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_294 : layerBlock 8 1 294 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_295 : layerBlock 8 1 295 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_296 : layerBlock 8 1 296 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_297 : layerBlock 8 1 297 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_298 : layerBlock 8 1 298 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_299 : layerBlock 8 1 299 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_300 : layerBlock 8 1 300 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_301 : layerBlock 8 1 301 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_302 : layerBlock 8 1 302 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_303 : layerBlock 8 1 303 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_304 : layerBlock 8 1 304 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_305 : layerBlock 8 1 305 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_306 : layerBlock 8 1 306 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_307 : layerBlock 8 1 307 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_308 : layerBlock 8 1 308 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_309 : layerBlock 8 1 309 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_310 : layerBlock 8 1 310 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_311 : layerBlock 8 1 311 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_312 : layerBlock 8 1 312 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_313 : layerBlock 8 1 313 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_314 : layerBlock 8 1 314 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_315 : layerBlock 8 1 315 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_316 : layerBlock 8 1 316 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_317 : layerBlock 8 1 317 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_318 : layerBlock 8 1 318 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_319 : layerBlock 8 1 319 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_320 : layerBlock 8 1 320 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_321 : layerBlock 8 1 321 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_322 : layerBlock 8 1 322 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_323 : layerBlock 8 1 323 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_324 : layerBlock 8 1 324 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_325 : layerBlock 8 1 325 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_326 : layerBlock 8 1 326 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_327 : layerBlock 8 1 327 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_328 : layerBlock 8 1 328 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_329 : layerBlock 8 1 329 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_330 : layerBlock 8 1 330 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_331 : layerBlock 8 1 331 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_332 : layerBlock 8 1 332 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_333 : layerBlock 8 1 333 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_334 : layerBlock 8 1 334 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_335 : layerBlock 8 1 335 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_336 : layerBlock 8 1 336 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_337 : layerBlock 8 1 337 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_338 : layerBlock 8 1 338 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_339 : layerBlock 8 1 339 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_340 : layerBlock 8 1 340 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_341 : layerBlock 8 1 341 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_342 : layerBlock 8 1 342 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_343 : layerBlock 8 1 343 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_344 : layerBlock 8 1 344 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_345 : layerBlock 8 1 345 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_346 : layerBlock 8 1 346 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_347 : layerBlock 8 1 347 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_348 : layerBlock 8 1 348 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_349 : layerBlock 8 1 349 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_350 : layerBlock 8 1 350 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_351 : layerBlock 8 1 351 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_352 : layerBlock 8 1 352 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_353 : layerBlock 8 1 353 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_354 : layerBlock 8 1 354 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_355 : layerBlock 8 1 355 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_356 : layerBlock 8 1 356 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_357 : layerBlock 8 1 357 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_358 : layerBlock 8 1 358 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_359 : layerBlock 8 1 359 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_360 : layerBlock 8 1 360 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_361 : layerBlock 8 1 361 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_362 : layerBlock 8 1 362 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_363 : layerBlock 8 1 363 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_364 : layerBlock 8 1 364 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_365 : layerBlock 8 1 365 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_366 : layerBlock 8 1 366 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_367 : layerBlock 8 1 367 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_368 : layerBlock 8 1 368 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_369 : layerBlock 8 1 369 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_370 : layerBlock 8 1 370 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_371 : layerBlock 8 1 371 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c8_372 : layerBlock 8 1 372 = true := by decide +kernel

private theorem layer8 : ∀ i, 0 ≤ i → i < stateCount 8 → caseClosed 8 i = true :=
  (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (span_ok c8_0) (span_ok c8_1)) (range_split (span_ok c8_2) (range_split (span_ok c8_3) (span_ok c8_4)))) (range_split (range_split (span_ok c8_5) (range_split (span_ok c8_6) (span_ok c8_7))) (range_split (span_ok c8_8) (range_split (span_ok c8_9) (span_ok c8_10))))) (range_split (range_split (range_split (span_ok c8_11) (range_split (span_ok c8_12) (span_ok c8_13))) (range_split (span_ok c8_14) (range_split (span_ok c8_15) (span_ok c8_16)))) (range_split (range_split (span_ok c8_17) (range_split (span_ok c8_18) (span_ok c8_19))) (range_split (span_ok c8_20) (range_split (span_ok c8_21) (span_ok c8_22)))))) (range_split (range_split (range_split (range_split (span_ok c8_23) (span_ok c8_24)) (range_split (span_ok c8_25) (range_split (span_ok c8_26) (span_ok c8_27)))) (range_split (range_split (span_ok c8_28) (range_split (span_ok c8_29) (span_ok c8_30))) (range_split (span_ok c8_31) (range_split (span_ok c8_32) (span_ok c8_33))))) (range_split (range_split (range_split (span_ok c8_34) (range_split (span_ok c8_35) (span_ok c8_36))) (range_split (span_ok c8_37) (range_split (span_ok c8_38) (span_ok c8_39)))) (range_split (range_split (span_ok c8_40) (range_split (span_ok c8_41) (span_ok c8_42))) (range_split (span_ok c8_43) (range_split (span_ok c8_44) (span_ok c8_45))))))) (range_split (range_split (range_split (range_split (range_split (span_ok c8_46) (span_ok c8_47)) (range_split (span_ok c8_48) (range_split (span_ok c8_49) (span_ok c8_50)))) (range_split (range_split (span_ok c8_51) (range_split (span_ok c8_52) (span_ok c8_53))) (range_split (span_ok c8_54) (range_split (span_ok c8_55) (span_ok c8_56))))) (range_split (range_split (range_split (span_ok c8_57) (range_split (span_ok c8_58) (span_ok c8_59))) (range_split (span_ok c8_60) (range_split (span_ok c8_61) (span_ok c8_62)))) (range_split (range_split (span_ok c8_63) (range_split (span_ok c8_64) (span_ok c8_65))) (range_split (span_ok c8_66) (range_split (span_ok c8_67) (span_ok c8_68)))))) (range_split (range_split (range_split (range_split (span_ok c8_69) (range_split (span_ok c8_70) (span_ok c8_71))) (range_split (span_ok c8_72) (range_split (span_ok c8_73) (span_ok c8_74)))) (range_split (range_split (span_ok c8_75) (range_split (span_ok c8_76) (span_ok c8_77))) (range_split (span_ok c8_78) (range_split (span_ok c8_79) (span_ok c8_80))))) (range_split (range_split (range_split (span_ok c8_81) (range_split (span_ok c8_82) (span_ok c8_83))) (range_split (span_ok c8_84) (range_split (span_ok c8_85) (span_ok c8_86)))) (range_split (range_split (span_ok c8_87) (range_split (span_ok c8_88) (span_ok c8_89))) (range_split (span_ok c8_90) (range_split (span_ok c8_91) (span_ok c8_92)))))))) (range_split (range_split (range_split (range_split (range_split (range_split (span_ok c8_93) (span_ok c8_94)) (range_split (span_ok c8_95) (range_split (span_ok c8_96) (span_ok c8_97)))) (range_split (range_split (span_ok c8_98) (range_split (span_ok c8_99) (span_ok c8_100))) (range_split (span_ok c8_101) (range_split (span_ok c8_102) (span_ok c8_103))))) (range_split (range_split (range_split (span_ok c8_104) (range_split (span_ok c8_105) (span_ok c8_106))) (range_split (span_ok c8_107) (range_split (span_ok c8_108) (span_ok c8_109)))) (range_split (range_split (span_ok c8_110) (range_split (span_ok c8_111) (span_ok c8_112))) (range_split (span_ok c8_113) (range_split (span_ok c8_114) (span_ok c8_115)))))) (range_split (range_split (range_split (range_split (span_ok c8_116) (span_ok c8_117)) (range_split (span_ok c8_118) (range_split (span_ok c8_119) (span_ok c8_120)))) (range_split (range_split (span_ok c8_121) (range_split (span_ok c8_122) (span_ok c8_123))) (range_split (span_ok c8_124) (range_split (span_ok c8_125) (span_ok c8_126))))) (range_split (range_split (range_split (span_ok c8_127) (range_split (span_ok c8_128) (span_ok c8_129))) (range_split (span_ok c8_130) (range_split (span_ok c8_131) (span_ok c8_132)))) (range_split (range_split (span_ok c8_133) (range_split (span_ok c8_134) (span_ok c8_135))) (range_split (span_ok c8_136) (range_split (span_ok c8_137) (span_ok c8_138))))))) (range_split (range_split (range_split (range_split (range_split (span_ok c8_139) (span_ok c8_140)) (range_split (span_ok c8_141) (range_split (span_ok c8_142) (span_ok c8_143)))) (range_split (range_split (span_ok c8_144) (range_split (span_ok c8_145) (span_ok c8_146))) (range_split (span_ok c8_147) (range_split (span_ok c8_148) (span_ok c8_149))))) (range_split (range_split (range_split (span_ok c8_150) (range_split (span_ok c8_151) (span_ok c8_152))) (range_split (span_ok c8_153) (range_split (span_ok c8_154) (span_ok c8_155)))) (range_split (range_split (span_ok c8_156) (range_split (span_ok c8_157) (span_ok c8_158))) (range_split (span_ok c8_159) (range_split (span_ok c8_160) (span_ok c8_161)))))) (range_split (range_split (range_split (range_split (span_ok c8_162) (range_split (span_ok c8_163) (span_ok c8_164))) (range_split (span_ok c8_165) (range_split (span_ok c8_166) (span_ok c8_167)))) (range_split (range_split (span_ok c8_168) (range_split (span_ok c8_169) (span_ok c8_170))) (range_split (span_ok c8_171) (range_split (span_ok c8_172) (span_ok c8_173))))) (range_split (range_split (range_split (span_ok c8_174) (range_split (span_ok c8_175) (span_ok c8_176))) (range_split (span_ok c8_177) (range_split (span_ok c8_178) (span_ok c8_179)))) (range_split (range_split (span_ok c8_180) (range_split (span_ok c8_181) (span_ok c8_182))) (range_split (span_ok c8_183) (range_split (span_ok c8_184) (span_ok c8_185))))))))) (range_split (range_split (range_split (range_split (range_split (range_split (range_split (span_ok c8_186) (span_ok c8_187)) (range_split (span_ok c8_188) (range_split (span_ok c8_189) (span_ok c8_190)))) (range_split (range_split (span_ok c8_191) (range_split (span_ok c8_192) (span_ok c8_193))) (range_split (span_ok c8_194) (range_split (span_ok c8_195) (span_ok c8_196))))) (range_split (range_split (range_split (span_ok c8_197) (range_split (span_ok c8_198) (span_ok c8_199))) (range_split (span_ok c8_200) (range_split (span_ok c8_201) (span_ok c8_202)))) (range_split (range_split (span_ok c8_203) (range_split (span_ok c8_204) (span_ok c8_205))) (range_split (span_ok c8_206) (range_split (span_ok c8_207) (span_ok c8_208)))))) (range_split (range_split (range_split (range_split (span_ok c8_209) (span_ok c8_210)) (range_split (span_ok c8_211) (range_split (span_ok c8_212) (span_ok c8_213)))) (range_split (range_split (span_ok c8_214) (range_split (span_ok c8_215) (span_ok c8_216))) (range_split (span_ok c8_217) (range_split (span_ok c8_218) (span_ok c8_219))))) (range_split (range_split (range_split (span_ok c8_220) (range_split (span_ok c8_221) (span_ok c8_222))) (range_split (span_ok c8_223) (range_split (span_ok c8_224) (span_ok c8_225)))) (range_split (range_split (span_ok c8_226) (range_split (span_ok c8_227) (span_ok c8_228))) (range_split (span_ok c8_229) (range_split (span_ok c8_230) (span_ok c8_231))))))) (range_split (range_split (range_split (range_split (range_split (span_ok c8_232) (span_ok c8_233)) (range_split (span_ok c8_234) (range_split (span_ok c8_235) (span_ok c8_236)))) (range_split (range_split (span_ok c8_237) (range_split (span_ok c8_238) (span_ok c8_239))) (range_split (span_ok c8_240) (range_split (span_ok c8_241) (span_ok c8_242))))) (range_split (range_split (range_split (span_ok c8_243) (range_split (span_ok c8_244) (span_ok c8_245))) (range_split (span_ok c8_246) (range_split (span_ok c8_247) (span_ok c8_248)))) (range_split (range_split (span_ok c8_249) (range_split (span_ok c8_250) (span_ok c8_251))) (range_split (span_ok c8_252) (range_split (span_ok c8_253) (span_ok c8_254)))))) (range_split (range_split (range_split (range_split (span_ok c8_255) (range_split (span_ok c8_256) (span_ok c8_257))) (range_split (span_ok c8_258) (range_split (span_ok c8_259) (span_ok c8_260)))) (range_split (range_split (span_ok c8_261) (range_split (span_ok c8_262) (span_ok c8_263))) (range_split (span_ok c8_264) (range_split (span_ok c8_265) (span_ok c8_266))))) (range_split (range_split (range_split (span_ok c8_267) (range_split (span_ok c8_268) (span_ok c8_269))) (range_split (span_ok c8_270) (range_split (span_ok c8_271) (span_ok c8_272)))) (range_split (range_split (span_ok c8_273) (range_split (span_ok c8_274) (span_ok c8_275))) (range_split (span_ok c8_276) (range_split (span_ok c8_277) (span_ok c8_278)))))))) (range_split (range_split (range_split (range_split (range_split (range_split (span_ok c8_279) (span_ok c8_280)) (range_split (span_ok c8_281) (range_split (span_ok c8_282) (span_ok c8_283)))) (range_split (range_split (span_ok c8_284) (range_split (span_ok c8_285) (span_ok c8_286))) (range_split (span_ok c8_287) (range_split (span_ok c8_288) (span_ok c8_289))))) (range_split (range_split (range_split (span_ok c8_290) (range_split (span_ok c8_291) (span_ok c8_292))) (range_split (span_ok c8_293) (range_split (span_ok c8_294) (span_ok c8_295)))) (range_split (range_split (span_ok c8_296) (range_split (span_ok c8_297) (span_ok c8_298))) (range_split (span_ok c8_299) (range_split (span_ok c8_300) (span_ok c8_301)))))) (range_split (range_split (range_split (range_split (span_ok c8_302) (range_split (span_ok c8_303) (span_ok c8_304))) (range_split (span_ok c8_305) (range_split (span_ok c8_306) (span_ok c8_307)))) (range_split (range_split (span_ok c8_308) (range_split (span_ok c8_309) (span_ok c8_310))) (range_split (span_ok c8_311) (range_split (span_ok c8_312) (span_ok c8_313))))) (range_split (range_split (range_split (span_ok c8_314) (range_split (span_ok c8_315) (span_ok c8_316))) (range_split (span_ok c8_317) (range_split (span_ok c8_318) (span_ok c8_319)))) (range_split (range_split (span_ok c8_320) (range_split (span_ok c8_321) (span_ok c8_322))) (range_split (span_ok c8_323) (range_split (span_ok c8_324) (span_ok c8_325))))))) (range_split (range_split (range_split (range_split (range_split (span_ok c8_326) (span_ok c8_327)) (range_split (span_ok c8_328) (range_split (span_ok c8_329) (span_ok c8_330)))) (range_split (range_split (span_ok c8_331) (range_split (span_ok c8_332) (span_ok c8_333))) (range_split (span_ok c8_334) (range_split (span_ok c8_335) (span_ok c8_336))))) (range_split (range_split (range_split (span_ok c8_337) (range_split (span_ok c8_338) (span_ok c8_339))) (range_split (span_ok c8_340) (range_split (span_ok c8_341) (span_ok c8_342)))) (range_split (range_split (span_ok c8_343) (range_split (span_ok c8_344) (span_ok c8_345))) (range_split (span_ok c8_346) (range_split (span_ok c8_347) (span_ok c8_348)))))) (range_split (range_split (range_split (range_split (span_ok c8_349) (range_split (span_ok c8_350) (span_ok c8_351))) (range_split (span_ok c8_352) (range_split (span_ok c8_353) (span_ok c8_354)))) (range_split (range_split (span_ok c8_355) (range_split (span_ok c8_356) (span_ok c8_357))) (range_split (span_ok c8_358) (range_split (span_ok c8_359) (span_ok c8_360))))) (range_split (range_split (range_split (span_ok c8_361) (range_split (span_ok c8_362) (span_ok c8_363))) (range_split (span_ok c8_364) (range_split (span_ok c8_365) (span_ok c8_366)))) (range_split (range_split (span_ok c8_367) (range_split (span_ok c8_368) (span_ok c8_369))) (range_split (span_ok c8_370) (range_split (span_ok c8_371) (span_ok c8_372))))))))))

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c9_0 : layerBlock 9 1 0 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c9_1 : layerBlock 9 1 1 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c9_2 : layerBlock 9 1 2 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c9_3 : layerBlock 9 1 3 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c9_4 : layerBlock 9 1 4 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c9_5 : layerBlock 9 1 5 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c9_6 : layerBlock 9 1 6 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c9_7 : layerBlock 9 1 7 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c9_8 : layerBlock 9 1 8 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c9_9 : layerBlock 9 1 9 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c9_10 : layerBlock 9 1 10 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c9_11 : layerBlock 9 1 11 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c9_12 : layerBlock 9 1 12 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c9_13 : layerBlock 9 1 13 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c9_14 : layerBlock 9 1 14 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c9_15 : layerBlock 9 1 15 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c9_16 : layerBlock 9 1 16 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c9_17 : layerBlock 9 1 17 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c9_18 : layerBlock 9 1 18 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c9_19 : layerBlock 9 1 19 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c9_20 : layerBlock 9 1 20 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c9_21 : layerBlock 9 1 21 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c9_22 : layerBlock 9 1 22 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c9_23 : layerBlock 9 1 23 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c9_24 : layerBlock 9 1 24 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c9_25 : layerBlock 9 1 25 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c9_26 : layerBlock 9 1 26 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c9_27 : layerBlock 9 1 27 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c9_28 : layerBlock 9 1 28 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c9_29 : layerBlock 9 1 29 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c9_30 : layerBlock 9 1 30 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c9_31 : layerBlock 9 1 31 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c9_32 : layerBlock 9 1 32 = true := by decide +kernel

private theorem layer9 : ∀ i, 0 ≤ i → i < stateCount 9 → caseClosed 9 i = true :=
  (range_split (range_split (range_split (range_split (range_split (span_ok c9_0) (span_ok c9_1)) (range_split (span_ok c9_2) (span_ok c9_3))) (range_split (range_split (span_ok c9_4) (span_ok c9_5)) (range_split (span_ok c9_6) (span_ok c9_7)))) (range_split (range_split (range_split (span_ok c9_8) (span_ok c9_9)) (range_split (span_ok c9_10) (span_ok c9_11))) (range_split (range_split (span_ok c9_12) (span_ok c9_13)) (range_split (span_ok c9_14) (span_ok c9_15))))) (range_split (range_split (range_split (range_split (span_ok c9_16) (span_ok c9_17)) (range_split (span_ok c9_18) (span_ok c9_19))) (range_split (range_split (span_ok c9_20) (span_ok c9_21)) (range_split (span_ok c9_22) (span_ok c9_23)))) (range_split (range_split (range_split (span_ok c9_24) (span_ok c9_25)) (range_split (span_ok c9_26) (span_ok c9_27))) (range_split (range_split (span_ok c9_28) (span_ok c9_29)) (range_split (span_ok c9_30) (range_split (span_ok c9_31) (span_ok c9_32)))))))

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c10_0 : layerBlock 10 1 0 = true := by decide +kernel

private theorem layer10 : ∀ i, 0 ≤ i → i < stateCount 10 → caseClosed 10 i = true :=
  (span_ok c10_0)

set_option maxHeartbeats 2000000 in
private theorem allCases (s : Nat) (hs : s ≤ 10) :
    ∀ i < stateCount s, caseClosed s i = true := by
  intro i hi
  interval_cases s <;> first | exact layer3 i (Nat.zero_le _) hi | exact layer4 i (Nat.zero_le _) hi | exact layer5 i (Nat.zero_le _) hi | exact layer6 i (Nat.zero_le _) hi | exact layer7 i (Nat.zero_le _) hi | exact layer8 i (Nat.zero_le _) hi | exact layer9 i (Nat.zero_le _) hi | exact layer10 i (Nat.zero_le _) hi | simp [stateCount] at hi

private theorem pairFirst : ∀ r ∈ pairs.map Prod.fst, domain.testBit r = true := by
  intro r hr
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
  have h := List.all_eq_true.1 pairsValid p hp
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1

private theorem pairSecond : ∀ r ∈ pairs.map Prod.snd, domain.testBit r = true := by
  intro r hr
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
  have h := List.all_eq_true.1 pairsValid p hp
  simp only [Bool.and_eq_true] at h
  exact h.1.1.2

private theorem closedLayer (s : Nat) (hs : s ≤ 10) :
    ∀ i < stateCount s, ¬ RunD domain (target &&& domain) s (stateAt s i) := by
  induction s with
  | zero =>
    intro i hi hr
    have hc := allCases 0 hs i hi
    simp [caseClosed, zero_done hr rfl] at hc
  | succ s ih =>
    intro i hi hr
    set ws := stateAt (s + 1) i with hws
    have hc := allCases (s + 1) hs i hi
    change !(nextD_cov domain (maskP pairs.length) s (s + 2 - ws.length)
      (ws.map (decorate pairs)) (fun zs => escapes s (zs.map Prod.fst))) = true at hc
    unfold decorate at hc
    rw [nextD_cov_eq, nextD_decor_eq domainValid pairs pairFirst pairSecond] at hc
    have hf : (fun zs : List Nat =>
        coversD (maskP pairs.length) s (zs.map (decorate pairs)) &&
          escapes s ((zs.map (decorate pairs)).map Prod.fst)) =
        (fun zs => coversP pairs s zs && escapes s zs) := by
      funext zs
      have he : (zs.map (decorate pairs)).map Prod.fst = zs := by
        simp [List.map_map, decorate, Function.comp_def]
      rw [he, show coversD (maskP pairs.length) s (zs.map (decorate pairs)) =
        coversP pairs s zs from coversD_eq pairs s zs]
    change !(nextD domain (s + 2 - ws.length) ws
      (fun zs => coversD (maskP pairs.length) s (zs.map (decorate pairs)) &&
        escapes s ((zs.map (decorate pairs)).map Prod.fst))) = true at hc
    rw [hf] at hc
    have hn := nextD_complete hr s rfl ws (List.Perm.refl _)
      (fun zs => coversP pairs s zs && escapes s zs) (fun zs hz => by
        have hp := coversP_ok domainValid pairs pairsValid hz
        simp only [hp, Bool.true_and, escapes]
        split
        · rename_i hz0
          simp [zero_done hz hz0]
        · simp only [projectCut_no hz, Bool.not_false, Bool.true_and]
          cases he : known s zs
          · rfl
          · obtain ⟨j, hj, per⟩ := known_row he
            exact absurd (Run.perm per hz) (ih (by omega) j hj))
    simp [hn] at hc

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem rootKnown : ∀ i : Fin 5, known (i.val + 6) roots = true := by
  decide +kernel

private theorem root_impossible {s : Nat} (hs : s ≤ 10) :
    ¬ RunD domain (target &&& domain) s roots := by
  intro hr
  have hl := run_len hr
  have hlen : roots.length = 7 := by decide +kernel
  let i : Fin 5 := ⟨s - 6, by omega⟩
  have he : i.val + 6 = s := by dsimp [i]; omega
  obtain ⟨j, hj, per⟩ := known_row (rootKnown i)
  rw [he] at hj per
  exact closedLayer s hs j hj (Run.perm per hr)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem rootFilter : roots.sublists.all
    (fun ws => !unorientedCov pairs ws || ws == roots) = true := by decide +kernel

private theorem root_run {s : Nat} {ws : List Nat}
    (hnd : ws.Nodup) (hsub : ∀ w ∈ ws, w ∈ roots)
    (h : RunD domain (target &&& domain) s ws) :
    RunD domain (target &&& domain) s roots := by
  let wsub := roots.filter (fun w => decide (w ∈ ws))
  have hperm : ws.Perm wsub := by
    have hn : roots.Nodup := by decide +kernel
    have hn' : wsub.Nodup := List.Nodup.filter _ hn
    apply (List.perm_ext_iff_of_nodup hnd hn').2
    intro x
    simp only [wsub, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hsub x hx, hx⟩, And.right⟩
  have hsub' : wsub.Sublist roots := List.filter_sublist
  have hrun := Run.perm hperm h
  have hcov := unorientedCov_ok domainValid pairs pairsValid hrun
  have hcheck := List.all_eq_true.1 rootFilter wsub (List.mem_sublists.2 hsub')
  simp [hcov] at hcheck
  exact hcheck ▸ hrun

private theorem lowerDomain : Lower domain roots target 11 := by
  intro p bank hr ha
  by_contra! hp
  have hn : ¬ IsConst domain target := by unfold IsConst; decide +kernel
  obtain ⟨s, ws, hs, hnd, hsub, hrun⟩ := reach_to_run domainValid hn hr ha
  have hroots : roots.map (· &&& domain) = roots := by decide +kernel
  rw [hroots] at hsub
  exact root_impossible (by omega) (root_run hnd hsub hrun)

private def posted (x : Fin 7 → Bool) : Bool := target.testBit (tableIndex x)
private def liftInput (p : Fin 7) : Fin 8 := p.castSucc
private def lifted (x : Fin 8 → Bool) : Bool := posted (x ∘ liftInput)
private def target8 : Nat := target * (2 ^ 128 + 1)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem liftedTable : ∀ r : Fin 256, target8.testBit r.val = lifted (pt8 r.val) := by
  decide +kernel

private theorem liftedLower : Lower mask256 xs256 target8 11 := by
  have h := lower_slice (d := mask256) (dSub := domain) (T := target8) (TSub := target)
    (roots := xs256) (rootsSub := roots) (L := 11)
    (by decide +kernel) domainValid (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) []
    (by simp) (by simp) lowerDomain
  simpa using h

theorem numLower : ∀ t : Nat, HasCircuitSize 7
    (fun x : Fin 7 → Bool => ((18446461494922838016 * 2 ^ 64 + 18442240474082181120) : Nat).testBit (tableIndex x)) t →
    11 ≤ t := by
  intro t h
  have h8 : HasCircuitSize 8 lifted t := FirstGateRelabel.relabel_size liftInput posted t h
  exact lower_to_circuit lifted target8 11 liftedTable liftedLower t h8

end FirstGate109479

open PEqualNP.MetaComplexity in
theorem numLower : ∀ t : Nat, HasCircuitSize 7
    (fun x : Fin 7 → Bool => ((18446461494922838016 * 2 ^ 64 + 18442240474082181120) : Nat).testBit (tableIndex x)) t →
    11 ≤ t := FirstGate109479.numLower

end Lower

namespace Upper

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def upperCircuit : Circuit :=
  ⟨[⟨.or, [1, 3]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.or, [8, 11]⟩,
    ⟨.and, [6, 12]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [13, 16]⟩], 17⟩

private def upperTable : ℕ :=
  0xFFFEFEFEFFCC0000 * 2 ^ 64 + 0xFFF0000000000000

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem numUpper : HasCircuitSize 7 (fun x => upperTable.testBit (tableIndex x)) 11 := by
  refine ⟨upperCircuit, by simp [FanInTwo, upperCircuit], by decide, ?_⟩
  have checked : ∀ a b c d e f g : Bool,
      let x : Fin 7 → Bool := ![a, b, c, d, e, f, g]
      upperCircuit.eval (List.ofFn x) = upperTable.testBit (tableIndex x) := by decide +kernel
  intro x
  have hx : x = ![x 0, x 1, x 2, x 3, x 4, x 5, x 6] := by
    funext i
    fin_cases i <;> rfl
  simpa only [← hx] using checked (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)

end Upper

end PEqualNP.Outside.V_meta_109479__k11

theorem PEqualNP.Outside.V_meta_109479__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => ((18446461494922838016 * 2 ^ 64 + 18442240474082181120) : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => ((18446461494922838016 * 2 ^ 64 + 18442240474082181120) : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_109479__k11.Upper.numUpper, PEqualNP.Outside.V_meta_109479__k11.Lower.numLower⟩
