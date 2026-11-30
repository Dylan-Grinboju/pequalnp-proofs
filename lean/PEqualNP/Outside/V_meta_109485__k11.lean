import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_109485__k11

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

namespace FirstGate109485

open PEqualNP.MetaComplexity
open FirstGateKernel

private def target : Nat := 340277170581876872564418986733949943808
private def domain : Nat := 2 ^ 128 - 1
private def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
private def pairs : List (Nat × Nat) := [(24, 56), (31, 56), (40, 56), (47, 56), (48, 56), (55, 56), (79, 56), (83, 56), (90, 56), (101, 56), (112, 56), (25, 57), (41, 57), (49, 57), (26, 58), (42, 58), (50, 58), (27, 59), (43, 59), (51, 59), (28, 60), (44, 60), (52, 60), (29, 61), (45, 61), (53, 61), (30, 62), (46, 62), (54, 62), (31, 63), (47, 63), (55, 63), (20, 84), (31, 84), (47, 84), (55, 84), (68, 84), (79, 84), (80, 84), (83, 84), (90, 84), (101, 84), (112, 84), (21, 85), (69, 85), (81, 85), (22, 86), (70, 86), (82, 86), (23, 87), (71, 87), (83, 87), (25, 89), (31, 89), (47, 89), (55, 89), (73, 89), (79, 89), (81, 89), (83, 89), (88, 89), (90, 89), (101, 89), (112, 89), (27, 91), (75, 91), (83, 91), (90, 91), (28, 92), (76, 92), (88, 92), (29, 93), (77, 93), (30, 94), (78, 94), (90, 94), (31, 95), (79, 95), (31, 98), (34, 98), (47, 98), (55, 98), (66, 98), (79, 98), (83, 98), (90, 98), (96, 98), (101, 98), (112, 98), (35, 99), (67, 99), (97, 99), (38, 102), (70, 102), (100, 102), (39, 103), (71, 103), (101, 103), (31, 104), (40, 104), (47, 104), (55, 104), (72, 104), (79, 104), (83, 104), (90, 104), (96, 104), (101, 104), (112, 104), (41, 105), (73, 105), (97, 105), (42, 106), (74, 106), (43, 107), (75, 107), (44, 108), (76, 108), (100, 108), (45, 109), (77, 109), (101, 109), (46, 110), (78, 110), (47, 111), (79, 111), (31, 113), (47, 113), (49, 113), (55, 113), (79, 113), (81, 113), (83, 113), (90, 113), (97, 113), (101, 113), (112, 113), (50, 114), (82, 114), (112, 114), (51, 115), (83, 115), (52, 116), (100, 116), (112, 116), (53, 117), (101, 117), (54, 118), (55, 119), (88, 120), (112, 120), (90, 122)]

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

private def sliceDomain14 : Nat := 2668881309183831085987251822994260482

private def sliceRoots14 : List Nat := [2658496557008018513668235278935917056, 2668840585908289272491272647081066496, 2668881308562433733078878540452069376, 2668881309183831085842571477318107136]

private def slicePairs14 : List (Nat × Nat) := [(1, 57), (1, 89), (1, 105), (1, 113), (1, 121), (9, 57), (9, 89), (9, 105), (9, 113), (9, 121), (17, 57), (17, 89), (17, 105), (17, 113), (17, 121), (25, 57), (25, 89), (25, 105), (25, 113), (25, 121), (33, 57), (33, 89), (33, 105), (33, 113), (33, 121), (41, 57), (41, 89), (41, 105), (41, 113), (41, 121), (49, 57), (49, 89), (49, 105), (49, 113), (49, 121), (65, 57), (65, 89), (65, 105), (65, 113), (65, 121), (73, 57), (73, 89), (73, 105), (73, 113), (73, 121), (81, 57), (81, 89), (81, 105), (81, 113), (81, 121), (97, 57), (97, 89), (97, 105), (97, 113), (97, 121)]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor14 : Lower sliceDomain14 sliceRoots14 target 7 := by
  apply checked_lower (ps := slicePairs14) (by decide +kernel) (by unfold IsConst; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro k
  fin_cases k <;> decide +kernel

private def sliceDomain5 : Nat := 45370982256125128461783280990902428194

private def sliceRoots5 : List Nat := [42702100946941297375796029167908167712, 45194441469136314732359999741910589952, 45370289960440917632351635000378130432, 45370982245561373462340935187685179392, 45370982256125128459323715114407821312]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor5 : Lower sliceDomain5 sliceRoots5 target 8 := by
  exact lower_slice (dSub := sliceDomain14) (rootsSub := sliceRoots14) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(42702100946941297375796029167908167712, 81, 85)] (by decide +kernel) (by decide +kernel) sliceFloor14

private def sliceDomain2 : Nat := 226854911280625642308916404954512140970

private def sliceRoots2 : List Nat := [181483929024500513847133123963609712776, 213510504734706486878980145839540838560, 225972207345681573661799998709552949760, 226851449802204588161758175001890652160, 226854911227806867311704675938425896960, 226854911280625642296618575572039106560]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor2 : Lower sliceDomain2 sliceRoots2 target 9 := by
  exact lower_slice (dSub := sliceDomain5) (rootsSub := sliceRoots5) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(181483929024500513847133123963609712776, 97, 99)] (by decide +kernel) (by decide +kernel) sliceFloor5

private def sliceDomain3 : Nat := 68056473384187692692674921486353642291

private def sliceRoots3 : List Nat := [45370982256125128461783280990902428194, 64053151420411946063694043751862251568, 67791662203704472098539999612865884928, 68055434940661376448527452500567195648, 68056473368342060193511402781527769088, 68056473384187692688985572671611731968]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor3 : Lower sliceDomain3 sliceRoots3 target 9 := by
  exact lower_slice (dSub := sliceDomain5) (rootsSub := sliceRoots5) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(45370982256125128461783280990902428194, 88, 89)] (by decide +kernel) (by decide +kernel) sliceFloor5

private def sliceDomain11 : Nat := 13344406545919155429936259114971302410

private def sliceRoots11 : List Nat := [10675525236735324343949007291977041928, 13292482785040092568341176394679585280, 13344202929541446362456363235405332480, 13344406542812168665394392702260346880, 13344406545919155429212857386590535680]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor11 : Lower sliceDomain11 sliceRoots11 target 8 := by
  exact lower_slice (dSub := sliceDomain14) (rootsSub := sliceRoots14) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(10675525236735324343949007291977041928, 97, 99)] (by decide +kernel) (by decide +kernel) sliceFloor14

private def sliceDomain9 : Nat := 20016609818878733144904388672456953615

private def sliceRoots9 : List Nat := [13344406545919155429936259114971302410, 16013287855102986515923510937965562892, 19938724177560138852511764592019377920, 20016304394312169543684544853107998720, 20016609814218252998091589053390520320, 20016609818878733143819286079885803520]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor9 : Lower sliceDomain9 sliceRoots9 target 9 := by
  exact lower_slice (dSub := sliceDomain11) (rootsSub := sliceRoots11) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(13344406545919155429936259114971302410, 88, 89)] (by decide +kernel) (by decide +kernel) sliceFloor11

private def sliceDomain12 : Nat := 4003321963775746628980877734491390723

private def sliceRoots12 : List Nat := [2668881309183831085987251822994260482, 3987744835512027770502352918403875584, 4003260878862433908736908970621599744, 4003321962843650599618317810678104064, 4003321963775746628763857215977160704]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor12 : Lower sliceDomain12 sliceRoots12 target 8 := by
  exact lower_slice (dSub := sliceDomain14) (rootsSub := sliceRoots14) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(2668881309183831085987251822994260482, 88, 89)] (by decide +kernel) (by decide +kernel) sliceFloor14

private def sliceDomain22 : Nat := 21351050473470648687898014583954083856

private def sliceRoots22 : List Nat := [21267972456064148109345882231487336448, 21350724687266314179930181176648531968, 21351050468499469864631028323616555008, 21351050473470648686740571818544857088]

private def slicePairs22 : List (Nat × Nat) := [(4, 60), (4, 84), (4, 92), (4, 108), (4, 116), (4, 124), (12, 60), (12, 84), (12, 92), (12, 108), (12, 116), (12, 124), (20, 60), (20, 84), (20, 92), (20, 108), (20, 116), (20, 124), (28, 60), (28, 84), (28, 92), (28, 108), (28, 116), (28, 124), (36, 60), (36, 84), (36, 92), (36, 108), (36, 116), (36, 124), (44, 60), (44, 84), (44, 92), (44, 108), (44, 116), (44, 124), (52, 60), (52, 84), (52, 92), (52, 108), (52, 116), (52, 124), (68, 60), (68, 84), (68, 92), (68, 108), (68, 116), (68, 124), (76, 60), (76, 84), (76, 92), (76, 108), (76, 116), (76, 124), (100, 60), (100, 84), (100, 92), (100, 108), (100, 116), (100, 124)]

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
    [(21351050473470648687898014583954083856, 80, 84)] (by decide +kernel) (by decide +kernel) sliceFloor22

private def sliceDomain1 : Nat := 113427455640312821154458202477256070485

private def sliceRoots1 : List Nat := [90741964512250256923566561981804856388, 106755252367353243439490072919770419280, 112986103672840786830899999354776474880, 113425724901102294080879087500945326080, 113427455613903433655852337969212948480, 113427455640312821148309287786019553280]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor1 : Lower sliceDomain1 sliceRoots1 target 7 := by
  exact lower_slice (dSub := sliceDomain4) (rootsSub := sliceRoots4) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(90741964512250256923566561981804856388, 96, 98)] (by decide +kernel) (by decide +kernel) sliceFloor4

private def sliceDomain25 : Nat := 85404201893882594751592058335816335424

private def sliceRoots25 : List Nat := [85071889824256592437383528925949345792, 85402898749065256719720724706594127872, 85404201873997879458524113294466220032, 85404201893882594746962287274179428352]

private def slicePairs25 : List (Nat × Nat) := [(6, 62), (6, 86), (6, 94), (6, 102), (6, 110), (6, 118), (6, 126), (14, 62), (14, 86), (14, 94), (14, 102), (14, 110), (14, 118), (14, 126), (22, 62), (22, 86), (22, 94), (22, 102), (22, 110), (22, 118), (22, 126), (30, 62), (30, 86), (30, 94), (30, 102), (30, 110), (30, 118), (30, 126), (38, 62), (38, 86), (38, 94), (38, 102), (38, 110), (38, 118), (38, 126), (46, 62), (46, 86), (46, 94), (46, 102), (46, 110), (46, 118), (46, 126), (54, 62), (54, 86), (54, 94), (54, 102), (54, 110), (54, 118), (54, 126), (70, 62), (70, 86), (70, 94), (70, 102), (70, 110), (70, 118), (70, 126), (78, 62), (78, 86), (78, 94), (78, 102), (78, 110), (78, 118), (78, 126)]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor25 : Lower sliceDomain25 sliceRoots25 target 5 := by
  apply checked_lower (ps := slicePairs25) (by decide +kernel) (by unfold IsConst; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro k
  fin_cases k <;> decide +kernel

private def sliceDomain7 : Nat := 90741964512250256923566561981804856388

private def sliceRoots7 : List Nat := [85404201893882594751592058335816335424, 90388882938272629464719999483821179904, 90740579920881835264703270000756260864, 90741964491122746924681870375370358784, 90741964512250256918647430228815642624]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor7 : Lower sliceDomain7 sliceRoots7 target 6 := by
  exact lower_slice (dSub := sliceDomain25) (rootsSub := sliceRoots25) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(85404201893882594751592058335816335424, 82, 86)] (by decide +kernel) (by decide +kernel) sliceFloor25

private def sliceDomain6 : Nat := 272225893536750770770699685945414569164

private def sliceRoots6 : List Nat := [181483929024500513847133123963609712776, 256212605681647784254776175007449006272, 271166648814817888394159998451463539712, 272221739762645505794109810002268782592, 272225893473368240774045611126111076352, 272225893536750770755942290686446927872]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor6 : Lower sliceDomain6 sliceRoots6 target 7 := by
  exact lower_slice (dSub := sliceDomain7) (rootsSub := sliceRoots7) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(181483929024500513847133123963609712776, 90, 91)] (by decide +kernel) (by decide +kernel) sliceFloor7

private def sliceDomain167 : Nat := 45370289960440917632351635000378130432

private def sliceRoots167 : List Nat := [42701449374532628359860362353297063936, 45193751867209630015105130584034246656, 45370289949877323820559005271222910976, 45370289960440917629892106653307764736]

private def slicePairs167 : List (Nat × Nat) := [(17, 57), (17, 61), (17, 85), (17, 89), (17, 93), (17, 113), (17, 117), (17, 121), (17, 125), (21, 57), (21, 61), (21, 85), (21, 89), (21, 93), (21, 113), (21, 117), (21, 121), (21, 125), (25, 57), (25, 61), (25, 85), (25, 89), (25, 93), (25, 113), (25, 117), (25, 121), (25, 125), (29, 57), (29, 61), (29, 85), (29, 89), (29, 93), (29, 113), (29, 117), (29, 121), (29, 125), (49, 57), (49, 61), (49, 85), (49, 89), (49, 93), (49, 113), (49, 117), (49, 121), (49, 125), (53, 57), (53, 61), (53, 85), (53, 89), (53, 93), (53, 113), (53, 117), (53, 121), (53, 125), (81, 57), (81, 61), (81, 85), (81, 89), (81, 93), (81, 113), (81, 117), (81, 121), (81, 125)]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor167 : Lower sliceDomain167 sliceRoots167 target 5 := by
  apply checked_lower (ps := slicePairs167) (by decide +kernel) (by unfold IsConst; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro k
  fin_cases k <;> decide +kernel

private def sliceDomain165 : Nat := 68055434940661376448527452500567195648

private def sliceRoots165 : List Nat := [45370289960440917632351635000378130432, 64052174061798942539790543529945595904, 67790627800814445022657695876051369984, 68055434924815985730838507906834366464, 68055434940661376444838159979961647104]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor165 : Lower sliceDomain165 sliceRoots165 target 6 := by
  exact lower_slice (dSub := sliceDomain167) (rootsSub := sliceRoots167) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(45370289960440917632351635000378130432, 88, 89)] (by decide +kernel) (by decide +kernel) sliceFloor167

private def sliceDomain162 : Nat := 340277174703306882242637262502835978240

private def sliceRoots162 : List Nat := [226851449802204588161758175001890652160, 272221739762645505794109810002268782592, 320260870308994712698952717649727979520, 338953139004072225113288479380256849920, 340277174624079928654192539534171832320, 340277174703306882224190799899808235520]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor162 : Lower sliceDomain162 sliceRoots162 target 7 := by
  exact lower_slice (dSub := sliceDomain165) (rootsSub := sliceRoots165) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(272221739762645505794109810002268782592, 112, 114)] (by decide +kernel) (by decide +kernel) sliceFloor165

private def sliceDomain490 : Nat := 22685491122780686731170467593842589696

private def sliceRoots490 : List Nat := [21351050468499469864631028323616555008, 22597220729306831918986924918380167168, 22685144974938661910279502635611455488, 22685491122780686729940684655881617408]

private def slicePairs490 : List (Nat × Nat) := [(32, 56), (32, 60), (32, 104), (32, 108), (32, 116), (32, 120), (32, 124), (36, 56), (36, 60), (36, 104), (36, 108), (36, 116), (36, 120), (36, 124), (40, 56), (40, 60), (40, 104), (40, 108), (40, 116), (40, 120), (40, 124), (44, 56), (44, 60), (44, 104), (44, 108), (44, 116), (44, 120), (44, 124), (48, 56), (48, 60), (48, 104), (48, 108), (48, 116), (48, 120), (48, 124), (52, 56), (52, 60), (52, 104), (52, 108), (52, 116), (52, 120), (52, 124), (96, 56), (96, 60), (96, 104), (96, 108), (96, 116), (96, 120), (96, 124), (100, 56), (100, 60), (100, 104), (100, 108), (100, 116), (100, 120), (100, 124), (112, 56), (112, 60), (112, 104), (112, 108), (112, 116), (112, 120), (112, 124)]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor490 : Lower sliceDomain490 sliceRoots490 target 5 := by
  apply checked_lower (ps := slicePairs490) (by decide +kernel) (by unfold IsConst; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro k
  fin_cases k <;> decide +kernel

private def sliceDomain487 : Nat := 113427455613903433655852337969212948480

private def sliceRoots487 : List Nat := [90741964491122746924681870375370358784, 106755252342497349323155141618082775040, 112986103646534159594934624591900835840, 113425724874693309551397513178057277440, 113427455613903433649703423279408087040]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor487 : Lower sliceDomain487 sliceRoots487 target 6 := by
  exact lower_slice (dSub := sliceDomain490) (rootsSub := sliceRoots490) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(90741964491122746924681870375370358784, 96, 98)] (by decide +kernel) (by decide +kernel) sliceFloor490

private def sliceDomain486 : Nat := 340282366841710300967557013907638845440

private def sliceRoots486 : List Nat := [226854911227806867311704675938425896960, 272225893473368240774045611126111076352, 320265757027492047969465424854248325120, 338958310939602478784803873775702507520, 340277174624079928654192539534171832320, 340282366841710300949110269838224261120]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor486 : Lower sliceDomain486 sliceRoots486 target 7 := by
  exact lower_slice (dSub := sliceDomain487) (rootsSub := sliceRoots487) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(226854911227806867311704675938425896960, 112, 113)] (by decide +kernel) (by decide +kernel) sliceFloor487

private def sliceDomain1463 : Nat := 45370982256125128459323715114407821312

private def sliceRoots1463 : List Nat := [42702100946941297373481143637089714176, 45194441469136314729910004160655261696, 45370289960440917629892106653307764736, 45370982245561373459881369311763234816]

private def slicePairs1463 : List (Nat × Nat) := [(65, 85), (65, 89), (65, 93), (65, 105), (65, 109), (65, 113), (65, 117), (65, 121), (65, 125), (69, 85), (69, 89), (69, 93), (69, 105), (69, 109), (69, 113), (69, 117), (69, 121), (69, 125), (73, 85), (73, 89), (73, 93), (73, 105), (73, 109), (73, 113), (73, 117), (73, 121), (73, 125), (77, 85), (77, 89), (77, 93), (77, 105), (77, 109), (77, 113), (77, 117), (77, 121), (77, 125), (81, 85), (81, 89), (81, 93), (81, 105), (81, 109), (81, 113), (81, 117), (81, 121), (81, 125), (97, 85), (97, 89), (97, 93), (97, 105), (97, 109), (97, 113), (97, 117), (97, 121), (97, 125), (101, 85), (101, 89), (101, 93), (101, 105), (101, 109), (101, 113), (101, 117), (101, 121), (101, 125)]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor1463 : Lower sliceDomain1463 sliceRoots1463 target 5 := by
  apply checked_lower (ps := slicePairs1463) (by decide +kernel) (by unfold IsConst; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro k
  fin_cases k <;> decide +kernel

private def sliceDomain1460 : Nat := 226854911280625642296618575572039106560

private def sliceRoots1460 : List Nat := [181483929024500513837294860457631285248, 213510504734706486867405718185448570880, 225972207345681573649550020803276308480, 226851449802204588149460533266538823680, 226854911227806867299406846558816174080]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor1460 : Lower sliceDomain1460 sliceRoots1460 target 6 := by
  exact lower_slice (dSub := sliceDomain1463) (rootsSub := sliceRoots1463) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(181483929024500513837294860457631285248, 97, 99)] (by decide +kernel) (by decide +kernel) sliceFloor1463

private def sliceDomain1458 : Nat := 340282366920938463444927863358058659840

private def sliceRoots1458 : List Nat := [226854911280625642296618575572039106560, 272225893536750770755942290686446927872, 320265757102059730301108577278172856320, 338958311018522360474325031204914462720, 340277174703306882224190799899808235520, 340282366841710300949110269838224261120]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor1458 : Lower sliceDomain1458 sliceRoots1458 target 7 := by
  exact lower_slice (dSub := sliceDomain1460) (rootsSub := sliceRoots1460) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(226854911280625642296618575572039106560, 88, 89)] (by decide +kernel) (by decide +kernel) sliceFloor1460

private def sliceDomain19 : Nat := 106755252367353243439490072919770419280

private def sliceRoots19 : List Nat := [85404201893882594751592058335816335424, 106339862280320740546729411157436682240, 106753623436331570899650905883242659840, 106755252342497349323155141618082775040, 106755252367353243433702859092724285440]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor19 : Lower sliceDomain19 sliceRoots19 target 6 := by
  exact lower_slice (dSub := sliceDomain22) (rootsSub := sliceRoots22) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(85404201893882594751592058335816335424, 100, 102)] (by decide +kernel) (by decide +kernel) sliceFloor22

private def sliceDomain58 : Nat := 22597220734568157366179999870955294976

private def sliceRoots58 : List Nat := [21267972456064148109345882231487336448, 22596875933604815007552565292017123328, 22597220729306831918986924918380167168, 22597220734568157364955002080327630848]

private def slicePairs58 : List (Nat × Nat) := [(8, 56), (8, 60), (8, 92), (8, 104), (8, 108), (8, 120), (8, 124), (12, 56), (12, 60), (12, 92), (12, 104), (12, 108), (12, 120), (12, 124), (24, 56), (24, 60), (24, 92), (24, 104), (24, 108), (24, 120), (24, 124), (28, 56), (28, 60), (28, 92), (28, 104), (28, 108), (28, 120), (28, 124), (40, 56), (40, 60), (40, 92), (40, 104), (40, 108), (40, 120), (40, 124), (44, 56), (44, 60), (44, 92), (44, 104), (44, 108), (44, 120), (44, 124), (72, 56), (72, 60), (72, 92), (72, 104), (72, 108), (72, 120), (72, 124), (76, 56), (76, 60), (76, 92), (76, 104), (76, 108), (76, 120), (76, 124), (88, 56), (88, 60), (88, 92), (88, 104), (88, 108), (88, 120), (88, 124)]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor58 : Lower sliceDomain58 sliceRoots58 target 5 := by
  apply checked_lower (ps := slicePairs58) (by decide +kernel) (by unfold IsConst; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro k
  fin_cases k <;> decide +kernel

private def sliceDomain57 : Nat := 67791662203704472098539999612865884928

private def sliceRoots57 : List Nat := [45194441469136314732359999741910589952, 63803917368192444328037646694462009344, 67790627800814445022657695876051369984, 67791662187920495756960774755140501504, 67791662203704472094865006240982892544]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor57 : Lower sliceDomain57 sliceRoots57 target 6 := by
  exact lower_slice (dSub := sliceDomain58) (rootsSub := sliceRoots58) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(45194441469136314732359999741910589952, 88, 89)] (by decide +kernel) (by decide +kernel) sliceFloor58

private def sliceDomain489 : Nat := 68056473368342060193511402781527769088

private def sliceRoots489 : List Nat := [45370982245561373462340935187685179392, 64053151405498409593893084970849665024, 67791662187920495756960774755140501504, 68055434924815985730838507906834366464, 68056473368342060189822053967644852224]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor489 : Lower sliceDomain489 sliceRoots489 target 6 := by
  exact lower_slice (dSub := sliceDomain490) (rootsSub := sliceRoots490) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(45370982245561373462340935187685179392, 112, 113)] (by decide +kernel) (by decide +kernel) sliceFloor490

private def sliceDomain1461 : Nat := 68056473384187692688985572671611731968

private def sliceRoots1461 : List Nat := [45370982256125128459323715114407821312, 64053151420411946060221715455634571264, 67791662203704472094865006240982892544, 68055434940661376444838159979961647104, 68056473368342060189822053967644852224]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor1461 : Lower sliceDomain1461 sliceRoots1461 target 6 := by
  exact lower_slice (dSub := sliceDomain1463) (rootsSub := sliceRoots1463) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(45370982256125128459323715114407821312, 88, 89)] (by decide +kernel) (by decide +kernel) sliceFloor1463

private def sliceDomain61 : Nat := 90388882938272629464719999483821179904

private def sliceRoots61 : List Nat := [85071889824256592437383528925949345792, 90387503734419260030210261168068493312, 90388882917227327675947699673520668672, 90388882938272629459820008321310523392]

private def slicePairs61 : List (Nat × Nat) := [(10, 58), (10, 62), (10, 94), (10, 106), (10, 110), (10, 122), (10, 126), (14, 58), (14, 62), (14, 94), (14, 106), (14, 110), (14, 122), (14, 126), (26, 58), (26, 62), (26, 94), (26, 106), (26, 110), (26, 122), (26, 126), (30, 58), (30, 62), (30, 94), (30, 106), (30, 110), (30, 122), (30, 126), (42, 58), (42, 62), (42, 94), (42, 106), (42, 110), (42, 122), (42, 126), (46, 58), (46, 62), (46, 94), (46, 106), (46, 110), (46, 122), (46, 126), (74, 58), (74, 62), (74, 94), (74, 106), (74, 110), (74, 122), (74, 126), (78, 58), (78, 62), (78, 94), (78, 106), (78, 110), (78, 122), (78, 126), (90, 58), (90, 62), (90, 94), (90, 106), (90, 110), (90, 122), (90, 126)]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor61 : Lower sliceDomain61 sliceRoots61 target 5 := by
  apply checked_lower (ps := slicePairs61) (by decide +kernel) (by unfold IsConst; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro k
  fin_cases k <;> decide +kernel

private def sliceDomain60 : Nat := 271166648814817888394159998451463539712

private def sliceRoots60 : List Nat := [180777765876545258929439998967642359808, 255215669472769777312150586777848037376, 271162511203257780090630783504205479936, 271166648751681983027843099020562006016, 271166648814817888379460024963931570176]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor60 : Lower sliceDomain60 sliceRoots60 target 6 := by
  exact lower_slice (dSub := sliceDomain61) (rootsSub := sliceRoots61) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(180777765876545258929439998967642359808, 90, 91)] (by decide +kernel) (by decide +kernel) sliceFloor61

private def sliceDomain170 : Nat := 181481159841763670529406540001512521728

private def sliceRoots170 : List Nat := [170805797498130513439441449413188255744, 180775007468838520060420522336136986624, 181481159799509295282236021084891643904, 181481159841763670519568426613231058944]

private def slicePairs170 : List (Nat × Nat) := [(19, 59), (19, 63), (19, 87), (19, 91), (19, 95), (19, 115), (19, 119), (19, 123), (19, 127), (23, 59), (23, 63), (23, 87), (23, 91), (23, 95), (23, 115), (23, 119), (23, 123), (23, 127), (27, 59), (27, 63), (27, 87), (27, 91), (27, 95), (27, 115), (27, 119), (27, 123), (27, 127), (31, 59), (31, 63), (31, 87), (31, 91), (31, 95), (31, 115), (31, 119), (31, 123), (31, 127), (51, 59), (51, 63), (51, 87), (51, 91), (51, 95), (51, 115), (51, 119), (51, 123), (51, 127), (55, 59), (55, 63), (55, 87), (55, 91), (55, 95), (55, 115), (55, 119), (55, 123), (55, 127), (83, 59), (83, 63), (83, 87), (83, 91), (83, 95), (83, 115), (83, 119), (83, 123), (83, 127)]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor170 : Lower sliceDomain170 sliceRoots170 target 5 := by
  apply checked_lower (ps := slicePairs170) (by decide +kernel) (by unfold IsConst; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro k
  fin_cases k <;> decide +kernel

private def sliceDomain168 : Nat := 272221739762645505794109810002268782592

private def sliceRoots168 : List Nat := [181481159841763670529406540001512521728, 256208696247195770159162174119782383616, 271162511203257780090630783504205479936, 272221739699263942923354031627337465856, 272221739762645505779352639919846588416]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor168 : Lower sliceDomain168 sliceRoots168 target 6 := by
  exact lower_slice (dSub := sliceDomain170) (rootsSub := sliceRoots170) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(181481159841763670529406540001512521728, 90, 91)] (by decide +kernel) (by decide +kernel) sliceFloor170

private def sliceDomain174 : Nat := 4003260878862433908736908970621599744

private def sliceRoots174 : List Nat := [2668840585908289272491272647081066496, 3987683988283202648391629169179492352, 4003260877930352101814029876872609792, 4003260878862433908519891763527155712]

private def slicePairs174 : List (Nat × Nat) := [(16, 56), (16, 57), (16, 89), (16, 113), (16, 120), (16, 121), (17, 56), (17, 57), (17, 89), (17, 113), (17, 120), (17, 121), (24, 56), (24, 57), (24, 89), (24, 113), (24, 120), (24, 121), (25, 56), (25, 57), (25, 89), (25, 113), (25, 120), (25, 121), (48, 56), (48, 57), (48, 89), (48, 113), (48, 120), (48, 121), (49, 56), (49, 57), (49, 89), (49, 113), (49, 120), (49, 121), (80, 56), (80, 57), (80, 89), (80, 113), (80, 120), (80, 121), (81, 56), (81, 57), (81, 89), (81, 113), (81, 120), (81, 121), (88, 56), (88, 57), (88, 89), (88, 113), (88, 120), (88, 121), (112, 56), (112, 57), (112, 89), (112, 113), (112, 120), (112, 121)]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor174 : Lower sliceDomain174 sliceRoots174 target 5 := by
  apply checked_lower (ps := slicePairs174) (by decide +kernel) (by unfold IsConst; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro k
  fin_cases k <;> decide +kernel

private def sliceDomain171 : Nat := 20016304394312169543684544853107998720

private def sliceRoots171 : List Nat := [13344202929541446362456363235405332480, 16013043515449735634947635882486398976, 19938419941416013241958145845897461760, 20016304389651760509070149384363048960, 20016304394312169542599458817635778560]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor171 : Lower sliceDomain171 sliceRoots171 target 6 := by
  exact lower_slice (dSub := sliceDomain174) (rootsSub := sliceRoots174) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(16013043515449735634947635882486398976, 112, 114)] (by decide +kernel) (by decide +kernel) sliceFloor174

private def sliceDomain1469 : Nat := 13344406545919155429212857386590535680

private def sliceRoots1469 : List Nat := [10675525236735324343370285909272428544, 13292482785040092567620589459016253440, 13344202929541446361732972545090519040, 13344406542812168664670990974048010240]

private def slicePairs1469 : List (Nat × Nat) := [(65, 89), (65, 91), (65, 99), (65, 105), (65, 107), (65, 113), (65, 115), (65, 121), (65, 123), (67, 89), (67, 91), (67, 99), (67, 105), (67, 107), (67, 113), (67, 115), (67, 121), (67, 123), (73, 89), (73, 91), (73, 99), (73, 105), (73, 107), (73, 113), (73, 115), (73, 121), (73, 123), (75, 89), (75, 91), (75, 99), (75, 105), (75, 107), (75, 113), (75, 115), (75, 121), (75, 123), (81, 89), (81, 91), (81, 99), (81, 105), (81, 107), (81, 113), (81, 115), (81, 121), (81, 123), (83, 89), (83, 91), (83, 99), (83, 105), (83, 107), (83, 113), (83, 115), (83, 121), (83, 123), (97, 89), (97, 91), (97, 99), (97, 105), (97, 107), (97, 113), (97, 115), (97, 121), (97, 123)]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor1469 : Lower sliceDomain1469 sliceRoots1469 target 5 := by
  apply checked_lower (ps := slicePairs1469) (by decide +kernel) (by unfold IsConst; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro k
  fin_cases k <;> decide +kernel

private def sliceDomain1467 : Nat := 20016609818878733143819286079885803520

private def sliceRoots1467 : List Nat := [13344406545919155429212857386590535680, 16013287855102986515055428863908642816, 19938724177560138851430884188524380160, 20016304394312169542599458817635778560, 20016609814218252997006486461072015360]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor1467 : Lower sliceDomain1467 sliceRoots1467 target 6 := by
  exact lower_slice (dSub := sliceDomain1469) (rootsSub := sliceRoots1469) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(13344406545919155429212857386590535680, 88, 89)] (by decide +kernel) (by decide +kernel) sliceFloor1469

private def sliceDomain1487 : Nat := 882703934944068647068554768762798080

private def sliceRoots1487 : List Nat := [706163147955254917654843815010238464, 830780174065005785476286841188515840, 882690466156438086184671335667466240, 882703934738548121787575278438973440]

private def slicePairs1487 : List (Nat × Nat) := [(65, 85), (65, 87), (65, 99), (65, 103), (65, 113), (65, 115), (65, 117), (65, 119), (67, 85), (67, 87), (67, 99), (67, 103), (67, 113), (67, 115), (67, 117), (67, 119), (69, 85), (69, 87), (69, 99), (69, 103), (69, 113), (69, 115), (69, 117), (69, 119), (71, 85), (71, 87), (71, 99), (71, 103), (71, 113), (71, 115), (71, 117), (71, 119), (81, 85), (81, 87), (81, 99), (81, 103), (81, 113), (81, 115), (81, 117), (81, 119), (83, 85), (83, 87), (83, 99), (83, 103), (83, 113), (83, 115), (83, 117), (83, 119), (97, 85), (97, 87), (97, 99), (97, 103), (97, 113), (97, 115), (97, 117), (97, 119), (101, 85), (101, 87), (101, 99), (101, 103), (101, 113), (101, 115), (101, 117), (101, 119)]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor1487 : Lower sliceDomain1487 sliceRoots1487 target 4 := by
  apply checked_lower (ps := slicePairs1487) (by decide +kernel) (by unfold IsConst; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro k
  fin_cases k <;> decide +kernel

private def sliceDomain29 : Nat := 882703934944068647116406244959191210

private def sliceRoots29 : List Nat := [706163147955254917693124995967352968, 830780174065005785521323524667474080, 882690466156438086232522081719418880, 882703934738548121835426754624225280, 882703934944068647068554768762798080]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor29 : Lower sliceDomain29 sliceRoots29 target 5 := by
  exact lower_slice (dSub := sliceDomain1487) (rootsSub := sliceRoots1487) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(882703934944068647068554768762798080, 21, 85)] (by decide +kernel) (by decide +kernel) sliceFloor1487

private def sliceDomain27 : Nat := 1324055902416102970674609367438786815

private def sliceRoots27 : List Nat := [882703934944068647116406244959191210, 1059244721932882376539687493951029452, 1246170261097508678281985287001211120, 1324035699234657129348783122579128320, 1324055902107822182753140131936337920, 1324055902416102970602832153144197120]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor27 : Lower sliceDomain27 sliceRoots27 target 6 := by
  exact lower_slice (dSub := sliceDomain29) (rootsSub := sliceRoots29) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(882703934944068647116406244959191210, 112, 113)] (by decide +kernel) (by decide +kernel) sliceFloor29

private def sliceDomain1623 : Nat := 68055434940661376444838159979961647104

private def sliceRoots1623 : List Nat := [45370289960440917629892106653307764736, 64052174061798942536318268216434491392, 67790627800814445018982758579261407232, 68055434924815985727149215387087798272]

private def slicePairs1623 : List (Nat × Nat) := [(80, 84), (80, 85), (80, 89), (80, 92), (80, 93), (80, 113), (80, 116), (80, 117), (80, 120), (80, 121), (80, 124), (80, 125), (81, 84), (81, 85), (81, 89), (81, 92), (81, 93), (81, 113), (81, 116), (81, 117), (81, 120), (81, 121), (81, 124), (81, 125), (88, 84), (88, 85), (88, 89), (88, 92), (88, 93), (88, 113), (88, 116), (88, 117), (88, 120), (88, 121), (88, 124), (88, 125), (112, 84), (112, 85), (112, 89), (112, 92), (112, 93), (112, 113), (112, 116), (112, 117), (112, 120), (112, 121), (112, 124), (112, 125)]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor1623 : Lower sliceDomain1623 sliceRoots1623 target 5 := by
  apply checked_lower (ps := slicePairs1623) (by decide +kernel) (by unfold IsConst; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro k
  fin_cases k <;> decide +kernel

private def sliceDomain1620 : Nat := 340277174703306882224190799899808235520

private def sliceRoots1620 : List Nat := [226851449802204588149460533266538823680, 272221739762645505779352639919846588416, 320260870308994712681591341082172456960, 338953139004072225094913792896307036160, 340277174624079928635746076935438991360]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor1620 : Lower sliceDomain1620 sliceRoots1620 target 6 := by
  exact lower_slice (dSub := sliceDomain1623) (rootsSub := sliceRoots1623) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(272221739762645505779352639919846588416, 112, 114)] (by decide +kernel) (by decide +kernel) sliceFloor1623

private def sliceDomain496 : Nat := 6672203271406084332697196351130173440

private def sliceRoots496 : List Nat := [5337762617124867466157757080904138752, 6646241390972597623231448505405931520, 6672101463217253503023383128121016320, 6672203271406084332335495487024005120]

private def slicePairs496 : List (Nat × Nat) := [(32, 56), (32, 58), (32, 98), (32, 104), (32, 106), (32, 114), (32, 120), (32, 122), (34, 56), (34, 58), (34, 98), (34, 104), (34, 106), (34, 114), (34, 120), (34, 122), (40, 56), (40, 58), (40, 98), (40, 104), (40, 106), (40, 114), (40, 120), (40, 122), (42, 56), (42, 58), (42, 98), (42, 104), (42, 106), (42, 114), (42, 120), (42, 122), (48, 56), (48, 58), (48, 98), (48, 104), (48, 106), (48, 114), (48, 120), (48, 122), (50, 56), (50, 58), (50, 98), (50, 104), (50, 106), (50, 114), (50, 120), (50, 122), (96, 56), (96, 58), (96, 98), (96, 104), (96, 106), (96, 114), (96, 120), (96, 122), (112, 56), (112, 58), (112, 98), (112, 104), (112, 106), (112, 114), (112, 120), (112, 122)]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor496 : Lower sliceDomain496 sliceRoots496 target 4 := by
  apply checked_lower (ps := slicePairs496) (by decide +kernel) (by unfold IsConst; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro k
  fin_cases k <;> decide +kernel

private def sliceDomain10 : Nat := 6672203272959577714968129557485651205

private def sliceRoots10 : List Nat := [5337762618367662171974503645988520964, 6646241392520046284170588197339792640, 6672101464770723181228181617702666240, 6672203271406084332697196351130173440, 6672203272959577714606428693295267840]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor10 : Lower sliceDomain10 sliceRoots10 target 5 := by
  exact lower_slice (dSub := sliceDomain496) (rootsSub := sliceRoots496) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(6672203271406084332697196351130173440, 24, 56)] (by decide +kernel) (by decide +kernel) sliceFloor496

private def sliceDomain73 : Nat := 106339862280320740546729411157436682240

private def sliceRoots73 : List Nat := [85071889824256592437383528925949345792, 106338239687552070623776777844786462720, 106339862255561561971703176086494904320, 106339862280320740540964715672130027520]

private def slicePairs73 : List (Nat × Nat) := [(12, 60), (12, 62), (12, 92), (12, 94), (12, 108), (12, 110), (12, 124), (12, 126), (14, 60), (14, 62), (14, 92), (14, 94), (14, 108), (14, 110), (14, 124), (14, 126), (28, 60), (28, 62), (28, 92), (28, 94), (28, 108), (28, 110), (28, 124), (28, 126), (30, 60), (30, 62), (30, 92), (30, 94), (30, 108), (30, 110), (30, 124), (30, 126), (44, 60), (44, 62), (44, 92), (44, 94), (44, 108), (44, 110), (44, 124), (44, 126), (46, 60), (46, 62), (46, 92), (46, 94), (46, 108), (46, 110), (46, 124), (46, 126), (76, 60), (76, 62), (76, 92), (76, 94), (76, 108), (76, 110), (76, 124), (76, 126), (78, 60), (78, 62), (78, 92), (78, 94), (78, 108), (78, 110), (78, 124), (78, 126)]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor73 : Lower sliceDomain73 sliceRoots73 target 4 := by
  apply checked_lower (ps := slicePairs73) (by decide +kernel) (by unfold IsConst; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro k
  fin_cases k <;> decide +kernel

private def sliceDomain55 : Nat := 112986103672840786830899999354776474880

private def sliceRoots55 : List Nat := [90388882938272629464719999483821179904, 106339862280320740546729411157436682240, 112984379668024075037762826460085616640, 112986103646534159594934624591900835840, 112986103672840786824775010401638154240]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor55 : Lower sliceDomain55 sliceRoots55 target 5 := by
  exact lower_slice (dSub := sliceDomain73) (rootsSub := sliceRoots73) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(106339862280320740546729411157436682240, 88, 92)] (by decide +kernel) (by decide +kernel) sliceFloor73

private def sliceDomain169 : Nat := 90740579920881835264703270000756260864

private def sliceRoots169 : List Nat := [85402898749065256719720724706594127872, 90387503734419260030210261168068493312, 90740579899754647641118010542445821952, 90740579920881835259784213306615529472]

private def slicePairs169 : List (Nat × Nat) := [(18, 58), (18, 62), (18, 86), (18, 94), (18, 114), (18, 118), (18, 122), (18, 126), (22, 58), (22, 62), (22, 86), (22, 94), (22, 114), (22, 118), (22, 122), (22, 126), (26, 58), (26, 62), (26, 86), (26, 94), (26, 114), (26, 118), (26, 122), (26, 126), (30, 58), (30, 62), (30, 86), (30, 94), (30, 114), (30, 118), (30, 122), (30, 126), (50, 58), (50, 62), (50, 86), (50, 94), (50, 114), (50, 118), (50, 122), (50, 126), (54, 58), (54, 62), (54, 86), (54, 94), (54, 114), (54, 118), (54, 122), (54, 126), (82, 58), (82, 62), (82, 86), (82, 94), (82, 114), (82, 118), (82, 122), (82, 126), (90, 58), (90, 62), (90, 86), (90, 94), (90, 114), (90, 118), (90, 122), (90, 126)]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor169 : Lower sliceDomain169 sliceRoots169 target 4 := by
  apply checked_lower (ps := slicePairs169) (by decide +kernel) (by unfold IsConst; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro k
  fin_cases k <;> decide +kernel

private def sliceDomain163 : Nat := 113425724901102294080879087500945326080

private def sliceRoots163 : List Nat := [90740579920881835264703270000756260864, 106753623436331570899650905883242659840, 112984379668024075037762826460085616640, 113425724874693309551397513178057277440, 113425724901102294074730266633269411840]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor163 : Lower sliceDomain163 sliceRoots163 target 5 := by
  exact lower_slice (dSub := sliceDomain169) (rootsSub := sliceRoots169) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(90740579920881835264703270000756260864, 112, 114)] (by decide +kernel) (by decide +kernel) sliceFloor169

private def sliceDomain173 : Nat := 13344202929541446362456363235405332480

private def sliceRoots173 : List Nat := [10675362343633157089965090588324265984, 13292279960944008827972097230598307840, 13344202926434507006046766256242032640, 13344202929541446361732972545090519040]

private def slicePairs173 : List (Nat × Nat) := [(17, 57), (17, 59), (17, 89), (17, 91), (17, 113), (17, 115), (17, 121), (17, 123), (19, 57), (19, 59), (19, 89), (19, 91), (19, 113), (19, 115), (19, 121), (19, 123), (25, 57), (25, 59), (25, 89), (25, 91), (25, 113), (25, 115), (25, 121), (25, 123), (27, 57), (27, 59), (27, 89), (27, 91), (27, 113), (27, 115), (27, 121), (27, 123), (49, 57), (49, 59), (49, 89), (49, 91), (49, 113), (49, 115), (49, 121), (49, 123), (51, 57), (51, 59), (51, 89), (51, 91), (51, 113), (51, 115), (51, 121), (51, 123), (81, 57), (81, 59), (81, 89), (81, 91), (81, 113), (81, 115), (81, 121), (81, 123), (83, 57), (83, 59), (83, 89), (83, 91), (83, 113), (83, 115), (83, 121), (83, 123)]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor173 : Lower sliceDomain173 sliceRoots173 target 4 := by
  apply checked_lower (ps := slicePairs173) (by decide +kernel) (by unfold IsConst; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro k
  fin_cases k <;> decide +kernel

private def sliceDomain164 : Nat := 226851449802204588161758175001890652160

private def sliceRoots164 : List Nat := [181481159841763670529406540001512521728, 213507246872663141799301811766485319680, 225968759336048150075525652920171233280, 226851449749386619102795026356114554880, 226851449802204588149460533266538823680]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor164 : Lower sliceDomain164 sliceRoots164 target 5 := by
  exact lower_slice (dSub := sliceDomain173) (rootsSub := sliceRoots173) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(213507246872663141799301811766485319680, 81, 85)] (by decide +kernel) (by decide +kernel) sliceFloor173

private def sliceDomain491 : Nat := 45370982245561373462340935187685179392

private def sliceRoots491 : List Nat := [42702100936998939729262056647233110016, 45194441458613663837973849836760334336, 45370289949877323820559005271222910976, 45370982245561373459881369311763234816]

private def slicePairs491 : List (Nat × Nat) := [(33, 57), (33, 61), (33, 105), (33, 109), (33, 113), (33, 117), (33, 121), (33, 125), (37, 57), (37, 61), (37, 105), (37, 109), (37, 113), (37, 117), (37, 121), (37, 125), (41, 57), (41, 61), (41, 105), (41, 109), (41, 113), (41, 117), (41, 121), (41, 125), (45, 57), (45, 61), (45, 105), (45, 109), (45, 113), (45, 117), (45, 121), (45, 125), (49, 57), (49, 61), (49, 105), (49, 109), (49, 113), (49, 117), (49, 121), (49, 125), (53, 57), (53, 61), (53, 105), (53, 109), (53, 113), (53, 117), (53, 121), (53, 125), (97, 57), (97, 61), (97, 105), (97, 109), (97, 113), (97, 117), (97, 121), (97, 125), (101, 57), (101, 61), (101, 105), (101, 109), (101, 113), (101, 117), (101, 121), (101, 125)]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor491 : Lower sliceDomain491 sliceRoots491 target 4 := by
  apply checked_lower (ps := slicePairs491) (by decide +kernel) (by unfold IsConst; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro k
  fin_cases k <;> decide +kernel

private def sliceDomain488 : Nat := 226854911227806867311704675938425896960

private def sliceRoots488 : List Nat := [181483928982245493849363740750740717568, 213510504684994698646310283236165550080, 225972207293068319189869249183801671680, 226851449749386619102795026356114554880, 226854911227806867299406846558816174080]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor488 : Lower sliceDomain488 sliceRoots488 target 5 := by
  exact lower_slice (dSub := sliceDomain491) (rootsSub := sliceRoots491) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(181483928982245493849363740750740717568, 97, 99)] (by decide +kernel) (by decide +kernel) sliceFloor491

private def sliceDomain78 : Nat := 255215669472769777312150586777848037376

private def sliceRoots78 : List Nat := [170143779648513184874767057851898691584, 255211775250124969497064266827487510528, 255215669413347748732087622607587770368, 255215669472769777298315317613112066048]

private def slicePairs78 : List (Nat × Nat) := [(14, 62), (14, 63), (14, 94), (14, 95), (14, 110), (14, 111), (14, 126), (14, 127), (15, 62), (15, 63), (15, 94), (15, 95), (15, 110), (15, 111), (15, 126), (15, 127), (30, 62), (30, 63), (30, 94), (30, 95), (30, 110), (30, 111), (30, 126), (30, 127), (31, 62), (31, 63), (31, 94), (31, 95), (31, 110), (31, 111), (31, 126), (31, 127), (46, 62), (46, 63), (46, 94), (46, 95), (46, 110), (46, 111), (46, 126), (46, 127), (47, 62), (47, 63), (47, 94), (47, 95), (47, 110), (47, 111), (47, 126), (47, 127), (78, 62), (78, 63), (78, 94), (78, 95), (78, 110), (78, 111), (78, 126), (78, 127), (79, 62), (79, 63), (79, 94), (79, 95), (79, 110), (79, 111), (79, 126), (79, 127)]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor78 : Lower sliceDomain78 sliceRoots78 target 4 := by
  apply checked_lower (ps := slicePairs78) (by decide +kernel) (by unfold IsConst; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro k
  fin_cases k <;> decide +kernel

private def sliceDomain24 : Nat := 256212605681647784254776175007449006272

private def sliceRoots24 : List Nat := [170808403787765189503184116671632670848, 255215669472769777312150586777848037376, 256208696247195770159162174119782383616, 256212605621993638375572339883398660096, 256212605681647784240886861822538285056]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor24 : Lower sliceDomain24 sliceRoots24 target 5 := by
  exact lower_slice (dSub := sliceDomain78) (rootsSub := sliceRoots78) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(255215669472769777312150586777848037376, 54, 62)] (by decide +kernel) (by decide +kernel) sliceFloor78

private def sliceDomain507 : Nat := 64053151405498409593893084970849665024

private def sliceRoots507 : List Nat := [42702100936998939729262056647233110016, 63803917353336937183021905651896942592, 64052174046885633629024478029961756672, 64053151405498409590420756675430449152]

private def slicePairs507 : List (Nat × Nat) := [(36, 60), (36, 61), (36, 108), (36, 109), (36, 116), (36, 117), (36, 124), (36, 125), (37, 60), (37, 61), (37, 108), (37, 109), (37, 116), (37, 117), (37, 124), (37, 125), (44, 60), (44, 61), (44, 108), (44, 109), (44, 116), (44, 117), (44, 124), (44, 125), (45, 60), (45, 61), (45, 108), (45, 109), (45, 116), (45, 117), (45, 124), (45, 125), (52, 60), (52, 61), (52, 108), (52, 109), (52, 116), (52, 117), (52, 124), (52, 125), (53, 60), (53, 61), (53, 108), (53, 109), (53, 116), (53, 117), (53, 124), (53, 125), (100, 60), (100, 61), (100, 108), (100, 109), (100, 116), (100, 117), (100, 124), (100, 125), (101, 60), (101, 61), (101, 108), (101, 109), (101, 116), (101, 117), (101, 124), (101, 125)]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor507 : Lower sliceDomain507 sliceRoots507 target 4 := by
  apply checked_lower (ps := slicePairs507) (by decide +kernel) (by unfold IsConst; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro k
  fin_cases k <;> decide +kernel

private def sliceDomain504 : Nat := 320265757027492047969465424854248325120

private def sliceRoots504 : List Nat := [213510504684994698646310283236165550080, 256212605621993638375572339883398660096, 319019586766684685915109528259484712960, 320260870234428168145122390149808783360, 320265757027492047952103783377152245760]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor504 : Lower sliceDomain504 sliceRoots504 target 5 := by
  exact lower_slice (dSub := sliceDomain507) (rootsSub := sliceRoots507) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(256212605621993638375572339883398660096, 100, 102)] (by decide +kernel) (by decide +kernel) sliceFloor507

private def sliceDomain1485 : Nat := 1324055902416102970602832153144197120

private def sliceRoots1485 : List Nat := [882703934944068647068554768762798080, 1059244721932882376482265722515357696, 1246170261097508678214430261782773760, 1324035699234657129277007003501199360, 1324055902107822182681362917658460160]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 30000000 in
private theorem sliceFloor1485 : Lower sliceDomain1485 sliceRoots1485 target 5 := by
  exact lower_slice (dSub := sliceDomain1487) (rootsSub := sliceRoots1487) (TSub := target)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(882703934944068647068554768762798080, 112, 113)] (by decide +kernel) (by decide +kernel) sliceFloor1487

private def cutData : Array (Nat × List Nat × Nat) := #[(sliceDomain2, sliceRoots2, 9),
  (sliceDomain3, sliceRoots3, 9),
  (sliceDomain9, sliceRoots9, 9),
  (sliceDomain5, sliceRoots5, 8),
  (sliceDomain11, sliceRoots11, 8),
  (sliceDomain12, sliceRoots12, 8),
  (sliceDomain1, sliceRoots1, 7),
  (sliceDomain14, sliceRoots14, 7),
  (sliceDomain6, sliceRoots6, 7),
  (sliceDomain162, sliceRoots162, 7),
  (sliceDomain486, sliceRoots486, 7),
  (sliceDomain1458, sliceRoots1458, 7),
  (sliceDomain4, sliceRoots4, 6),
  (sliceDomain7, sliceRoots7, 6),
  (sliceDomain19, sliceRoots19, 6),
  (sliceDomain487, sliceRoots487, 6),
  (sliceDomain1460, sliceRoots1460, 6),
  (sliceDomain57, sliceRoots57, 6),
  (sliceDomain165, sliceRoots165, 6),
  (sliceDomain489, sliceRoots489, 6),
  (sliceDomain1461, sliceRoots1461, 6),
  (sliceDomain60, sliceRoots60, 6),
  (sliceDomain168, sliceRoots168, 6),
  (sliceDomain171, sliceRoots171, 6),
  (sliceDomain1467, sliceRoots1467, 6),
  (sliceDomain27, sliceRoots27, 6),
  (sliceDomain1620, sliceRoots1620, 6),
  (sliceDomain10, sliceRoots10, 5),
  (sliceDomain55, sliceRoots55, 5),
  (sliceDomain163, sliceRoots163, 5),
  (sliceDomain164, sliceRoots164, 5),
  (sliceDomain488, sliceRoots488, 5),
  (sliceDomain24, sliceRoots24, 5),
  (sliceDomain504, sliceRoots504, 5),
  (sliceDomain1485, sliceRoots1485, 5)]

private theorem cutData_ok (i : Fin cutData.size) :
    let p := cutData[i]
    p.1 &&& mask256 = p.1 ∧ p.1 &&& domain = p.1 ∧ isConstB p.1 target = false ∧
      Lower p.1 p.2.1 target p.2.2 := by
  fin_cases i
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor2⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor3⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor9⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor5⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor11⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor12⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor1⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor14⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor6⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor162⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor486⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor1458⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor4⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor7⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor19⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor487⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor1460⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor57⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor165⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor489⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor1461⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor60⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor168⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor171⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor1467⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor27⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor1620⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor10⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor55⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor163⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor164⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor488⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor24⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, sliceFloor504⟩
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
                  0x15ea00001894008077000000000000000000000000000c0400000002802073000000005204059c000000007080cf8000000000000000000000102202e800000000000000000003108690088800006214d203c0000000000003acc000000042040a38000000040888388000000000000000000000192216b60000000000000000000000000039d000000000000000000000000000000000000000000000000000084881ac000000000000ebf00000000000000000000000000000000000000000000000002040e20196000000000002e2a0000000420406d80000000a60810d800000000000000
                else
                  0x204407b8000030086901310000000000017f5000008610a407780000000000000000000000050813280000069082036000000ca10a40774000000000006e9c00000000000000000002050820144000000002c2046600000000000000000000000000384800000014c1026400000000000000000000c830080fe80000300a4901328000000000000000000000000000000000181048804480000000090812d8000000108102c70000000000000000000000000000000000000000000000000601092021400000c28244073e00000000000000000000000000722000000280e20184
              else
                if i < 3 then
                  0x1022021c000000000007b1c000000009080b8800000010d1015d000000000000000000000000000000000032886101e28000000000002dd00000000000038c000000000002ad80000310a6901e40000000151101bf00000c829a4041c000000032442fc800000000000000000006408520348000000000001676000001205880614000031007100e20000000000000000000000188202ea00000000000000000c8298a69811000000000000000000000000000212200000000000000000000000000000000000000000bf9000000000000000000000053040a7c000000020887d480000000c8101b4
                else
                  0x2c205c0000000042440eac00000000000000000000000000bb4000000000000000000000000000000000030a841013e0000000000007ac0000000000000000000000000000000000000000000000000000000000000000a8210407f40000000000000000000310a89015e00000000000000000000c810a407ae0000000000000000000000000055a000000000000000000000000000000000000000000000000000000005e10000000149102ca00000002a02079400000005404063800000000000000000006014d2036b000000000000000000018505880ab4000000000000000000000151101cd
            else
              if i < 6 then
                if i < 5 then
                  0x18080000150530808e000000000000df200000000121025f0000000000002880000000000000000000000a6880e9000000000000000000000000000718000000000000000000000084880b200000614c82032e000000018a23680000014d1048112800000000000000000000000000e94000000000001e2e00640c8204c06c80000000000000000000000000000000000001022033a000018c5248092000000000000000000006510d2017900000c282c405ec0000000000000000000310a690158800000000000706000000010220f00000000000000000000030a84101ec000000000000000
                else
                  0xc6a104033c000019443480d900000000070814900000600c9202850000000000000000000185058804780000000000092a800000000000ceb00000000000184600000000000000000000000000000000000000000a3100000000000356200000000000280000000000000000000000000000000000000000000000000000000002d2c00000000000816000000000000171000000502c4039000000000000000000000000000000001905314d3035f000004099040220000019430080ba40000000000000000000000000000000000c42a2402520000000000000000000000000013a000000000001aa4
              else
                if i < 7 then
                  0x43040b0c00000000000000000000000000000000000000000f4e00000000000000000000000000000000000000000000000000000000000000000000000000000030a841013f8000000000002c700000000000000000000000000318c0000000000000000000000000000000000000000000000000000000489000000000b0817980000000000000000000c42a2403700000000320409800000000000000000000000c510c89000000029820796000014d1048124c0000320a6900fb0000000000017fe000000000000000000000000000000000031086900b4800000000000b7d
                else
                  0x6b10000000000000000000000000000000000000000000000000000000000000000328849012b800000000001bee00000c082440330000000000000000000000005081618000000000000000000000000000000000000000000000000000000000000000204c82010a00000c29904077c000000000000000000003484101308000060151202b200000000000125a0000000534405dc00000000000000000006140e202560000000000025740000000000000000000000000000000000615082037700000000000247e000000000007ae800000000000000000000001210302
          else
            if i < 12 then
              if i < 10 then
                if i < 9 then
                  0xc02a24074a0000000000000000000000a8080d380000000000000000000000000000000000000000000000000000000d4480000000c81020d0000000000000000000000000000000000000a8880eb800000008410ed600000a81884096800000000000000000003008690112000006140e2027e000000000000000000000010442b4c0000000000000000000631492013000000c62a2402a2000000050040eec000000000000000000000000012b500000000000000000000000000439c0000000000082f000000000a103e900000000000000000000000000000000000000000000000006215120155
                else
                  0x51880000001501017800000c429a4031a0000000000027c8000000000006260000065100201f1000000000002fea000000000000000000031086901fb80000621512015c00000c2a904076800000000000692400000006288657800006510d201df0000000000000000000000000042c0000032040900da000000000000b380000000180206940000000304404280000000a8081cb000000001610338000000000000000000000030042464000000000008d400000000000028d00000002882024a000000000000000000032840900b80000053441204ab
              else
                if i < 11 then
                  0x6bb80000000000065d00000000c91019d0000000000000000000000000000000000000000000000000000000103f00000000000000000000000000000000000000000000000000000000000000000000000000000000002840b880000000000090c000000014c101d7000000000000000000001a32080fd000000000000000000000014d102140000000000026a4000000000002d24000000001080cb000000000000000000000000000000000000000003334000000000000000000000148103840000000000000000000000424405b80000000a8881f280000001081018d
                else
                  0x734000000002840ea4000003442901ba00000000121019300000000000000000000000000000000000000000000000000000000000000000000000326000000043040dfc0000302a4100c18000000000000000000000210203400000000000000000000000000000000000000000000000000ca21a403a6000000042040eb00000000000000000000000000093500000000000127c000000005840624000010264100cb00000605082018300000a810840c480000000204440f8000000000006538000000000000000000000000000000000000000000000000320a6901748000000000001ac
            else
              if i < 14 then
                if i < 13 then
                  0xc629240446000000004840520000000000001308015064085303f800000c282c402d20000000000004140000000648813e000000000000c2d000000000000000000008552080dd40000000000000000000000000000000000000000374000000000000000000000000000b3a00000000000000000000000000000000000000000000000000000000000001942050d301b6000000000002ebe000019052480fa800000000000b24000000000a1019d00000000000000000000000000000000000000000000000000000000000000000018a216d4000000000002ecc00000000000000000000000000000
                else
                  0x18c5448056c0000000000091c0000061508202f5000000000002484000018042480ffc000000007081a380000000c9101540000000000044a00000000420405ec000000000000000000000000000000000086280404be00000000000000000000000000de0800000000000000000000001c206540000000018407540000000a68815a00000530c8202260000000000017e000000000000298400000000000000000000000000000000000000000e120000000000030d0000030264100cd80000000000000000000c082440208000018042480efc0000000a4880e0000000000000000
              else
                if i < 15 then
                  0x21860101770000065108201ba00000c421a406b6000000005840b580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ed20000191214804180000000000000000000000000101d0000000000007fa000019021480e740000000000063d000000000000000000000029220204000000043440d4c0000000000000000000000000072b000000001c2042a000000004840d9e98ca19042a019c800000000000a380000000000025b200000000000000000000000000d238000000000009a1
                else
                  0x6fb000000000000000000000014d101820000000000017e8000000010444bdc000000000000fe0000000000000000000000000000000000000000000000000000000013f0000000081101aa0000000298203c2000000000000000000000040885f6800000000000cbf000000000000000000018105880698000000086081ce80000000000021600000c42a240552000000000006e04000003484101eb000000000001a710000000218203f400000000000262400000000000000000000000000000000000000001f3e00000000000000000000000000000000000000000000
        else
          if i < 24 then
            if i < 20 then
              if i < 18 then
                if i < 17 then
                  0xc29804078a0000000000042900000312601017f80000000000178300000c0a104031a000000000000b1c00ca28042981ad800000000e101ed00320a629a606160000000000008080000000000097d00000000c510aee00000c81924048e000000000006f100000000868809100000000121013600000000000304e000001a21480c90000000000005d600000000801016700000000000140e000008104880464000000062885538000000000000000000000000000000000000000000000000000000060d000006154820364000000000000726000018542080eb800000000000000000000000000000
                else
                  0x39c00000000000000000000000000000000005000e203860000000000021ac00000000584043c000000005081e480000000000000000000c2a10403ba000000000000000000032886901968000063109201cf000000000001c8c000000002840960000000084081540000062151202560000000000015bc000019430080f50000000000000000000000016101e300000002902029200000810288048c0000320a4900cb00000000411125c00320a629a60388000014d104812e80000000090812700000000161020d0000000000014d800000000000065800000006288da40000000000010a7
              else
                if i < 19 then
                  0x86a184078a000018843480c2c000000000000ca800006550c2015d000000000000000000000000002a90000000000000000000000151103d3000000000000000000000000000000000000000000000000062550201d30000000000037ae000000000007c340000312a0100ce000000000000000000000000002ed40000000000000000000000840812080000614162017300000a8298405520000000000028cc0000000050808b000006510d20214000000018a21990000000042040d700000000000000000000601492029b00000000000000000650c0214c0fa80000310a89019b800000000000000
                else
                  0x10a206400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005000a202a9000000000000000000000000000000000000000000000000000085103c100000000000000000000000000000000000000000172000000000000aab00000c281c403160000000000000000000000000000000000000000000000000002102059a0000000000000000000000000000000000214c8203d60000000192202d4000018853480b100000000000059d000000280e2032a000000000000000000000043040f3c0000000000055c0000000149102bd
            else
              if i < 22 then
                if i < 21 then
                  0x2c20262000000010040690000000000000000000064085203aa00000a42804057c000019032480eb8000030a071008d0000064085203130000000000036a20054190214c0eb8000000000007b4800000000000b61000000000000000000000054040814000010aa0101ea0000000000000000000000292206f2000018043480eec000000000000fe00000615482031400000002002255e000000a03880a6c000000000001ef0000000000023c000000000000029e000000054040e740000000000000000000000000000000000000000000000000000000000000000000000dad00000001091036a
                else
                  0x20021c82000018c54480bbc000030a09101f1000000000001be000000000000186800000000000000000000000000197000000000000000000000021a207e40000000000027000000000400891f00000000000075200000000000000000000000284051000000000000000000000000002316000000000001fb400000000284050000000000000000000000010d102e8000000000000000000019443480c14000030a60101ba8000000012102fc00000000000000000000c0028808e00000000090818b800000001210136000000021a20606000008532080c1000a832040980c8000000000000000
              else
                if i < 23 then
                  0xa4880d28000064081201790000000192204aa0000000400405880000300a6901be800000000000b91000000000001858000000000006a140000000000056f00000000000072700000002a0202d8000014005880f28000000086081a40000061508202d0000000000000e1c0000000000000000000000000000000000001081030c0000000000000000000000000000000000000000000000000000c01033500000a41804049a0000000000000000000000868813a0000000012102880000042980406c60000000000000000000000000000000000540c42044a
                else
                  0x14204f600000000000000000000000000000000000000000f14000000000000000000018c54480d5c0000218429018200000000000000000320a629a602940000000000000000000000000000000000000121027100000000000000000000000000000000000000000000000000000001b9c00000000000000000000000000000000000000000000000000280e203da000000502c406dc000018853480cac0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006d9c0000000000016c800000000000000
          else
            if i < 28 then
              if i < 26 then
                if i < 25 then
                  0xa0880a10000002816202df00000c42a2404aa00000000000000000000000000000000000000000381000000000002f120000000000000000000000000000000000000000000000000c082c402e6000018542080d740000000000000000000600c9203de000000000000000000018532080e4400000008608117800000000001a180000000000000000000000544406c0000000000011d500000000c91029e0000000180213f4000000000000000000000000003db000000000000000000000001c207d600000810288046c00000000000000000000000000e2b
                else
                  0xc02a2406160000000000000000000000000039500000641492016300000002122028e000000000003ae8000000064080af0000000012102290000000000000000000194430809c8000000000006558000000000000000000000000000000000000000000000000000a6881cf800000014c103dd0000042990407c000000000000309c0000310869013180000000c51177100000a42804064a0000000000004e800000000708167800000010d103b300000000142063200000004304095c0000000a0081c700000001481033e00000000242078e0000000000000000000302a410086800000000000000
              else
                if i < 27 then
                  0xffa0000000000000000000210a01019400000000000000000000000000372a000008532080ecc000030264100b000000615082038900000a818840cb40000185038805fc0000000840816f8000000000000000000000000000000000000000000000000034641008480000000c01031d00000a418040768000000000000000000000000001cb0000000000000000000000000000000000000000000000000000050811980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030a09101c9000006140e20253
                else
                  0xc021a406160000000038406740000000a48808d8000000000000000000064280407ee000000052440a600000000a4881ec801505310c3037b000000021020650000000000008f7400a8320409809300000000c8109e100000a221a40c04000000000000000000000007080b300000028162031e000000000000000000000000002ef0000000040880bf00000640852035a000000000000000000000054040d340000000a8081190000000000003ab000000d2104029e000000000000000000000000011f200000000000000000000000242077a005418c544c0ef400000008608190000000000001bf3
            else
              if i < 30 then
                if i < 29 then
                  0xa8210403d2000000000000abc000000080080c38000064149201ff0000000000000000000000000068a00000000a00855b80000504c4204bc000000000000000000000002840e48000000000000000000000000000000000000000000000000000000000000000000648818280000000000000000000000000000000000000000000000000000b0818f800000000000000000000021820320000000031442bd8000032886100da00000069502026e00000002a02057c000000000000000000000000007ed80000000000121a00000841804076e00000000000000000000000000000000005204121246
                else
                  0x9380000000000000000000000000000000000320a6901a100000204122017e0000000000000000000000000066f8000030a071010580000641492024e00000000000204c000018c544804d000000000b0810980000214c8203900000000210205b600001902048072c0000000000000000000000000000000000002a220500000000000000000000000000000000000000000000000000000280205d6000000000005ee00000000000065880000000000000000000002802040e000000000002d4c00000000000000000000000000adc
              else
                if i < 31 then
                  0x68000000320a49014b800000000000cd900000000000151a000000030040a58000000000000a2000006010920223000000000003992000000000002f2c000000000000000000000000017e80000000000003280000000424404040000102071009e80000000c01027a00000c02924070c0000000104406f80000000628894f80000000000000000000000000184c0000000000000000000000000000000000069092016e0000000000000000000000000029180000000000000000000000161028e00000000000000000000000000000000000000000000000000000000000
                else
                  0xc429a4030c000000002840a840000000a00819f00000000161035900000c01924065c000019443480760000000000008378000062500201d20000000000012ae0000000320408980000318a4901be000006414d2026b000004282c40660000019021480c28000000000005e30000000000009770000000000046540000000000029a80000000000077f800006010d203840000000000000000000000000000000000000a6080dd00000614c8203410000000000018aa0000194204805e00000000a8081fe80000614c02034300000000000217a00000000000000000000000000000000000000000000
      else
        if i < 48 then
          if i < 40 then
            if i < 36 then
              if i < 34 then
                if i < 33 then
                  0xc829a4037a00000000000000000000000000d56000000014d101640000000000000000000000324404440000000000000000000000000000000000000000000000000000000000000000000000dbe8000000000000000000000000000000000000000000000000000868814100000000121029600000c0a10402cc000000020440630000030a0b101c68000000000000000000007024403320000000000000000000000000000000000000000236300000000000063a000015031081b5c00000000b080f080000001401022300000002a02064a000018503880ae00000000070819d8000000000001c0
                else
                  0xc021a405260000000000032880000000000000000000614162030e00000000000000000000815108076000000000000d19000000000000000000000021a207a00000000000069c40000000000058a800000000000f2500000000000056a000008550080c9400000000000000000000000000c3a000000000000000000000050040f440000000600815900000601512035b000004099040370000000031446e940000000a80811f000000000000000000000000000000000019021480c80000000060081e6800000000a1036a0000000000000000000000000000000000000a008157800006510820360
              else
                if i < 35 then
                  0x7081da000000000000000000000000000000000008502880f24000010a09101df80000000c0103600000000000000000000000000000000000000000052200000000000000000000000000000000001885448069c00000000000901000000000000b4300000000000158c0000000000000000000000000000000000000000000000000001802047c000000000000000000000084080b8800000000000000000000000002e78000018c0288061c00000006408120000000000000000000000000000000000014842080a7c00000000000000000006210d203e6
                else
                  0x2840cd000000000000000000000281220245000000000000000000000000000000000030086901ae0000000108102dd0032040a9a60328006510c434c0ac0000031884901ba800000000000000000000000000000000000054440e98000030a64101f88000064149203fe0000000000024ce000000000000000000031086900cd800000000001a0600000c01924074e000000000006cc40000000000067600000000000127800000000000000000000000000000000000000000525000006210d2020f0000000000000000000000000000000000318a4900fb800000000a103ac
            else
              if i < 38 then
                if i < 37 then
                  0x6414d203920000000000018c8000000000005cc00000300a8901ea00000000c81010e00000000000000000001502108104c00000000000509800000000000000000000000000000000000000000000000000000000000000004816201dd000000000000000000000000000000000000000009720000000000000000000000000016e00000000430405900000000000080e800000000000000000000001c20536000000042440478000000000001ee000006250c201710000000000017b4000000005840c240000000a0081f7000000000000000
                else
                  0x192217d80000000000000000000000000000000000001511017500000000000000000000000000000000000000000000000000014d10330000000029820364000000000000000000000000000000000000000000000000000000021d4000000003840ee800000000708161800000010c101f3000000029020568000000000006f2c000000060081be80000000121012c00000070244059a0000000000029780000000000000000000650c82016100000000000215800000004344093c000000000001e8000000010d101180000000000000000000000000000000000000848819e800000000000000
              else
                if i < 39 then
                  0x93e8000063149203cc000000000000000000000000000000000000000000000000060548201ff000000000000000006510c434c0fbc0000328601016600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029084101830000000000009b200000001922023600000004344069c000000000000000000000150102cc0000084a104038400000c830080f7c0000000000000000000604162011a002a0c8102603ce000000042040af800000006288da080000600c9202b6
                else
                  0x58e000000000000000000032040900c600000600c92037f00000c029a406a000000004204072c00000000000fb700000001091010c00000c829a4052800000000000497c0000000a4080a1000000000000b49000000000002fce000000000001fec0000000840817a8000060151202e30000000000025b000001905248042800000000000616800000000e1038c0000000000035ea0000000000000000000000000000000000000000160b00000a818840d780000000000005a000000000000000000002140a2037900000ca1904070a000000000006f5800000000000000000000000000000
          else
            if i < 44 then
              if i < 42 then
                if i < 41 then
                  0x365a000000000000000000000000005ed8000000000012fb0000000000000000000000420407dc00000008688132800006210d202560000000024204f20000000000031c000000000000000000006510d202c900000000000000000000000000000000000000000000000000000000000000000000000000000019053480c2c0000000a88818e0000065081201450000000000047fa00000003244043c00000000508177000000000000bc800000002982029200001504208074c0000000000000000000000000000000000000000000000000000000000000000000000000000006210d201eb
                else
                  0x5de4000001c091019a0000006950202df000000002c204c20000000000000000000000000000000000605082019d000000002c207fc0000000000000000000000000063b000000000000000000000902c4042200000000000000000000000000ba680000430c02037e00000c429a402a6000000000000000000000000000000000000000016b00000000200225d8000000000000dc40000000000000000000000000000000000c02a24075800000000000000000000000000000000000000000964000000000000000000000000000d00000030a07100fb800000000000000
              else
                if i < 43 then
                  0xc829a4043400000000000000000000000000000000000000000000000000029820760000000000006c18000000060887698000000012101860000000288216ee000000000002f100000000400893d80000001511023b00000002a2206ac000000000007ec0000030209100910000000085103ef00000ca1024177e0000000434405c80000000868814e000000000a101ae00000c881440398000000000000000000000009081580000000000000000000000000035620000000000000000000000000000000000641492016000000000000000000000000000000000c8298a6981a2000000000000000
                else
                  0x3a28000000000000000000000109103ed000000000000000000019020481ea4000000009080d900000615082035c000000000003a680000000028404f40000000000000000000000c110e62000000021a2033c0000000204404f0000032040900b7800000000000000000000010820336000019052480b38000000000011e680000000000000000000c42a240512000018c544807e4000000000000000000000140102bd00000002a0202c40000000400430140000000000064080000000000000000000a6190402f8000010942080bd80000000000097c800006510d20276
            else
              if i < 46 then
                if i < 45 then
                  0x530405fc00000008488169000000000e1017f000000000000000000000002840e3000000000000bab80000000000000000000000000000000001850588080000000006008126000006210d2013e000000018a2379e000000000003098000030a84100d2000006214d2023e000000000001974000000031444a8c00000000b0811f800000000000000000000002420704000018505880b74000000000000000000000000021df00000000000000000000000000000000003020b100920000000000000000000000014205640000000000000000000000a888163800000000000000
                else
                  0x40990402400000000058404c40000300a6901478000004816203780000000288202140000000000000000000000000008f80000000000000000000000000058800001885448055c00000000000000000000000000ab5000000000000000000000000000000000000000000000000006908203f50000000000000000000000534406d00000000000000000000000000000000000000000000000000000000000000000000000000000006414d203c8000000000003676000000000006c7c0000320a6901f18000063149202540000000212204bc00000000000000000000000000ba5800006414920114
              else
                if i < 47 then
                  0xc029a405ca0000000400448d0000029aa61013e80000000c8102f20000000000024dc000014d530809540000000a808157800005000a2026c0000000000000000000000000000000000000a888183000006014d20300000000000000f5c00000000000000000000000000d0180000000c81032b00000ca218406b40000000000004740000000a4881f8800000010d1012f0000000218205c80000190324806740000000000096600000640812016900000000000169e000018853480a1c0000000000000000000605082012b0000000000000000000000000000000000310a690161000000000001e81
                else
                  0x12101fd0000000000000000000180534809c400000006288dee800000000000000000000000000000000018c54480f680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d21840374000000000000000000000000000000000000000000000000000000000000061481420c05ec0000000000000000000425082035d00000000000000000000000000000000002a084101c7800006510d2024600000a81884080a000000000005f580000318a49018e800000000000116
        else
          if i < 56 then
            if i < 52 then
              if i < 50 then
                if i < 49 then
                  0x161400000000000000000000000b080e1800006214d2011a000000000000000000000000000000000000086081488000000000000000000000000018c8000019430080dc00000000a40808780000000000000000000a001c405e8000000000002bc4000000007080e800000000000000000000002a0205cc000000000000000000000000000000000000150101bc0000000000000000000000000000000000000050808380000000c9103170000000000018ba000000000002d88000000084881ce80000204122013800000001002258600000005244082c0000180051017d800000000000153
                else
                  0x1c202be000019021480c840000000a00852b0000000000000000000000000014d000000000000000000000000000000000000000000c3e0000000000017ba0000000524405b000000000000000000000014c1024500000002a0203d0000019421480f80000000000000000000000000000000000000000000000000185038804240000000a0081db000000014c1036000000c421a40462000000000000788000000000011910000000000002740000000000000000000000000000000000000868811680000000000000000000ca210402ea000000000000b980000000000000000000631512024b
              else
                if i < 51 then
                  0x28a203d6000000030040d1400000000000000000000000000000000000000000000000018053480ec0000000000000ce800000000000000003288621a602a8000000000000000000030a84101860000020412201d4000000000002138000000053040b440000000a8880f8000000000000000000000000000000000000000000000000000000000000000000000000000000000192202a400650c0214c0f9c00002a062102d7000006214d203ee000000000000000000000000003330000000000000000000064081201f500000000000192e00000c003880a0c000000003080dd0000000081101ed
                else
                  0x24207a4000000050040ee00000000000000000000000000000000000c62a240714000000050040a80000000000011ff800000000000cc40000000000000000000181048807140000000000000000000000000000000000ca9904029800000000000000000000000000000000000000a10205000000000000000000000042440b28000021a861016500000644c82016a000000000000000000000000007b6000000000000000000000000000000000000000001830000000000000000000000000011bd0000000000000000000000000016e80000000000000000000000000070e000000000000ea2
            else
              if i < 54 then
                if i < 53 then
                  0x246800000000000000000000000000000000000000e1021700000a001440524000000000000000000030284100c38000000000000000000000000014da000000000008dc0000000084081530000000000009530000000000003ba000000000006e9c000031884900c5000000000a1022e000000002c20332000000000002c6c00000000000000000000000000000000000000000e70000018505880b5c0000000a40817d0000063149203e70000000014207b80000190320804d000000000000000000000000000000000000000001c620000000000000000000000000055a800000000000000
                else
                  0x18132080770000030a0b1019000000000000126600000c82924029000000005204090c000000064080f80000065081201ec000000029220682000000000008e8c000032884900b50000000151102d50000000298206200000000000027a40000000a40813980000000000000000000a610840850000014c43080aa80000000000038e000000000000000000000000002e6c000000021440d640000000a00816b800006141620263000000000000000000015121480d4400000000000000000000000000000000000020022eac0000144434813c4000030aa4101a480000000c01022f
              else
                if i < 55 then
                  0x42040d040000320a490188000000000a102db00000c01924071200000000000000000002a0421035c8000061508203bc0000000000014a000001854208080400000000000000000002150820318000000000003418000000000004b340000310a6900fd00000000c0102660000000000037a8000000000002ea40000000000057880000000c510164000000000000000000000031442b940000000000087b800000000000000000000000000000000018505880558000018005101108000053441204740000000192203e800000000000276400000000000000000006414d20127
                else
                  0x37d80000000204404480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002840d54000000000000000000000000000000000000000015e0000000002840b70000000000004f800000534412040000000c819040552000000031442d340000320a6900db000006010d2022000000c0212404ea000018854480dd00000000000059d800000014d1015d0000000024206960000000424409b0000010264100e1800000000000a680000000000036fc000000000002d0000000000000749000000000000f0a
          else
            if i < 60 then
              if i < 58 then
                if i < 57 then
                  0x192203720000185420807280000000000000000000000000000000000c02124057c0000000314431080000000000000000000500162039f000000020022540000000021440c140000000000097300000000000000000000000242046400000000000000000000006408487000000000000000000000021020794000000000005a34000000000000fa000000000000000000000000001c42000000000006cbc0000000000056f800000000001b43002a0c810a6071a000000000002b68000000086080fc80000000000000000000000000000000001954208045400000000000000000006314920161
                else
                  0x1002245e0000000500408680000300a69013f800006010d202cd0000000024204b4000000000000c4c000000000005310000000016102540000000024207f800000000000000000000000000000000000000e1017100000c281c405d60000150310813180000000000000000000000000000000218c8102603a0000000000002800000000000000000000000000017960000042824407a600000c850080994000030aa4101fc80000000c510bb00000000000018a0000000000006fcc00001020b1008f800000000000ac2000000000000000000000052440ee80000300051009e000000014010173
              else
                if i < 59 then
                  0x18c54480964000000000000000000000000000000000000000000000000000000000000000000428809e00000000000000000000a418040762000000000000000000000007081280000000000000000000000200225140000000000028840000000000000000000001511016b00000000000142800000c830080bd0000000000000000000000000000000000000014204c800000000000000000000000000000000000000000000000000000000000000000000000000000000086881f400000000c51171100000c810a40664000000052040ea800001800b10197000006408520335
                else
                  0xca18040494000019430080dbc000000000003bd000000000000cb800000000242064600000002004486400000000000000000006150820343000000029220592000000000002e94000032042901b180000000c510b0b00000c019240486000018843480bf8000000000000000000000000012f400000002102075a0000000104429a800001020b100b580000000000020500000c082c403fa0000000314428d0000032840900fb000000000000321000000000000f24000000030040aa4000000084081f880000000000000000000000000000000000003144483c000003440900b0800000000001a98
            else
              if i < 62 then
                if i < 61 then
                  0x51300000650c02029300000c8292403da00000000000000000000000000000000000014c102df0000000000000000000000000000000000000000119900000000811010f0000000000000000000180544809c0000000000000000000000000007a300000000000000000000000000000000ca28042981f8000000000000000000000000001882000000000006854000032886900e3800000000a1032d00000c281c40372000000042440408000032242900bd800006014d203cf0000000000003c400001885348041000000000000d22000000000001031
                else
                  0x4e0000000043440e60000000009081d600000214c8203110000000000005180000000000069f4000000000000000000000012103b900000a82184054c000000052440e4800ca18042981bf80000000161013c00000c0192405e00000000000024bc0000000000050380000069082010a0000000000006cc0000000000000000000190a0101e60000000000000000000000000026b20000000000000000000328869013000000000000070900000c02124064a000000000002b000000000000000000000000000000000000c021a406d6000000003840bf400000000000000000000000000000
              else
                if i < 63 then
                  0x290204a2000000000000000000000042881e3800000000001b0800000ca218402de0000000000025800000000000000000000000c0102870000064180406b6000000005840b54000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c42a24027200000000000000000000000000000000000000000000000000000000554000014c32080c88000000000006578000000151102b800000000000000000000000000000000000000000bf18000064149203f70000000000000000000000520406d80000000a00817c000000000000a3c
                else
                  0x210206ca0000000534404a8000031a051009600000000000000000000c62a2403de0000000544407140000000000096580000001501033200000002a2205de00000000000000000000000b0818200000001091024f0000000000000000000000000028080000000000059b8000000000000000000000000000000000000000000000000320a6900bc0000054085203090000000280216ee00000000000000000000000000000000000000001ad20000000000034b4000018043480d28000000000000000000000000000000000000000000000000000000000000000300a89010e80000640812015a
    else
      if i < 96 then
        if i < 80 then
          if i < 72 then
            if i < 68 then
              if i < 66 then
                if i < 65 then
                  0x21020492000000000000000000000040880db8000061548203e9000000000001818000000000000aa0000030084901bc0000000000000000000000000000000000000000000000000000000000000000000000000000000002002160c0000000000000000000000000000000000000000168700000c421a4056c000000000000000000032064901a180000000000000000000000000000000000000484073c0000000000000000000000000000000000a4210403ea000019053480a9c00000000000d88000000000001f1f00000c810a4067e00000000000000000000006288bfb0000064149201b2
                else
                  0xf1c0000034641017d000000010c101e2000000000000000000000e05880b94000000000000000000000000002340000000000000000000000314432a800000348610104000000000000000000000000001d10000000000000000000000084880ae000000014c1017500000c2a104021c000000000000000000000000000000000000109101310000000192207d4000000042440a180000000000000000000650c0203fa0000000280217ca000000000000f0c00000000000dbd800000000001b4d00000000000153e0000000000000000000000a6081de0000000151101f1
              else
                if i < 67 then
                  0x2940000185420806740000310a6901e0000000000000f940000086280406f6000000000006aa0000000000000000000000000000000000000000005b6000000000004824000001407100fc800000010010b7400000000000244400001905348095000000000000109800000000000a0c000000021220310000010c42080898000000060880b18000000000000000000000000012800000000058408bc000000000011a3800000000000000000000000001630000018c52480b840000000000000000000000000035600000000000000000000000000000000000000000000000006150820101
                else
                  0x242028e000000054040f8800000006288542800000000000000000000000000000000000043440bc000000000908102000000000000000000000001c2065800000000000000000000000000baa0000000148101c000000c62a240478000000000002e88000000000000000000006940203af000000000000000000000053440854000000007080bc0000060412201d50000000000000000000000000000000000000000070b80000000000000000000c029a404c4000000002840ac40000000000000000000000000000000000070244024600000000000000000000000000920800000014810250
            else
              if i < 70 then
                if i < 69 then
                  0x6e60000190524809840000000a40810f0000065109203850000000290204d80000000000029d40000000000000000000000000000000000a428040774000000000001d200000000a008191800006014d2029900000ca21a40552000000042040f90000010aa0101fd00000614c0203bb000000000000000000000030040fdc000000005080a8800000000000fea00000000000250e00001850588041c000032042901f7800000000001b11000000000000000000018843480e28000030a6410193000000000000180000000019220372000019020482f2800000000000762800000014d101d8
                else
                  0x185420805440000320a69016c8000000000000000000000000000000000000000000000000000860809b80000000000109d000000000000000000000000000000000000005080b880000214c02038900000002982020c000000053040b08000000000000878000000000009160000000000000000000000000000000000000000000000000410812084a00000000000073c000000000001cbc000001409101170000000012101670000000000015e4000000053440a64000032842901f9000000000000b3900000c62a240292000018c544809cc0000000a68812f000000001610180
              else
                if i < 71 then
                  0x292203ac0000000000008c800000008408161800000000e102d4000000000000000000000053040be40000000a6080e78000000000003690000000000036a00000000028404000000000a688093000000000000000000000000000000000000000005f64000030a0b101f9800000000000a2f0000000000016ba000001a32080608000000000005a480000631512017500000841904048c0000000000000000000310a6901800000000140103d200000a4180406920000000048407d80000000000073780000520c82029f000000008221f28000000000000000000030a60101fa00000000c0103b2
                else
                  0xc8292407c6000000000002fd00000310a89013800000614162025400000001002020a000000000008e38000000000009358000054081201a10000000000000000000000000000000000000000087680000205482016300000000000000000000000000000000000000908104000006210d20105000000000001dfc00000120588059c000031884900c80000000000000000000000180206c200000000000460000002a042901df800000004110f23000000002c20378000014443481a5c0000000000000000000000000000000000c42a2403580000189008805b000000000000b4000000001091013b
          else
            if i < 76 then
              if i < 74 then
                if i < 73 then
                  0x23ce000000000000f0400003020b100e10000000000002250000000298203f6000000000004050000029842102d8000000000000be00000084a1040298000000000005c18000000007080ef00000000000130c0000000200218b8000000032440e68000000040880830000000000001b3002a0c81026034400000000000056c0000300a49017e0000064081201170000000192204fe0000000000041300000000a48812b8000000000002e500000c6292407560000185038806c4000030a64101eb00000530842061d000000001420258000000000006d700000000a4880b2800000000001ae0
                else
                  0xbf000000001501023a000000000003bee000018052480914000000040880ca800006440e2010000000a6882409e2000000042040b1800000000000000000006141620161000000000000000000018152080624000028005101e28000000000007fc0000000102221da00000000584097c0000000000012a00000000c91020b000000000000000000000004840eac00000000000d7300000000000000000000c0a104034e000000053440f14000000000000000000000000000000000000280207a6000000000004a2c00000000000bda000000000000b26
              else
                if i < 75 then
                  0x102220f8000018504880c44000000000011af8000000000000000000000000015e6000000002840a6400000000000db980000000c0102c400000000000200e000018505880634000021064101d6800000000001b7c00000a0988409f4000000000006ff8000000000008518000000000000000000000280204000000000000000000000000000067d80000000000000000000c81024037c0000190524806c80000000860816200000000c010362000000000003700000000050042e0c00000000000000000000000000c65000000d192403fa0000000000049c40000000a8881a6800000000000000
                else
                  0x1c2028a0000188434808b0000000000000f680000615082028e000000000002064000000000002f84000030284100ac000000690c2028b0000000000035e40000188534807740000000000053e800000000000a9300000a818840cd8000000042040604000000000005c5000000000e103a80000000190206460000000400433d00000328841012480000000000000000000c421a407b40000000000000000000000000000000000000000078f0000000000000000000000000000000000000628862e00000640852033100000000000000000001942048073c00000000000ec30000021416203c5
            else
              if i < 78 then
                if i < 77 then
                  0x17fa000000000000528000000086080c900000640852036000000002a02050e000014c32080df80000000000000000000000c510ba000000000000000000000000000000000000000000000000000000a101d8000000000000000000000004840a0400000004008975800000000000000000000000001726000000000000000000000064881a5000000000001ab700000000000363c000018854480f5c000000064080f4800000000000ca0000000018a216ca000000052040868000000000001210000000000007dc0000000000016b2000000040042c480000000a408112000005410c20217
                else
                  0x165400000000000000000000000000000000000000000b660000000000000000000000434404940000000000085980000000000000000000000000165c000000000000000000000009081cc000000014d101d1000000000000000000000000000000000030a60101a20000000000000000000000000000000000000204406e40000000000052980000000000233e00000c282c4074600000002044072000000000000000000000000000000000000000000000000001a540809a00000000848811c00000000000000000000000000000000001850388066c0000000000062d000006150820348
              else
                if i < 79 then
                  0x155a000000000000000000000000005c08000064149203930000000280204560000000000030b800000000000574000006210d2035300000a890a406240000000000000000000218409042000000000c510bff0000000000015da0000000000000000000000000000000000000000000000000c082440318000008532080c3c00000000000000000000010d101280000000000000000000000048404f0000021860101b180000000c510b3700000c0292407580000185420808ec00000000000000000000010010100000000001c2029c0000000320408b8000000000000000000000148103bc
                else
                  0xf3e000019052480810000000000000000000000000000000000000000019ae000014c2048057c000000000000000000064485201e200000000000000000001400288095400000000000000000000000a101920000000000025720000000000049e800003020b10083800000000e10230000000000001540000018c018804f000000000000000000000000a102f100000000000000000000000000000000000000000114000006214d201250000000102217b6000000000002a080000034a01010000000001511033b00000c8292404f0000018542080620000000000000000000000012102e7
        else
          if i < 88 then
            if i < 84 then
              if i < 82 then
                if i < 81 then
                  0x1c204f2000000003840ad00000000840811e000000000001bcd0000000000019ee000019443480e50000000005081070000000000000000000000000000000000000000030f4000000084881e900000000c511b8700000c8192402b000000000000309c000000060080d68000000000000000000000000000000000000000000000000000a0880f0000000000001bfa00000000000000000000000000000000000000000df28000000000017fe000000002c20312000000000006cc0000032842901dc000000010010cbd00000000000000000000814208041c0000000600815d000006414920136
                else
                  0x4099040314000000020442e08000032040903bc000000008110b9600000000142053c000000000000610000000064880a4000000000000b1700000c82924047800000000000304400000000000000000000000000c840000000000035a8000001a30080b3c0000000090814a00000001401097a00000c282c406a6000018843480988000000000005bb8000000000000000000000292204ac000019053480a200000000a48819080000601092033700000002982065c000000000000000000030a60101de800000000001b9d000000000001f58000008550080fa400000000000000000003000a202e4
              else
                if i < 83 then
                  0x29a203b6000019052480d0c000000000000000000020412201c2000000000000000000000031442c900000000600848480000000000101b00000c0a90402580000000000000000000000408808b80000000c510a0700000000000000000000000000404c0000000000079d8000000151102170000000000000000000000000034ec0000000428819780000614122036100000000000000000000000000000000000000000000000000000000000000000000001dc4000000000003aac0000000000090f00000000000033b00000a421040736000000000002a6400002926210270000000000000000
                else
                  0x1e800000000000000000000000000000000640c8214c0eac00000000b0813a00000001511017500000c829a4034a000000043440b8c000000000009548000000012102f700000000000000000000000000427c00000000000dce80000000000039400000c029a407ca00000005244080c00000006288daa00000000c910219000000000001e16000000054440fac0000000a4080cc800006210d2032b00000a621840200000018043480800000031209100ca8000000000023ce00000a4190405cc00000000284077000000000000000000000000000000
            else
              if i < 86 then
                if i < 85 then
                  0x18a2366a000000042440e080000328601018600000640812017f00000001902036c0000188544804c800000008408092000000000000000000000000000000000000000000894000030a84101628000000012101b500000000000000000000000000000000000000000000000000000000000000000000001408000018c54480efc00000000000855000000015010172000000000000f9e00000000000000000000008688161800000000002323000000000000000000000000000000000000000000000000000000000000000000000016f80000000520404b000000000000000000000000000000
                else
                  0x2ee0000018504880f680000000000000000000530852031c0000042990406be000000000000000000000000001ab0000000000017db0000000000000000000000000000000000318a4900ef800000000001adc000000010220f340000000000041d80000320a6901f7800000000a102170000000000000000000000000000000000000000000000000614c020395000000000000000000000e04880f2400000000b0815e800000000e103e000000ca18040736000000000006e2000000000000000000000000000000000000002c205f000000005244043800000000000000000000001610388
              else
                if i < 87 then
                  0x374000000000000000000000000000000000000000000000000000000000000000010d4308070800000000000000000000000000000000000000000264000000002840e0c0000000000012e000000000e1023000000000000362e00000000000302000000006288de0000000000001aa500000002182075e0000000000048f8000001c091011d00000650022018d000000000001dda000000000003604000032842901e2800003000e203e700000002982068a0000000000030bc00000000000767000000000000000000000000001618000000000000000000000000000000000000000023bd
                else
                  0xca21a402b2000000000002e100000000a4880e1000000000000000000000000000000000000050040aa000000000000dfb000000000000000000000000000000000018053480e5400000000000bc88000000012101df000000000001df600000004344072c0000000000050a000000000000b64000000000001f880000000000008400000000a40810f8000062151202ac00000c2a10407e200000000000000000000000000000000006010d202d300000000000000000000000000057800000000000000000000000000000000000000000000000018853480f4c0000300649011180000000000127d
          else
            if i < 92 then
              if i < 90 then
                if i < 89 then
                  0x18e4000000000000000000030a0b100ff0000000016103d70000000000000000000150204807e00000000000000000000000c01023700000ca10240328000018c54480dbc0000000000000000000604c82016600000001902054200000000000000000000000000dc700000601512025000000000000000000000000000000000000000b08081800000000001bf20000000000000000000000324406bc000000000005db000000000000000000000000000000000001a544804900000000000015c8000000000000000000042a804061800000000000000000000000000000000000008110bcc
                else
                  0x576000006401620101000000000001d62000000005840c900000302a4100d500000214c02039b00000002a02045a00000003144327400000000000000000000010d1010300000000000363a0000000000038e8000000007080f600000001081021700000c429a40344000000e04880de400000240b101868000000000012250000042990407b00000000000000000000000000000000000000000000000000000000000000000005444090c000000007080ff000000000001b340000000000000000000000000000000000000000077c800000000000000
              else
                if i < 91 then
                  0x1840000000000000000000021284101f900000000000097b000000000001d92000000000003c00000000064084e70000000000000000000000212205b40000000000000000000000000014f8000000000000000000000000000000000012058809f80000000a6081fa8000060548201d800000a0988409b000000c005880cac000000000000000000000150101eb00000c282440764000001a4208085c0000000000000000000000000000000000c429a40580000000000000000000000009081718000064149202120000000190205d400000000484086800000000000000000000000000000
                else
                  0x192205f8000000000000000000032884101f7800000000000000000000000000000000000000000000000000040880f20000000000007c800000000000199e000019442080a040000000000000000000614122030700000c2a104074200000000000000000000000000000000004350c202f60000000000000000000000000048580000000000000000000000000000000000000000000000000000000483c000010264100e68000020508201f100000000000000000000000000000000000000000b990000020416201da000000000000000000000000000000000030284100c1000000000000000
            else
              if i < 94 then
                if i < 93 then
                  0xa6881eb8000000000000000000000000000000000000000000000000000000000000000000161025a000000000000000000000000000000000000005081fc800000000000000000000000000000000000000006d08000000000000000000000108103c4000000000000e32000000004840b48000031086900b7800000000000000000000000001f5e000000005840f600000000868815f0000000000000000000000000000000000000000000000000320a69014380000000000000000000000000000000000000000000000000000000db3800004250820263
                else
                  0x2c2026000000003244042400003204090091000006214d203830000000280206aa000008532080ec000000000000773800006210d201fe00000c42a2403fe0000000430405d000000000000b16000000000000000000000902c4077a00000005404045400000000000d88800006014d202ed0000000192204660000181058806e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000b330000000000018400000000000049b000000000000000000000000000000000000000000000000019421480dd4000000007080dd800000000e10380
              else
                if i < 95 then
                  0x64180406b00000190524806a0000000000000000000000012102cd0000000000000000000000000000000000000648809a800000000e101e600000000000000000000005004087800000000b08098000006414d2015500000002902071e000018c54480b1c000000040883dd0000000000000000000000000000000000000000000000000310a69013400000540c42065f0000000000000000000000000025ec0000000000000000000000851034e000000010220ef8000000000006fe40000000000013e80000000c810351000000000000000000018c52480b0400000000000000000000010d10162
                else
                  0xd75800000000000ce700000001802055a000000031442d1400000000b081a8800000000001a820000000000000000000000000000000000000000000000000000000000000000000000024600000000000000000000000000d1f00000000000096d00000c429a405e8000000031443364000000060081f2000000000000f9000000c021a407d6000000000004bb80000328849017d80000000000124c000000000001fae0000000038407d800000000000de8000000000000e7600000c2a1040318000010942080e88000000000004df000000000001280
      else
        if i < 112 then
          if i < 104 then
            if i < 100 then
              if i < 98 then
                if i < 97 then
                  0x73000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e700000318a4900c78000053084205a50000000000000000000000000000000000000000000000000000000000000000000000190c00000000000000000000000000000000000000000000000000018a217fa000000000003118000028007101f8000000014c1024d000000010021daa000001a52080a18000000000000000000000140109a2000000000000e8200000000000000000000000000000000000000000bfc
                else
                  0xc429a40666000015154080a9c0000000000000000000601092030a00000c099040212000018052480ef80000000000086e80000069502019b0000000000019fc0000000320407f0000000000000000000000000012470000000000000000000000000007f80000218a0101748000000000000000000000200225de00000c003880dfc0000000840817c80000000000000000000c42a2405d4000000000004b980000280071013080000000000000000000ca10a4064a000014c2108103000000000000000000000000001a2a00000c62a24024000000005204057800000000000000000000000000000
              else
                if i < 99 then
                  0x292203560000000210404e400c819040980ec80000000801127e000000001c20636000000000001dfc000000000006530000064149202f50000086180404f0000000000008dc40000000a6880da000003000e202f0000000002c204c0000000000002edc000030209100eb0000000012101e50030ac0a1060362000010942080b3c000000000004fe80000000c81015d000000000000000000000054040820000000000000000000021508203ad000000000001dde000000000000000000000000005b500000000000000000000c0a90403740000000000000000000000600848800000000811011f
                else
                  0xc082c4027c000000000000fb4000028005101c400000000000000000000c68244021c0000000028406f80000000a8880bd80000000000000000000000000000000000000000000000000000000000000000014c10240000000000000000000000000000000000000000000000000060412201f6000000000000000000000000000000000000000004fb80000000000000000000c01924061c0000185038806500000000000048780000000161013a00000000000000000000000000000000000000000000000000000000000000000000000000000018505880b7c000000005080f7800006215120233
            else
              if i < 102 then
                if i < 101 then
                  0xc498040512000018542080e500000300a89019d80000214122036800000000000254600001810488061400000000000000000000000001dec00000a6882408f8000000000000000000000000005fa800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001491015400000000000151a000014003880e80000000000000000000000016103290000000000000000000190524804080000320a490116000000000001b50000008419040338000000031442d4800000000000de88000000000007ad
                else
                  0x180071019780000000000000000000a002c4054a000000000002b00000010a60101c3000000000000000000000029020448000000053040e840000000000000000000000c510be90000000000018700000188544807180000218a0101a800000641492012e0000000000037be000000052040cfc00000000000000000000000000000000000000000750000014c43080e980000000000000000000001091011200000000000000000000000000000000000000000000000000004110f2b000000000002ed0000000000004acc000000042881bf800000000000aaa
              else
                if i < 103 then
                  0x5c8c00000000000000000000000000128000006002c40468000010c30080f7c00000000000000000000000000000000000000000368000000000000d5c00000000000bdb8000000148102b0000000010220ef000640c8214c0cb8000031086901778000000000016ef000000d210403900000000000000000000000000000000000650812016600000000000000000640c0320c0fec00000000000000000006140e20158000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000650c0203df
                else
                  0x3204059c0000000408838380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014203360000185420809b800000000000000000000000000ca3000000000000000000000000006dc400000000b080d7000005000a20233000000000002562000000000000000000000040885ea800000000000000000000000000000000000000000000000000000005280000000140102f900000000000459e000018854480e680000000000000000000204c8201f4
          else
            if i < 108 then
              if i < 106 then
                if i < 105 then
                  0x42a80407be000018042480a7c0000310869014e0000000000000000000000000000000000185424805b000000000000000000006500a2014c00000c02124077400000c002880b0800000000000500000000000000000000000010a207a4000000030040a200000000000000000000000000000000000a002c407c800000000000000000000000000000000000008410e7a00000c829a406e4000015120480404000010264100c1800000000000000000000000000000000018532080d5c00000000000d61800006414d20133000000000001854000000000004b7c00000000000000000000004110a2a
                else
                  0xc021240456000000000000000000000000000000000000148103ef000006002c406e6000000000006ef4000000000006770000000000000000000000000000000000151540808a000000000000818000000000000a7700000ca1024034e000000000000000000000000001ac000000000000000000000000000000000015050080b4000000000000bcb000000000e103f2000000002c20524000000000000000000000000000000000000085103cf00000000000000000000002044062c0000310a69010100000214122031800000002a22046c000018c544807fc000031260101f8000003214020361
              else
                if i < 107 then
                  0x15021480e7800000000000dc3000000000000cea00000000000161000000000000000000000000000000000000014c10185000000000000000000000051440624000010a60101b700000540c02025f00000002122059a000019432080a700000000000097200000614c0203bd0000000014202aa000018c52480eb0000030aa4101bc00000650812016500000a82984073400000c830080fc00000000a0080f60000000000003a200000c2a1040278000000000006f5c0000000000074580000000000123d000000000000000000000000840780000000040885cf000000000e101e0
                else
                  0x12e100000000000000000000000000000000000000000000000000000000000000000000000000000000000003110000028005101cd0000000000000000000000000000000000000000000000000000000000000000000000034e000000000000000000000002840b440000000000000000000000000234400000000000000000000004244048c000000000000000000062151201a6000000000002eb8000000004840b1c000032064101308000000000000000000000000014fa00000000000000000000000000000000000000000000
            else
              if i < 110 then
                if i < 109 then
                  0x192206fe000000054440478000000000000d7000000000000b6d00000c0212406d40000000000039680000000a48811b00000650c02038f00000c6a104038a000018552080df800000000000000000000000001d6b000000000000000000000000003108000032884901e3800000000000000000000000000000000000000000000000010264100e4000006140e201c5000000000000000000000000000000000030a07100b08000000000000000000086102403c2000000000000000000000000005c680000000000000000000000000000000000000000000000003028410098800000010810370
                else
                  0x53440ea800003286010100000000000000000000000000000000000000042440e90000000000005930000060548201f30000000000000000000000000033d0000000000000000000000012101950000000000000000063081544c061400000000b080b680000614c02037b000000002420488000000000006be0000021064100a7000006014d202e0000000000002e8e00000002144643c00c819040980cd00000650812018a000000000001390000019421480f3800000000b0819b00000000000070d00000c40244027e00000c002880ca40000318a4901c800000650c020274
              else
                if i < 111 then
                  0x3aa0000000400433cc000000040880ca80000540c4206aa000000021a2062e000000004840cac000000000005e08000000016101fc000000001c2039e0000000000000000000000000000000000000c41015300000000000143a000000000000000000000000000000000000000000000000000000000000000000424406d4000000062885658000063151202ba0000000290203d000001085008094000000000000000000006510d20152000000018a2198a000000e0588078c0000000000067e0000065085203e6000000018a216380000000314404080000310a6900cc000000000a1019f
                else
                  0x1892000000042440800000000000000000000000000000000000042a804071e0000000000007dc0000210601016f800000000001a500000000000000000000000524404100000320429019e800000000001a520000000000000000000000420407ac00000000000659800006414d20137000000000000560000001a43080eb8000000000006700000000081110540000000000022d80000000000000000000000000000000000000000000000000a6102402160000000000000000000000000000000000000000000000000c829a403bc000000000006f20000000000011f98015063151302ac
        else
          if i < 120 then
            if i < 116 then
              if i < 114 then
                if i < 113 then
                  0x298203fc0000000000032c00000000000066800000000000179e00000c42a240360000000000000000000000000006440000000148102be000000d2904045e000000053440f040000000000000000000000000000000000000000000000000000000000000000000000000000000010c103f80000000280202220000000314429140000000050816d000000000000a570000000000000000000000534405e40000000000000000000000000000000000000000000000000000000000000000000000000000000014c102400000000102220b6000000000000000000032840900c2000006140e2024c
                else
                  0xca10a407ca0000000314433cc0000000000056d8000000000000000000000190206c600000000000000000000000000000000000000000a82000000000000000000018954080b180000310a690172800000015110211000000000000000000018043480d580000320a69018d8000063149202ed00000c6292402e2000018503880a54000030aa4101e40000000000023310000000102221d4000000000002858000030a64101f4000000000001084000000000000000000000000000000000010a601018f000000000000000000000000000000000000032440cbc0000328601019f8000000109102f0
              else
                if i < 115 then
                  0xfba8000061416202d20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021a20324000018c5448068800000000000d1f00000028122019b000000000000000000008142080708000000009080d30000000105109f0000000000002df6000019443480c4c000000000000000000000085101da0000000000000000000000000027fc00003020b100d7800000000000000000000000003494000018505880e2000000000000000000000000000000
                else
                  0xc0212404720000000430405b40000000000000000000001081035900000c8292405ea0000181058806f00000000000000000000000000000000000ca10240220000019052480de00000000000000000000000c510ab700000c0292405380000188534807c800000000508144000000000000a0100000c282c402240000191520805c8000000084081e0000006214d2021c000000000000fa40000000000000000000298421035900000000000000000000c029240722000000031446e08000000000000000000000109102a80000000000000000000000000032e800000000b08089800000000000000
            else
              if i < 118 then
                if i < 117 then
                  0x14c43080c08000030aa4101a080000000000000000000002a0206c20000000000000000000000a6881ad0000000000000000000000000000000000000000000000000000000059900000000000012b00000a6882408de000000000000000000000000000000000000000000000000042a804067e0000188534804780000000a8880d300000000c510bc1000000000000000000000000000000000030a64101b680000631512034400000000000000000000000000334400000000000000000000000001745000000000000000000000000002e3000000000b080d0800000014c10128
                else
                  0x29a205960000000000000000000300a69015d800000000000000000000000000000000019021480db800000000000000000000000000cc10000000000015360000000000000000000000000073000000000000000000000842804069e00000005204055000002106410147000000000000000000000000000000000000000000000000000000007bf000000000000000000000000000000000000000000000000010a60101e7000000000000000000000000000000000000000000000000030284100ea0000065109202ea00000001802138a00000000000000000000000000000000000014d1023f
              else
                if i < 119 then
                  0x1462000000032440a1c0000000840819c80000000000000000000a82804048200000000000000000000000000bc1800000000001a6b000000000000000000000000000000000030a0b100dd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010832080d080000000000000000000614162033800000000000031800000004144072c000000086881b38000000000023c10000000024206f600000000000000000000000000000000000000001b1f0000000000015a0000000000006b6800000000000000000000000001beb
                else
                  0x5081de000000000000000000000000000000000000000000000000000000000000000061508201e200000c42a2406d8000019052480ca00000000000000000000000c810140000000000001448000000005840bb400000000000000000000001210261000000000000000000018d54080740000021060101ef0000002812202cf000000000002f6c0000000210438f8000000009081d9000006510d2011f0000000000036a0000000000006b3c00000000000000000000000000000000000000000000000018c54480a540000000000065f000000000000a16
          else
            if i < 124 then
              if i < 122 then
                if i < 121 then
                  0x53440c2800000006288596000000000000b51000000d290402f00000000038406980000000a60810d80000000000000000000c8102403d2000000021440e44000000000000000000000000023ea000000000000000000000000002f500000000000000000000000000000000000000000249e000000000000000000000000000000000000150101dc00000a890a406da000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000540c0202d000000000000045a0000000000000000000000000000000000650c02020e
                else
                  0x3d0000000005840a680000300a4901130000000140103520000000000014ec000000000000000000000086881f0000006540a201110000000024207e8000018052480d0400000000000df0000000000000000000000000003a9600000004204092000000000b080fe000000014c10369000000000000000000000030040ea00000000648809a800006154820319000000000000000000000052440c84000000000000000000000148102a1000000000000000000000000008f24000030a64101aa800000000001768000000000002ec4000000000001f5c0000000000093b000000000000000
              else
                if i < 123 then
                  0xc0292405640000000000025d800003288690105000000000000a4c000000000000000000000000000000000000000000000000000148102d800000c42a240758000000000005d10000000000000000000000000000000000000000045de0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015121480e9c00000000000000000000000000000000000000000000000000000000000000031086900f680000000000128600000000142036e000000000000000000000007081e2800006140e20108
                else
                  0x194a000000000000000000032842901a68000061416202ad000000000000000000000a04880cd80000000000000000000000000000000000001802051c0000000000000000000000000000000000000000011e000000000000000000000042040c440000000868816380000000000000000000ca10a406a0000000000002bb4000030a841008f00000540c420646000000000000000005414c430c089c000000000005020000061416201560000000180207c20000000000049dc0000000a4080d70000000012102db
            else
              if i < 126 then
                if i < 125 then
                  0x2cbc0000000000000000000000000000000000000000053e0000000000000000000302a4100c980000650852037e00000c021240438000000000000000000032042901df00000604c8201d00000000000015100000000000031cc000000007080ca000000000001b5e000000000002ec0000000000001c7800000000000000000000010d102ef00000000000000000000000484080c000000000000000000000150103b1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a4080ed000000000000000
                else
                  0x300a4901f8800002041620182000000000001514000000000000000000000000000000000000012103b5000000000000f06006414c534c08a00000000000000000000000000126e00000c82924050000000000000000000000008488081000000000000190000000000000000000001a540809a400000000000000000005354c201ab00000000000000000000000000000000000000000000000000000000000000000010220efe000014d10481128000000000000d6800000010c1013a000000000003498000000000005ed800000000000000000000000000906
              else
                if i < 127 then
                  0x620162019900000000000173a0000000000030e400000000000674800000000a1018100000001902053c000019021480ce400000000000d458000000000003da0000000000014ee00000000000079000000000000000000000000000000000000d2a0405c2000000000000000000000040880b70000000000000000000000024202ee000000000000000000000086881dc000000000000000000000002c2061200000000000000000000000000aed0000000012103cc00000c0212404a6000000000006b7c00000000000000000000000000000
                else
                  0x536800000000000cc000000002a02065400000000000000000000000000132800006414d203740000000000000000063085544c0cac000000000000000000000000000000000000000000000000000000000000000000000000000000001001126500000000000000000640c8214c0d0000000000000000000000000000755000000000000000000018503880448000000000000000000000000002a30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ecd800000000000000
  else
    if i < 192 then
      if i < 160 then
        if i < 144 then
          if i < 136 then
            if i < 132 then
              if i < 130 then
                if i < 129 then
                  0x7081ba8000000080112f4000000000003e00000000052440434000030a64101d280000650c8202fd00000000142055e000000000005a00000000060084e50000000016101d80000000000015d4000019430080bc4000032886901dd00000621512018900000002182044a0000000000000000000000a4880f3000000000000000000000001c203b2000000000004234000000000003c000000000000077c0000000000002c20000000000030a80000000000066c800000000000ad200000c810a4066e0000000000000000000000a68816c800000000000722
                else
                  0x26560000000320424780000000000058300000000000177a000000000002da6000019421480d6800000000000938000000000001296000000000002040000001a54080f40000000000000000000000000000000000000000000000000000000000000000000000000000000000c9101bf00000000000232a000000000006cc80000000000054d80000000000000000000a610a40762000000000002e780000000000000000000604122017400000c829a407080000000320407c80000000070812d0000000140103a20000000000000000000000540408440000328601013080000000c511b06
              else
                if i < 131 then
                  0x6f640000000640819b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000121000000000000000000000000000000000006214d203680000000000047a4000000032040b380000302a4100ae80000000000127400000c421a4059e000000030040cc400000000000000000000015010239000000001c205cc0000000000000000000280051017b0000000000000000000000000000000000000000000000000000000081300000000000000000000ca1804045000000000000253c000032803100f3800000010c1026e
                else
                  0x35ca0000000000000000000000000000000000215402030900000c0a90403d800000000000000000000000000000000000000000a9000000000000000000624c8400c06e000000000000fec80000000000000000000600144050a00000000000000000000000000bf88000000000000000000000000000000000000000000000000000000000000000621512014e00000000000000000000000000000000000000000000000000000001b7c0000000000003160000000000033b800000006288dba800000000a101840000000000000000000000000042bc00000000000000000000000000000
            else
              if i < 134 then
                if i < 133 then
                  0x1962000018052480b000000000a6880b780000204c82017200000c02124064c000019443480718000000000005d6800000000000b11000000000000000000000000002f04000000084080aa80000001401031b000000000002418000000e0488066000003204290187800000000000a270000000000000000000185420806540000000a80818100000541402030d000000000000000000000054440da8000000040883c480000000000000000000000000000000000000000000000000000000000000005414c20189000000000000000000018532080c78000000000004ad8000000000001bf
                else
                  0x21b6000000030040ea80000000a0081010000000108101e400000000000175a0000000000027940000320a690098000000000e1026500000000000140600214c8500c0c2c0000000000000000000001001019e000000000000000000018552080c6400000000000000000000000000000000000021020fec000000000000000000000007081bd00000000000000000000000000377a00001884348067400000000b0814f00000000c81010500000000000344e0000000000030b800000000b081dc80000000000000000000000000000000000001044486400000004088097000000000e10325
              else
                if i < 135 then
                  0x192204f4000000000006b2400000000508137800006214d20318000000000000000000018105880720000000000003ec800000000000000000000000000000000014002880d7400000000000000000000000001ae30000000000019e6000000000000b1800000000000daf80000000c9103de0000000024203e0000000043040f540000000648819c800000000000be3000000002c20454000000000006bb00000300a69011f000000010910301000000000001586000019421480c280000000000052000000604c820113
                else
                  0x102203b40000000000061dc00000000000000000000000000c7c0000000000004fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025c40000000000000000000000600818a800000010d101fc00000c0824403a00000000000000000000000000000000000001401022a000000002420220000001a320809b400000006008148800000000000ce30000000000000000000000000000000000000000000000000000000000000000a6190405a4000010c30080f700000034641015b000000000000ca5
          else
            if i < 140 then
              if i < 138 then
                if i < 137 then
                  0x50042a080000320a49013180000000000000000000000000212c00000004344062c0000000000057a001505310c3029800000001802057200000000484067c0000000a688172000006014d203140000000000007a4000000053440af000000000000000000000000000000000000000000000000018532080fd80000000000000000000000000000000000c829a40504000000002840ae000002a0621024c800003000a203ec0000000180202960000000000005080000320a4900dc000000000000000000000000000000000000031442d20000000000000000000000151101e5
                else
                  0x479800000000000000000000000000000000000000000000000000000000000000000000000000000010aa4101fd8000065081201320000000190207cc000000021440d9000000000000000000000000000000000000000000000000000000003510000000062885f18000063151203ee0000000000034100000000000000000000000000000000000000000175200000000000000000001804348098400000000000d2b000000000e101a60000000212202f8000000005840da4000031260101f680185205083011b0000000280207e6000000000003910000000084080cc000000000001ddb
              else
                if i < 139 then
                  0x2c203d6000000000002fdc0000000640812b8000000000000000000000000000000000000000068b40000000000000000000000000000000000c021a4055400000003244058800000000000000000000000000000000000000001c440000000000048cc00000000000eb5000000010c101e100000000000000000001944348074000000000000000000000014810324000000018020704000000000000000000030a0b1014a000000014010b8b00000000000000000000005344072400000000000000000000014d102f3000000000000000000000032040b2c00000000000000000000015010255
                else
                  0x180205f800000002044420800000000000493000000000000000000000000000000000018854480dfc00000000000b38000006010920247000000000000000000000000000000000000000000000000000151103ba000000000000000000000040042c68000032886901ca000000014d101f5000000000000000000008542080ff8000021a86101f9000000000000000000000000001790000000053040dd00000000000057d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
            else
              if i < 142 then
                if i < 141 then
                  0x2f0000000042440da80000310a6901de00000640812013300000001802139c000000000001f740000000070814880000000000000000000000142063e00000000000000000000000000000000006214d20270000000000000000000010d4308098c0000000000065600000615082032000000000142062a00000000000000000000000000000000000000001aba0000000000037a8000018c54480f1800000006288657000000000000000000000001c205e80000181048804900000000000000000000545502037800000000000138c0000000204404cc00000000000000000000000001b4a
                else
                  0x474c000000000000000000000064081cb000000000000a85000000000000000000018132080570000000000011fe80000000c510a1a00000c8102402a6000000021440edc0000320a490139800000000000aee00000c02124073e000000000006cdc000010a0910185000000000001b6300000c0292405460000000540405180000000628854680000001091035100000000000362c0000000500408540000318a8900b480000600c92028400000600144064c000000000003e940000000628850880000000000000000000000000000000000000000000000000000000000000000000000000
              else
                if i < 143 then
                  0xc421a407740000000000030f00000300a89015880000600c9202cd0000000000000000000000530407bc000000000008660000000150101d500000c829a403fa000000042040b540000000628865d800000000000000000000001420496000000000000000000000000000000000000000000000000000000000000000000000000000000310a8900a70000000000000000000000290207a80000000000000000000000628895c800000000e102da0000000280215d20000000000000000000000070810a800000000000244000000000000000000008550080da80000034601017a800000000000bf0
                else
                  0xc0a104033600000000000494800c6102a8980a000000604162016b0000000000000000000000000029e0000000000005e10000000000012df000000000001526000000a03880a8c00000000000632800004350c203a2000004099040244000000031445d80000010aa0101cc0000000000000000000000000000000000000000033240000000648812a80000214c0203f90000000000003660000000000000000000000000000000000000000000000000000000000000001902048078800000000000000000000000000ed900000002a220666000018052480b68000000000005d8800006010d20311
        else
          if i < 152 then
            if i < 148 then
              if i < 146 then
                if i < 145 then
                  0x18530080c9000000000000000000000000000a4d00000001922037a0000000000000000000318a49009b8000000000003f7000000001420256000000000004b80000000000005fe0000000109103ca00000000000469e000000042440db00000000000000000000000851031400000002a020218000000000000000000001c0b1009d80000000161023800000c429a4055a000018053480d900000300a89017d00000000000000000000000000000000000000000000000000000000000000000010c102c300000ca210404d0000000002840dc8000000086080f5800000000000000
                else
                  0x61508201170000000000025220000000000000000000000868813e0000000151102420000000000035e0000018042480d3c0000302641009d00000614162018100000c2a104023800000000000277c0000000090814800000650c020374000000000000000000000053440d940000000000064f80000641492015b000000000000000000019053480664000032884901d6000000000000000000000021020504000000000006ccc0000218a0101f280000214c020327000000001c20314000018c54480cf80000000000000000000530852030d
              else
                if i < 147 then
                  0xc2a10405d80000181320807240000000000000000000000000108d00000c42a24042800000000000000000000000000000000000000000000000000000000000000000053040f100000000000000000000621512032f000000000000000000000003840d04000000000000000000000016103d9000000000000000000019053480ba0000021860101ba00000000000000000000000000000000000000000000000000000000000000006214d2016d000000000000000000000000000000000021864101cb800000000000703000000000000000000000000006be800000000000000000000000000000
                else
                  0x242047a000018542080dc00000000868811480000000c510c3f000000502c405ce0000000000000000000310a89015000000000000018900000002a22061600000000000000000000000000000000006414d2026c00000c029a4071400000000000000000000000b081668000000000023ac000000000000000000000042440b6400000000000000000006014d203dd000000021a2023a000000000004a04000000000000000000000000000000000000000000000000000000000000000000000000000000600c92033400000000000000000000000000000000000000000000000000000000000
            else
              if i < 150 then
                if i < 149 then
                  0x190204ca0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010a2078800000000000324c0000000070816b800000001210170000000000000000000008550080dd000003020b1008380000601512036100000002a220258000000000000000000031260101c280000631492022200102c282c602b0000000000006b0000000008008900000006510d203cc0000000290204580000000000033000000320a490172800000000000b0400000c829a40462000000000003e9000000006288da08000000000017d9
                else
                  0x2984099060320000018504880d04000000000000000000000000010480000000000000000000000000000000000000000000000000631492026b000000000000000000019430080c9000000000000ba180000000c511bc500000001002251e000000000000a1000ca19042981e30000000000000000000000000000000000000000000000000000000000000000000000077e00000c281c404b6000000000000000000000000000000000000109103a20000000280213f4000000005840738000000000000000000002812201250000000000000000000000000000000000000a6881d3000000000a1017a
              else
                if i < 151 then
                  0x147a00000000000321400003206490127000000000e1014d0000000014206800000000500425d40000310a8901ef80000000000000000000c82924049c000000000000000000032886901fc00000000c010989000000019220490000000004840cd8000032840900cd0000000000000000000000292203be0000000000000000000000000016d8000000000000000000000000015a600000000584066c000000007080f2000000000a10135000000001c2041c000000000006dcc000031086900bf800000014c1033d0000000000007ec0000000000040d00000300a69017600000214c020303
                else
                  0x18053480ed400000000000000000000000000000000000000000000000000000000000000000000005b60000060109202a7000000001c20220000000042040f500000000a8081630000064149203a200000000000192e000000053040890000030a84101f480000000000000000000c02a24054e000000000000000000000009080ba800006214d201a800000a00144065e000000000005e900000000000000000000604c82010e000000000000000000018c54480b1800000000000000000000000000000
          else
            if i < 156 then
              if i < 154 then
                if i < 153 then
                  0x318a890194800000014c1024c00000c62a24071e00000000584086c000010aa0101920000041081208d400000002a2202da00000000000000000000000000bd9800000000000000000000000003632000000000000000000000000005df0000000000012310000000000000000000000000000000000000000000000000000c510b7e0000000000000000000000000048700000000628862b80000000000000000000000000204e00000000000000000000000000d4180000000c01090400000000000000000000000000000000000000000be4800006414d20398
                else
                  0x2a0204e6000000000004a58000000086081f380000000c8101fb000000000000254000000000002c340000000000017e800000000000000000000000000000000000000000000000000000005aa00000520c820229000000029a2067e000000000006e8c00000000000000000000000000c230000000024205c2000008532080cfc0000000000000000000000000000000000600144077c000000000006e2800000000000ca900000000000000000000c481c40366000000000002c3400000000000000000000000000000000000000000000000000000000670000000000011cd00000000000079a
              else
                if i < 155 then
                  0x47e2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014c10315000000000000000000000000000000000000000005c08000062151202630000000000007ae000000000003b8000000000b0809400000000161025200000a818840c7e000000031443130000000007081f08000000081101b30000000288203d000001854208079000000000000961000000000000b00000000000000000000000000000000000010a60101d9800006510d201a9
                else
                  0x2122032e000000000000000000010207100cb0000063149201c50000000000018fc0000194300809f0000030a84101e080000540c4206fa000000002c202a80000000434405a80000000000064400000000000120f000000001c2028e0065108424c0f3000000000000000000000000000e6f00000c282c405bc000000000003214000000000006618000000000007ae0000000000000000000000000000000000000000055600000000000000000000000000185e000001a540806fc0000300649014a000000014410c0d000000000001404000000031442a2c00000000000000000000000000000
            else
              if i < 158 then
                if i < 157 then
                  0x3e2000000052040aa40000000000000000000001511014f000000019220294000000000002f2400000000000000000000000000156000000000000000000000000000000000000086881ea80000000000000000000000000000000000000000000000000000000000000006214d20263000000000002c5a000000050040adc0000000000000000000545502019e000000001c202ae0000000000000000000290a0101cf000006414d201a40000000000000000000000000000000000000000060480000000000000000000000000000000000000000000000000000000000000000000000000
                else
                  0x142028e00000000000487400000000000dc78000062151202ae0000000000015ec00000000284052000000006008123000000014d103ef000000000000320000018505880e880000000000000000000000000000000000000242027a0000000000000000000328861013100000000c81024800000ca210405b20000000000000000000000000000000000520c02032d00000002122038c000014d104811ec00000000000000000000000000a270000000000046e00000000000026b800000000000000000000000000a17000000000001e0a00000000000000000000000000534000000000000000
              else
                if i < 159 then
                  0x33e8000000000000000000000148101640000000000024a4000015043080a840000000000064d00000001401026400000000000000000000000000000000000000000000000000014d102de0000000000000000000000000000000000000000000000000601492032600000000000351e000000000000000000000084880f3000000010010cd5000000000000000000000000006d200000318a4900ef00000000000000000000a8280404bc0000194204806c800002a0841014b800000000000ad80000000000002a4000000054440778000029064101c80000061508202cf
                else
                  0x81480000614c8203020000000000012100000000430407100000000000000000000540c0202ed000000002c207700000000000000000000000000083600000650812013d00000000000259e0000000424405d4000000000000000000000000000000000000000000000000000524406b000000000000664800000000000000000000000000000000001a43080854000030a841010c00000000c81015500000c421a4056c0000000000000000000000640813f80000000000000000000000000000000000000000000000000000000b1d800000000000000
      else
        if i < 176 then
          if i < 168 then
            if i < 164 then
              if i < 162 then
                if i < 161 then
                  0xa610a406fe0000000000058e80000000000000000000000000124c000000000001842000000000000000000000000000000000061508202e00000000000000000062508540c0b2c00000004088094800000000001a8d000000000000204000000000004ba80000000000013a8000060548201db000000002c207140000000000009240000310a6900a58000064081201cb00000c6212405dc000000032040604000000080880a0800000000002329000000000000000000000030040bcc000029aa61009a80000000c81029b000004082c403b4000000002840cc4000000000004e0000000000000000
                else
                  0x1922075c0000000000000000000000000019380000000000109b0000000000035ee0000190534806b80000318a49008d80000001401018a00000000000000000000000000000000a8318a8980910000000000000000000000000000000000000008405f80000000050811954190500854034d0000000180205b40000185038809d8000000000000000000000000000000000000024204ec00000000000000000000000000000000000000000000000000000000000000000031443354000029842102dd000000001210228000000029a203f2000000000006eb00000318a49009a000000000000988
              else
                if i < 163 then
                  0x90c000000000000ad00000000024204e2000018052480f580000310a8900a200000000811106c00000c021a40646000001a50080a2800000000000000000000000000e7b000000010a2071800000000000000000000000000000000000014d101880000000180206d0000000000003a10000000000005c600000000000000000000000822257c000018042480c9c000030a0710101000000000000000000000000000000000018c5448074c0000320a69009b00000640852039c0000000210203a60000000000000000000310869016a000000000001af8
                else
                  0x1f38000000000000000000000009081f30000000000012ee000000000000000000018c524807a00000000a6080ac8000000000000000000000000000000000000000000000000000a688123800000000000358000000d218406f8000018505880d1400000004088091800006210d2031d00218c810a6062a0000000000048c8000003460101ae0000000000000000000000000000000000081520807a800000004088832000000000001bf500000a89024038c000010850080db000002a0861018400000000000000000000002922052e0000000000068c800000000000000000000000a1027b
            else
              if i < 166 then
                if i < 165 then
                  0x37160000000434405e800000000000d9480000000121018e00000000000024000000000000000000000000000000000000000000000000000000000000000000000001ea000000000000000000000000000b6e0000000292205c0000000000003c38000028005101398000000000000000000000102221f6000000000000000000000000005ee8000000000000000000000000013fe000000000001eac00000000000b8a800000000001a9500000002902043e0000000000000000000000000000000000000000014c000000002c203d6000000000001da000000000000000000000000000e0a
                else
                  0x1504208072c00000000000d9980000524c42046a00000000142021c0000000000000000000000000056c8000000000003a000000600144040400000000000000000002a2a81019c800000000000000000000001c206b4000000000002e5c00ca218869811a80000000c910129000000010221fba00000000000000000000000000000000005414c2038b00000ca21a4073e000000000000000000000000000000000000000000000000000298203be0000000530407a00000034601012c800006214d2023e0000000000000000000000000000000000000000081d000006050820105
              else
                if i < 167 then
                  0xe9a00000000000000000000000000000000000000000000000000000000000000018032480d180000000000000000000000000000000000a610840dee000000000000000000000000000000000000000002870000000000000000000000314431640000000000000000000000000000000000c282c403d6000018052480f5c0000310a890148800000000000000000000000000000000018142080650000000007081a98000000000000000000000000000000000000000000000000000000065000000000000000000000a00244064e0000000310407c40000300a6901a2000000000000000
                else
                  0x18854480b200000000000017500000614162017a000000000002ffa000000a04880f2c000030a84100c58000000012103d800000000000000000000000000000000000000000000000006510d2016e000000000001246000018042480a680000000000000000000000000095c0000000000014a60000189058805f8000000005080a2000000000a103d8000000000000e96000010c50080cb4000000005081f10000000081101af0000000000013e4000000054440b3c000030a0b101db8000000000017a6000000002c202fa000001a50080fc4000000000000000000064485201be
          else
            if i < 172 then
              if i < 170 then
                if i < 169 then
                  0x2840000000000000000000000000000000000000a4881a380000000000097d0000000014203a6000019052480e9c0000300a49011700000000c910b72000000000000fbe000010c30080ef00000300a890152000000000001a2700000c2a104049e000000a048808f0000018005101f48000000109102660000000000018d60000000000032180042990a0181f000000000c511bdf00000c02a2406e6000000005840b4c00a610a641819b00000000000000000000000000196400000005204041c0000000000015780000621512019e
                else
                  0x16ae000000031446fe800000000708185000000000000000000000000000000000000005840e780000000628864180000000000037800000000000000000000000000000000000000000000000000000000a36000000000001482000001a30080f0000000000000bb700000524c4205d1000004282c406ea0000181420805200000000000000000000000c9103fe00000000000198a000000000005cb40000310a8900e500000001511027c00000a4210406fe0000000000000000000000000000000000000000000000000a8280407e400001814208068400002826210210800000000001a1a
              else
                if i < 171 then
                  0x2102056a0000000314431c400000000000000000000000000000000000000000000000019443080b4c0000000848810980000000000000000000c082c402640000000000000000000000000000000000000c9103c3000000029a20294000000004840cac000000000003be000000000000000000000000000000000000031444b84000000000000000000000000000000000000000000000000000000000000000190a0101ee00000000000000000000000000000000000000000000000000000000000000000000000000000000000004640000001a420809b800000000000000000000000000000
                else
                  0xa82104041000000000000000000000000000000000000000000b7b0000000000000000000000000009dc00000000000757800006414d203aa000000000000000000000000000000000000062886100000000000000000000064180406d60000000028407b80000000000051b8000000109101820000000000005e40000194300809bc000001409101bd80000000000000000000000142066a0000190204807440000302a4100c58000000012101e4000000010022d080000180534809e4000000000009300000000150101c400000000000190e000000000002c40000000086081dd000000000000fad
            else
              if i < 174 then
                if i < 173 then
                  0x141a000000052040be8000030a841010580000000c91037700000c810a406ec0000000000000000000000000053d80000000000000000000a221a40c3c000000000005c1c0000000000000000000000000101e00000c8292402440000000000000000000000000000000000000000000000000c62a2404a60064140214c0da80000328869011a000000000001bcc00298ca10a60784000019032080450000000000003cf000000004110f000000000000025fe0000188434805e00000000000000000000000000000000000000000000000000000000000000002a0a0101ae800000000e10130
                else
                  0x2c2069c0000000414405a40000000a60816c8000000000000000000000192202940000000000000000000318a4901f2000005354c203420000000000000000000000048409c000000000000000000000000000000000000001c202cc00001805348089800000000000000000000010d1025c00000002182031200000000000000000000000000baa800000000000946000000021020306000019443480b00000030a84100ca800000695020365000000019020428000000000002aa80000000000000000000000000000000000000000000000000000000000000000000000000000000014910153
              else
                if i < 175 then
                  0x29b800000000000000000000000000000000000000000000000000000003da8000000042881f7800000000000b2200000000000000000000000000000000000000000000000000000000b36000000018a21574000018505880c1c0000000000000000000000000000000000001902079600000000000000000000000000bab0000000000000000000000000012c2000000000000b04000000000006690000000000012440000042990407440000000534405fc000032040900cc800000000000000000000000000e9800000000000000000000000000000000000000000000
                else
                  0xc0212404ea000000031442d3400000000000000000000000a101e500000000000020e000000000002a6000000000000000000000000000000000000000000000000000000000000000000007081310000000000000000000000000025700000000000000000000000000000000000000c91028600000c2a1040374000000000000000000000000000000000000000000000000000000000000000000000000000000000000097d00000069502033d00000c0990403700000000000028f0000000084081cd800000000000000000000000000000000000031445cf8000000007080fa8019432081301b5
        else
          if i < 184 then
            if i < 180 then
              if i < 178 then
                if i < 177 then
                  0x2fcc0000000000017e00000000000000000000c829a4031e0000000524409b800000000000000000000280e2028c00000c282c404d60000000048407b800000000000000000000000000000000000000000000000000000000000000000000000000000064081201bb00000002982050c000000000005f98000000000004d280000000000000000000000000179e000000021440c74000032886901ff800000010d1012a000000000002d420000000038405100000000090809f0000064149203f700000000000187800001813208045c000000062885bd80000000000075b
                else
                  0x43040da800000000000f6c80000000000000000000ca024403800000000420407c80000000000000000000000000000000000c282c405ee0000000000000000000320a6900c3800000000000ab20000000000019f400000000000000000000000000000000000004110aa6000000000000000000000032440d3c0000000000000000000000000000000000c281c4034c00000000000000000000000000000000000000a103040000000014203f0000000000003c3000000000000000000000000000000
              else
                if i < 179 then
                  0x378000000000002e9c000029a20902040000000000017b600000000000163c0000181420805fc00000000000bdc8000032140202110000000000035e8000019442480a14000000064081bd80000001491015d000000000000000000000000000000000032840905a58000000000000000000000000000000043190204c050c0000000000000000000000000000000000000000000000000000000408000000000000000000005000a203f20000000000037760000000000000000000000860812780000000000071d000000000001922000018505880e00000000000000ce000000000000000
                else
                  0xd29040662000000000006bac0000000000057b000000000000000000000000000000000018043480fd80000320a4901b80000000140109a2000000029a20474000014d5308093000000006288ba080000624162027b00000000000253e000000054040a98000000005080e98000063149201c100000600144070200000000000000000000000000000000005000a20263000000000000000000000000000000000030a0b1010c0000060412201ff000000000000000000000e0588071400002a084101838000000000000000000000000000000000000000026b40000300a4901a8800000010c102db
            else
              if i < 182 then
                if i < 181 then
                  0x18a216f2000000000004a14000029a209025a80000000000173700000c2a9040750000000000006fb800000000000964800000000000b6c000000002c2051e00000c002880bc800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000054b800000000000000000000000000000000000000000000000000000000a5800000000000000000000000000000000000000006f380000000a60811100000000000000000000ca1804049400000c830080a80000000000004da8000000016102a6
                else
                  0x2182063400000000000000000000000000000000000000001a97000000000000000000000000000000000000000000000000000016103be000000000000000000000000000000000000000000000000000000000000000000000002aa00000000000000000000000000000000000000000000000000000000000000000000000f70000000000000000000000000000000000042a9040720000000000000000000000042881fc800006210d201450000000000018420000000300424c4000030a07101798000000000000000000000000000000054100310c18b0000000000000970000002816202d0
              else
                if i < 183 then
                  0x19421480e2400000000000000000000000001a5c000000021020740000000000000000000000000005b60000000000000000000040990403fa000000000000000000000042881d40000000000017c300000c281c402000000000000033fc0000000000053280000000000238100000c282c406b0000014d53080e2c000032040900c080000214c82033700000a0014407440000000000030dc000000000000000000000000000000000000000000000000190524809fc000000000004bf800000000000ccf00000000242070c0000190008807940000000a8080ba000000000000000
                else
                  0xc829240690000000002840ed000000000000000000006140e201900000000000024880000000000000000000300649018c8000000000000000000000000013700053085320c0e480000310a6901cb800003000a20331000000000002e1a000000000000000000000000004fd000000000001b3c00000c42a240628000019443480b38000000000007fe00000520c82017f000000029a20244000000003840c980000000000000000000000000000000000000000140800001885448093c00000000000000000006041620191000000000000000000000000000000000032884901f60008562151303eb
          else
            if i < 188 then
              if i < 186 then
                if i < 185 then
                  0x29b80000000000000000000000000000000000001802123a0000000000000000000000000000000000000000013b0000000000000000000000000000000000310869011800000000000000000000000000000000000000000000000000006408169800000000001a640000000000014ca000000000000000000000000003d6800006014920221000000001c205be0000000000000000000000a00814b800000000a10299000000000000000000010832080ef40000000000000000000000000078b00000000000000000000000000000000000000000000000006140e2012c
                else
                  0x2082020600000000000000000000000000000000000000000000000000018a21582000000004840d6c0000000000066900000530c82029b000000021a2068e000000030040898000000007080fa80000000000000000000000000000000000000000000000000000000000000000000000c5d000000000000000000000021440ea40000000000000000000000000000000000000000000000000000000000000000000000000000000000001bc500000c02a24068c00000000000000000000000000000000000000a1022500000000000000000000000000000000000000000000000000000000000
              else
                if i < 187 then
                  0x1c7c0000000314430ec000031884901bf000006010d2028b0000000210202520000000000043b00000000000019100000000000000000000000000195200000000000000000000000000000000006010d203a60000000024207d4000000003840668000000064880c980000000000177100000ca10240208000000000000000000000000000000000000000023180000000000000000000000544407340000000000016480000604c8201680000000000000000000188434809e40000000000000000000000000000000000000000000000000000000000000000000908105000000000000000
                else
                  0x36ae00001804348085c0000000a00850c800000000000c83000000019220244000000000005ff4000000084880b200000000000171a0000000000000000000000000000000000000000000000000000000000000000c42a2407880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006214d201120000000000019840000000000000000000328861019580000000c510b590000000000036580000000000049e4000000000000000000000000000000000000000000000000000544408b800000000000000000000000a103f4
            else
              if i < 190 then
                if i < 189 then
                  0xc421a40218000019032480af000002800510180000000000000976000000000002586000019053480df400000000000956800000000000000000000029020646000000000006c2800002a086100fb80000000000000000000000000000000000000584088c000000000000000000000000000000000000292206b2000000021440d54000000000000000000000000000000000000000021a6000019443480590000000000000000000060412201cc000000018a2369400000000000000000000000000000000000000a103640000000000000000000000000000000000000a68810a800006210d20347
                else
                  0x2ca80000000000000000000000000000000000000000000000000000000000000001943208089800000000000000000000000001b090000000000000000000000000000000000000000000000000000c510c45000000000000000000000000006d74000000000000000000000000007970000000000000000000000000000000000034a8100bd000000000000000000000000000000000000020440744000003486100b58000000016101760000000218205d20000000000008f000000006288673800000000000a8400218c8102602080000000000039340000000868816d000000000001a21
              else
                if i < 191 then
                  0x54040b8c000030086901ab000000000000c1c000000000000000000018032480ab800000000000000000000000001ba300000c8190405d60000185058807740000102071009000000000000000000000c01924079200000000000000000000000000000000006210d203e0000000002c203bc000018c42480f4400000000000000000000000e102bb000000000000000000019421480f64000000007081eb000003000a2038f0000000000000000000000420405940000000000000000000000000010500000000000000000000000000000000000000000df6000000000000000
                else
                  0xc082c4033800000000000401c00000006288602000006510d202b1000000018a21934000000054040e44000010264100e50000061508203bb000000d210406b60000000000005600000000000062400000631512015100000c429a40472000000000002b580000000070812a8000000000001e00000000000005d2000000000000000000000007081238000000000013ac00000c019240786000000052040d4c000032040900d1800000000000000000000010821d5e0000189048809240000320a6900a600000545502012800000c429a407ce000000000001f9c00000000000000000000010011219
    else
      if i < 224 then
        if i < 208 then
          if i < 200 then
            if i < 196 then
              if i < 194 then
                if i < 193 then
                  0xc0292405f800000000000000000000000908090000000000001b96000000021a2021800000003204089c000000005080e880000614c02034a00000000000000000000000000000000000000000d9680000000000000000000ca2184037e00000000384044c000000000000000000060151202db000000000001420000000000000000000000000000000000000012101c7000000018a21550000000031442cc0000000000003b4800000000001b3a000000502c403ca0000180324808e8000030a0b100cd80000000c910b7a000000010220290000019021480e780000300a8901fb000000000000000
                else
                  0xa6a984066e000000000000000000000009080fe800000000001b53000000000000000000000004840b5c000032842901a9000000014d1017e000000000000000000000000000000000000000009198000042140202da0000000190204a00000194434806f800003288690174000006015120267002a0ca10a606880000188544808700000000a6080eb800000010d103ba0000000000024a40000190524806300000290a010119800000000000e6d000000000000000000000000000b400000318a4900c300194320853035b00000c8292407d40000000000004580000000000000000000604162012b
              else
                if i < 195 then
                  0x21c000018853480d8000002106010134800002041620164000000001c207b6000018032480de40000000a88815780000000000000000000ca21a403d4000018d058806e0000031086900f600000520c0202c200000c02124079c00001905248046c000030284100c180000000000000000000000000250e000000000000000000000000000000000000000001a50000000000037e0000000003840e1800000000000d9b0000000000000000000000000012a40000000524404d8000032864101c6800000000000c5a0000000000000000000000000000000000320a490136800000010c1017f
                else
                  0x79c000000000002b9000000000000000000000000000bd300000c2a90406c400001905348084800000000b0814c800000000000000000000000000000000000000000dbc00000000000000000006414d2032d000000001c2027a000000000000000000000000000000000000000007a2000000000000000000000000003cfc000000000009788000000000016e200000c8190406a400000000000000000000000000de7000000000a102330000000024203180020585058c058c0000000070816300000000c81010b000000000001df80000000000068d40000320649008c0000000148101ce
            else
              if i < 198 then
                if i < 197 then
                  0x345a00000000000000000000000000d7c80000000c11015600000c829a4053c000000000000000000000000000000000000000000000000000014205f00000000000000000000000648810980000001401038200000000000362800000000000000000000000000000000000010910246002a0c62a26035800000000584055c000000000000000000006948202b900000a00244052a0000188544805d40000000000067380000000000123900000c02a24074c000000000000000000000000000000000000000000000031842aa26072a0000185058805a4000000000003d500000614c820385
                else
                  0x180434808940000210a0101a080000000c01031100320a629a6040600000c0048808900000000a8880be80000000000103d00298ca10260362000018c52480d9c000000000005cd800000000001b420000040a904034a000000043040b30000030a09101b3800000000000b0c00000001802126e000000000000000000000064881d7000000000000000000000000000000000000000000000000000000000000000000000000000000000000037900000188534809bc0000000000000000000000000000000000000000000000000000000000000000000000000000000010c101d5
              else
                if i < 199 then
                  0xc2a104028a000010c50080be00000000000000000000001501015600000c6292405b0000000000008cc0000000020889328000000148103a30000000000019220065140214c0cd40000000000000000000650c0203a3000000000001548000000e05880b7000000000000bf98000000000000000000000000000000000194434808b8000000000007318000000000017ed0000000000015be00000000000529c00003284290195000005110d2040d000000000001c0800000000000000000000000b080a180000000000000000000000000000000000000000000000000000000000000000000000000
                else
                  0x1f7e000000000000000000000086081d90000000140102cc00000c28244072000000000000332c00000000000000000006414d203dd000000000000000000000005840604000000000011c98000000080116ac000000000000000000000000000000000010264100c88000000000000000000084180407a0000000000000000000000000000000000000000000000000000000002b400000004304080c00000000000000000000010c101d900000000000000000000000000000000000000000535800000010910114000000001c2071800001805348096400000006488160000006214d20338
          else
            if i < 204 then
              if i < 202 then
                if i < 201 then
                  0x14d530805d80000000000000000000000000000000000000000259600001484208075c0000000000000000000000000000000000a0024407f8000000000000000000031086900fb000000000000a5c000000d290406400000000000000000000000000000000000000000000000000002182020a000018853480bf800000006408163000000000e1023000000000000256c000000000002d58000000000006bb000006510d2014200000c62a240466000000000005efc000000062885a8000000000a101c900000861804050e0000181048806f80000000000000000000604162011b
                else
                  0xe220000000000000000000000408809c80000615082020000000a82904061c000000000006e300000318a49018b80000000000000000000c62a24055c0000000058408b8000000000000000000021540203a30000042980407f20000000000000000000000a40815200000520c820325000000702c40636000000000007b640000000070812a80000000000000000000000000149c0000000000000000000000000000000000000000000000000000000065c0000000000000000000000000067680000000c01025b000000000002f7c0000000000000000000000000000000000214c820365
              else
                if i < 203 then
                  0x42040dbc000000000009288000000000000000000000190206c2000000042440ac8000000005080d4000000000001aff00000c62a2402020000000544406940000000000000000000604122015a0000000000019ba00000000000000000000000000000000000000000000000000000000000000015050080b2c000000000006590000000000000000000000000024e4000000004840678000018009101c580000001481031c00000000000000000000000000000000000000000000000000014c102b900000c0824402e60000000000006bc0000300849018f00000600c920248
                else
                  0x5a30000000000000000000000000000000000000290205e80000150300809680000000000000000000000000000000000000142042c000000000000000000000009081de8000000000000000000000000000000000000000000000000000000000000000000000012c000000000000000000000000000000000000062080eb00000641492020c00000000000047c0000180544809d400000000000000000000000000127000000002c20564000018d5208045c00000000b0813b8000000000016640000000000000000000000300409ec0000000000063f80000214c020332
            else
              if i < 206 then
                if i < 205 then
                  0x520408ac000000000009e800000000000079d000000000000000000000000000000000000000008c60000000000000000000000000035f2000000000002a90000030a0b10125800000014c10187000000000002d92000000020441dbc0000000000000000000601512038900320a629a602fc0000000058409d0000000064080d7000000000000a8b00000000000000000000000000000000000000000000000000000000114000000000000000000019003880454000000005081e3800006215120154
                else
                  0xca2104037a00000000000000000003028410099800000000000a5d00000c829240572000001a32080d48000000000000000000000000012c100000c282c407ce0000000000008180000000000000000000001491032c0000000024202580000000000078b40000320a4900a10000000000001a5000000000001d26000018042480e5c0000000050809180000204c820171000000000003678000000000000000000000005081268000000000007a3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000310a8901a1000000000000000
              else
                if i < 207 then
                  0x19442080b6000002a0a01019900000000000000000000c829a4055800000000000000000000000000dbc00000000c510c8a00000a82184073a00000000284053c0000300a8901b48000000148103f400000a421040428000000021440cac00003008690104000000000e101eb0000000000000000000000028406580000290a01013d00000000000000000000a6882409d0000000050040fc000000000000635800000000000000000000000000000000000000002e3000000000000000000000000000000000000000000000000000000000b0c000000009080c600000650c0203f3
                else
                  0x258e0000000204406c8000030a071013f0000000000000000000000292203f6000000000002d4c00000000000000000000000000000000000000000000000000030040dfc000029060101048000000000000000000000000000000000194204805b80000000000000000000000000000000000c019240570000000005840f78000000000008d68000061508202f900000c0824402fa000000000000000000031086901d9000006210d2018d000000d21840622000000053440db80000000000090400000614162011900218c810a60754000000054440e6800c8280429819f80000000c511b64
        else
          if i < 216 then
            if i < 212 then
              if i < 210 then
                if i < 209 then
                  0x18d6000018c52480b980000000a80810580000204c820143000000000001de8000015030483b8c000010a07101e30000065081201fd0000000000024a200000004144267c00000000000000000000010910331000000010220f9a0000000000004e8000000000000000000065109201db000000000001e040020588544c076800000000000000000000001210298003206010a6079c0000000000000000000000000087600000615082028500000c429a402f8000000000000000000030a0710130000000000000aff00000a8180407820000180434808fc00000000000000000000000000000
                else
                  0x18504880d640000000000000000000601092036f00000000000000000000000000000000002128410097000000000000b5d000000702440484000000000006e200000000000000000000001441018600000c429a40216000019430080db0000000000007b80000000000000000000000000000000000000000000000000000000000000000621512020f000000000000000000000000000000000030a84100c78000000000000000000042a80407e6000000000004800000000000011bc0000000000000000000000000000000000000000000000000300849015300000000c8102a1
              else
                if i < 211 then
                  0x8407dc000000005081bb800000000001a6800000c42a2407be0000081320805ec000000000007ff8000000000000000000000024204a4000000032040ff000000000000000000000001610221000000d2804070c000018152080598000000009081b6800000000001bd70000000000000000000151540808fc0000300649011580000214c02038200000ca8244035a000000000000000000000000005db800000000e10238000000000000000000000000003d180000000a6880f4800006210d203f20000000000029320000000304405ac00000000000b918000000140103d3
                else
                  0x34220000180324809880000000000000000085321403037500000c829a402840000000000000000000034a01017b8000000012102de000000002c203d40000000038405140000000000000000000000000000000000c029a406880000000000000000000000000000000000000c810296000000001c204de00000000000000000000000b0815200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005ca000000000a1025c0000000102203b8000000000002cd400000000000000000000000000000
            else
              if i < 214 then
                if i < 213 then
                  0x8503880dd8000000000000000000000000000000000000014205d0000000000008c9800000000000000000000000e1017100000000000000000000000000000000000000000d990000000149102c10000000210202c6000008550080db000000000000493800000000000a0c000000000001e58000000052440f70000000084080af00000631512031e00000c2980406b8000000000006d0c0000000000000000150215403035e00000c0292406aa0000000000007d00000000000000000000650c02027b00000c02a2404b00000000000089b800000000000641000000000000bf2
                else
                  0xca180406880000000000000000000000000058f80000214c0203fb0000000000000000000000000000000000000000000000000631492017c000000000000000000018542080a740000000628860c800000000000000000000000000000000018054480a3c0000000420876200000001491024d00000001922057a00000000000000000002a2a8101bf000000000000000000000000000000000000000005ca80000310a8900fb8000000000012e9000000d180406aa000000000005c20000032886901f200000000000000000000a498840acc000018c424809e8000010a0b10185000000000000000
              else
                if i < 215 then
                  0x37f0000000000000000000000086880cc800000000000000000000000000000000000000000d080000000a4080c6000000694020336000000000000000000000004840c7400002a0a0101f4000000000000bad000000000000000000000043040d3c00000000000575800000000000000000000000001880000000000000000000000000005ec000000000000ee8000000902c4050c000000000000000000000064084f280000001511015f000008610a4064c00000000000321400000346010163000000000000000000000029a2077c000000053040e900000000030809b000000000000000
                else
                  0xc421a4039e0000000520404e00000000000080a800000000001a8c00000a8180406ee00000004044077c000000000000000015063151302c30000000212203ec0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018542080a5c00000000000000000006414d2028f000000000000fb0000000000000000000030a84101a80000000000000000000000000000000000000434404140000000090808c8000000150101ca00000000142064e0000000000032d0000003440900a1800000000000e09
          else
            if i < 220 then
              if i < 218 then
                if i < 217 then
                  0x14e0000000000000000000000009081ef80000000c510cbf000000000000000000000000001d9c0000000000000000000000000000000000000242062600000000000000000000000000000000006154820358000000029220718000000000005ee80000000000000000000000000000000000000000029000000000000334800000000000000000000000001b43000000000000344000014443481acc0000000000000000000000000000000000000000248e000000000002a080000000000000000000000c9101110000000292202ee000000000005e6c00000000000000000000000000000
                else
                  0x423c0000000000058a8000062151202ea00000000000000000000000000000000000000000000000000000000000000000000000000000008532080cdc00000000000570800006214d201cd0000000000000000000000048404780000000a68819b80000001401012800000c629240592000008505880ee8000010284100f480000604162014c00000000000168400001905348067000000000000ddf0000000016101f400000c2824406f2000001a30080c140000320a6901630000000148101c70000000000000000000000000000000000000000010e000002154020344
              else
                if i < 219 then
                  0x2fc000018052480e9400000000000bc6800000000000c3c000000000000000000000043040ffc00a8318a898181000006210d201940000000000025fc000000003840e2400000000000942000000000000abc0000000000000000000000000043400000034641017b80000000000000000000000000073a000000000005f1000000000000000000006214d202fc00000ca212406b0000000000000000000010a60101e980000000000000000000c829a4039000000000000277c0000000000056480000000000000000000000000000000000000000000000000000000000000000000000000
                else
                  0x2420514000000000000000000000000000000000000000000000000000000016b8000000000000000000000000006318000063151201e30000000000003d40000194320805f00000000000000000000000000000000000c429a40242000000000000000000000000000000000000000023280000000190204c0000018d02880414000029aa6101b8000006054820133000000000000000000000052040fd0000030284100ec8000062540201fd00000c629240400000000000006b740000328869011e0000063149201d6
            else
              if i < 222 then
                if i < 221 then
                  0x18a218d0000000000000000000000000011bc80000000401010500000c819040282000018853480aa40000280071013480000214c82037700000000142073200000000000000000000000000dbe800000000000be30000000000000000000000000000000000320a4901768000000000000000000000298204ba00000002004489400000000000000000000000000f5b0000000000017d2000018c5248040800000000000edf0000000000000000000000000000000000000000000000000000a688123000000000000000000000000000000000000000000000000000000005fe800000000000000
                else
                  0x29a2061e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012102ec00000c8102402b8000000000000000000000007080a680000000000000000000000142070a000000000007534000000062080c7800000000000000000000002c202d0000000000006d300000190a01012b8000000000000000000000000016160000000530405a40000000840809580000001501014f00000c082c4023400000000000000000000000000bf780000000000000000000000000000000000000000000000000000000000000000000000000
              else
                if i < 223 then
                  0xc0824402ac0000000000000000000000000090e00000068c82035e000000000002566000018930080d340000320a4900850000000000000000000064180405cc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e72000018052480c78000000000003e1800000000e10104000000000002f4a000000a038807e40000000050817b000000014d1016f0000000000025ca00000000000000000000000000b808000000000016790000000000000000000000000000000000180071017c000000000000000
                else
                  0xc281c404e200000000000000000000006288589800000690c20126000000000001e9a000000000004a780000000000051000000001491025b0000000000000000000000000049a4000031884901b1800000000000000000000000000000000000000000000000030086901c58000000000000000000000200219ee00000000000000000000000000000000006214d2039000000000000000000000000000000000000000000000000000000000000000000002c2079a00000000000000000000000000000000000000000b2c
      else
        if i < 240 then
          if i < 232 then
            if i < 228 then
              if i < 226 then
                if i < 225 then
                  0x5444062400002800b1015680000001081021600000c29804068e000000000000000000000000007b0800000010c1025700000c8292406a800000000000401800000000000000000000000000b50000000000002e40000000032440bcc0000000000009980000000000000000000c281c4025e000000000000000000000000000000000006885203de00000c282c403f600000000000000000000000000000000000000000000000000000003626000000000000000000000086880e9000000000000000000000000003758000000000000000000000009080f3000000000000000
                else
                  0xca8144031000000005004095c00000000000ddc800000000000000000000000000000000014c4308087c00c828042981e100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000604c820143000000000000000000000000003224000000000000000000000000001b10000000000000000000000314433c0000000000000000000000000000000000000014206920000180524808b4000030a64101be800000000000000
              else
                if i < 227 then
                  0xc0292407ec0000185420809d8000000007081dd800000000000a520000000000000000000000000000000042b10a8981c0000000000000000000000000000000000000000000000000032884901c0800000001210182000000000000000000000a058804f4000000000000000000000000000000000040990402a800000000000000000000000b080a40000000000000000000000000000000000000000000000000000840812f800000000000000000006002c40478000000000002ccc000000000005740000000148102b8000000001c207b20000000000000000000034a410087800000014010a30
                else
                  0x280e2022d000000000000000000000000000000000030a07100ac80000000000000000000000000157e000000042040a600000000868815e80000000c8103fa0000000024205a20000000000000000000300869019d800000000000000000000d290405fe000000000000000000000000005d8000006210d203c500000c01924075c00000000000000000000006008173001903008530351000000002c207e000000003244070400000000000000000000000001079000000002c20638000000000001f20000000005080c6000000000000000
            else
              if i < 230 then
                if i < 229 then
                  0x4032000000000000000000000000000000000060151203db00000000000000000000000000000000000000000000000000000000000000000000000000000000000002d1c0000000000000000000000000000000000c2a904079c000000000002a7c0000000a4880f8800000000001e0400000c2a104030600000003144281c000000000000000000000000000000000000290204ca0000000000000000000300a4901858000000000000000000000014206f000000000000000000000000000000000006140e201150000000000000000000185038806c40000000000096180000521082016d
                else
                  0xa102db0000000000018d4000000000000ad8000030a60101978000000000017cb0000000000015d00000185420806bc00000000000d4e800006210d20194000000001c206a400000c850080b6800000000000000000006510d20174000000002420434000000000001cf8000000080080f40000000000000000000000000000000000180424808cc000000000001838000000151103ff000000000000000000000000000000000000086881030000000000000000000000000000000043190214c0fc800000000000d82000000000000000
              else
                if i < 231 then
                  0x64180404d20000000038408e400000000000000000000000a102d9000000000000000000000000003cac00000000000000000000000a102a100000a09884087a00000000000000000003220b1009600000000000091300000002102078c000000003840654000000000000000000000000000000000000000000000000190204804a4000000000005498000000000012970000042a104064a000000004840e3c00000000b0818e8000000012102cf0000000000000000000000000000000000000000063800000000000000000000002a02023800000000000000000000000000000000000000000000
                else
                  0xc8292405d8000000000000000000000000000000000000012101dc000000000000ea20000000048408180000000000010c800000000000000000000000001948000000a03880e50000031086900be000000000000a5a00000c0212405c0000000000001c6c00000140b1013880000600c92035e00000841804079a0000000430409f400a632842981d98000000000000000000000000035b8000000000000694000000000000000000000000001f50000000190202ea000000000007ec80000000a6880a9800000000e1036b00000000000144400000001044047c000000000003da001506315130167
          else
            if i < 236 then
              if i < 234 then
                if i < 233 then
                  0xc02a2407160000000058407340000000000000000000000000000000000c0a90403b40000000000000000000000a6880f10000000000003b300000000000367e000000000004a10000000084880d3800000000000b340000000000004a2000000050042b6400000000000d6080000000c510b0f00000c829a40624000018503880930000000005080f3000006150820160000000001c204c200001810588072800000000000090800000000a10210003288621a606040000000000000000000000a48811f000006250020133000000018a2371200000000000000000000000000000000000000000000
                else
                  0x19020564000000000008f58000032242900ae800000000000c2c00000001802052c000000005840e58000032064901d880000000000077800000002922029600000005404081c0000000a48813a800000000a10112000000000001228000000000003210000000086881b68000063151201c30000000218205a8000018043480a4c000032860101040000000012103810000000000047f4000000000005c6000000000000000000000000000000000000000000000000000000002d7800000000000000000006140e202e5000000002420210000000000000000000000000000000000000081107eb
              else
                if i < 235 then
                  0x524405dc000000000000000000000108101d20000000000025220000194434808bc000000000000000000000016101030000000000000000000194420807bc000000000003c700000000000099800000c629240698000000021440ca00000000000062d80000614122034c000000000001f2000001884348096800003026410088000000000001bba000000000000000000018c42480c44000018009101c400000001081031900000c829240374000000000005b2c000000000003cf000000000001a9f0000000000015b8000018843480dd4000010264100a6000000000e1032a
                else
                  0x40880da800000000000bb9000000000000000000000000002ba800000000b080c90000000000000000000000000000000000000000000000000328601015a80000000c510cd9000000000000000000000000006eac00000006288618000000000001766000000002c2023200000000000000000000000b0813e800000000000000000000000000000000000000000000000000086080c7800006041220148000000018a215fa000018843480b980000000648858380000001501025000328a010a60634000000000005d200000000000048c80000000c81034a
            else
              if i < 238 then
                if i < 237 then
                  0xc0824402360000000314429a0000031809100e8800000000000000000000000000000000000032440f780000000000064a800000000a102ff0000000000015de000019053480f08000000060880e2000006215120343a6328641028026c000000054440560000000000001758000000016102a5000000000000000000000000000730000000000000000000000000000000000000000000000000000000000000000000000000000000614c0203df000000000000000000000000006e640000000a48809d000000000000dd40000000000037b200000000000000000000140b101ec000000000000bec
                else
                  0xc8102403ae00420c8300c0d54000010205100cc000000000001228000000000003b48000000000002ee00000312601016a800006214d201fa000000000000000000019432080c88000000009080c6800000000000bd5003288621a6021c000000000006ca000000000000d31800000000000b830000000280206ee0000000000000000000300649015b00000000000000000000c62a2402cc0000000000000000000000000000000000420c82017e000000000000000000001a434805d0000000007081618000065081201ec000000010220284000000004840f5000000000000da6000000008010e41
              else
                if i < 239 then
                  0x320a629a60210000000000008df8000000040885f48000060151202e300000000000243200000000000284c00000006008183000000000e101a500000000000211a00001944348045c0000000000052c8000000140102f800000c8190407ce000018c52480ff0000000064081e1800000000000b60000000000000000000000000000000000000000000000000060548201e4000000021a202f2000000005840db800000002088da1800000000000000000000000004696000018843480c940000000000000000000000000000000328a010a6070a0000000424407bc000000040880d180000214c82034a
                else
                  0x201e00000003004087c0000000000000000000000000000000000002122076a000000000006b88000032042901e20000000000000000000000000000000000000000000000000000000000000000430812011500000002a02076e000000000006c70000000000000000000000016101b600000000142043c00000000000000000000000000d9d0000000149103930000000000000000000000000000000000000000000000000000000000000000a818840d88000000000000000000000000000000000061416201a6000000000000000000000052040bfc0000000a008148000000000000375
        else
          if i < 248 then
            if i < 244 then
              if i < 242 then
                if i < 241 then
                  0x84280404440000000000000000000000000083480000524c42051900000a8188409360000000000000000000000000000000000000000000000000000000000000640c0214c0f2c000010a0b101ed8000000108101dc0000000218204940000000320406e000000000000da980000614c02038f00000000000379e0000000000000000000000000050d80000540c0203be00000c42a24037c0000000000034680000102641008c800000000000c6500000001802130c000000050040904000032840900da00000000c010287
                else
                  0x10a206f0000018950080458000000000000000000000000000000000000102221d8000019053480860000000000000000000042140203d6000000000000000000000000006f880000000000000000000615082025e00000002a220278000000000004ac0000032064901330000000000010a6000000020820342000000000006fd0000000005080ec800000014d102fb0000000000002ca000000030040b400000000a688169800000000000c73000000021820210000018504880ff00000000000000000000000c8102d200000ca210404c6000000000004170000000080085a0000000000a103e5
              else
                if i < 243 then
                  0x8419040576000000000002f4c000000064081cd800000000000000000000018a23660000000000000000000021060101b280000000000000000000000000256e0020588544c0654000032884900cb000000000000000000000000000000000000000000000000000000000000000000000012f6000000000000000000019053480868000010a60101dc800000000000000000000000001342000000000000000000000000000000000000000000000000000000036f60000000500428780000000000000000000420c0202b1000000000000000000000000001f18000000000000000000061416203e7
                else
                  0x4082c40278000018c424809e00000000000056300000621512039300000000000146600000000000000000000000000000000000000000000000000029a2050000000005404070c0000318a4901620000000000000000000000000000000000000000000000000000a6080b100000000000000000000c8292407ae000000000002ab40000320429018b80000000000000000000000000000000000000000000000000000000000000000000e1016e0000000000015ec00000004344060c000000009080cb8000062540201a500000000000472c000000000006d0000000000000579800000000000000
            else
              if i < 246 then
                if i < 245 then
                  0xc0a10402260000000104448cc00000000000000000005001220391000000000000000000000000001da4000030284100870000000000012c6000000000000000000000e058804e800000000000dfa00000214c8203fa0000000000000000000000038407f40000318a49012a000000000000baa00000000000000000000000000000000000000000000000000010c10132000000018a2165c000000050040ea00000310a890172800000000000000000000002c207860000000000041cc0000034a4101da80000000000000000000c2990407560000190204807400000000000000000000000c9101a3
                else
                  0x1e8400000000000000000000000000000000000000000000000000000000000000000000002900000000000000000000000000000000000000000037960000000000000000000000000000000000000c01033700000002a22024a00001400488080800001800910190000000000000c8b000000018a2176e000018504880eb00000310869017a00000000000178700000002902036c000019442080f28000000042881f880000640c8203e7000000000000000000000000000000000000000004f7000000000000b50000000000000000000000000000000000000000004f6000000000000c73
              else
                if i < 247 then
                  0x42824406520000000000000000000000050814a00000000000122600000a42804069e0000000000000000000000628864a000003001220291000000002c2032400000000000000000000006288daf0000000000009e7000000000001832000000000002898000000000000000000000000000000000000000000000000000058406480000310a69016e00000001441016b00000c42a24054c0000000000000000000300a49015d0000061416201f40000000000015500000000000068540000000000087000000000000000000000000000000000000000000000000000000000000000000000000000
                else
                  0x30264100db80000000000000000000002a02029e0000000000000000000000000000000000000000000000000002a0206da000000000000000000000000000bf000000000a1035c0000000000000000000000038407ec0000000a408088800000000e102b500000c42a2406180000000058406c8000030064901e8800000000000a6f0000000024206a4000000000003f440000000000050c80000000000000000000428144066600000000000096c000000000003cc000000000000c1500000002122037800000000000000000000000000656800000000001b5a
          else
            if i < 252 then
              if i < 250 then
                if i < 249 then
                  0xc429a40354000000000006ce000000000000000000000000000000000000000000000000000005840504000010a64101d5000000000000ca1000000000000000000000000000000000000009081978000060149202670000000000019f8000000000003118000000000000da0000000000012440000000000000000000000000000000000000000000000000500122034100000c2a90407c0000000000000000000003464100a6800000000000000000000000000000000000000000000000032840900ce000000000001767000000000002fa4000018c42480f7c000000084081d60000000000007f0
                else
                  0x3440900e680000000c510bfc00000000000028600000000000000000000000000000000000000000000000000000000000000000021440f2400000000000d27800000000000000000000000000000000000000000000000032040900ed000000000001290000000000002116000000031442a1c0000000a8080e680000000000109b00000002a220420000018043480a1800000000000000000000000001bb8000000000002d50000000052440f0400000000000929000000010c10225000000000002f880000000000032f400000000000bc1800000000000000
              else
                if i < 251 then
                  0x31442d84000000084083c30000063151201a900000c0990402ba0000000000040a800c828042981ea000000000000ccd0000000014202f800001905248067000000000000492800000010010c3000000000000241a00000000184046c000000000000000000000109102a700000002a2204b200000000000000000000000000000000006210d2018a00000a610840d02000015050080f1c000000084081ec000000010010cb400000000000000000001905248050c0000302641009b801505310c3017800000000000000000001885448086c00000000000ab70000030012203d0
                else
                  0x212205e0000000000000000000000005081860000000000000000000000000000000000000424404e00000310a8901f200000000000000000000a8180406ac0000000000000000000000070808780000000000000000000000000000000000000000000000000000000000000000000000b13000000002420604000000000000000000000000007708000000149102c2000000000000000000000000002b6400000000b0812c00000000000232c0000000000018140000000000000000000218409045a80000000000000000000000000213200000000000795400000000b081b9800000000000000
            else
              if i < 254 then
                if i < 253 then
                  0xc829a402a4000000003840ad800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034a8000019020482f7c0000000000055f80000000000000000000000000000000000000000000000000000000dcc800000014c1012f00000000000000000640c0214c0d8c00000000000000000000000000000000000002c205c800000003204077c0000000000000000000000000000000000002a22049c000000000006a28000000000003e20000061548203de00000000000000000000000000000000000000000000000000000000a7d
                else
                  0x80f800000000000c3600000000242024a0000000000039880000310869016b8000000000000000000000000002ec0000000000000000000320a69017e800000000e101740000000190202dc00000000000059c000032005100ca800000000001b65000000d210405f000001813208070400000000000000000000000e102ee0000000292206e2000018053480ae800003006490154800000000000000000000021a202dc0000000000000000000000a0084d9000000010d1037f000000002420726000000043040664000030a09101f7000000000000944
              else
                if i < 255 then
                  0x54440f00000032040900f900000000c510abf00000c4a004029800001805348080c000032064100fe00000000c511b8500000c02a2405ac0000000300425040000328861012e800000000000000000000021020570000000000000000000030a071016e00000000000000000000c281c402400000000000024d00000000000016980000631512029400000000000362e0000000000000000000000000000000000000000000000000000000196e0000185420808040000000640816e0000060508201db0000000290205300000181520806f40000000000048f00000000161037b
                else
                  0x190534809c4000000000000000000063151202dd00000002982021a0000000000026d800000000000000000000000e1029b00000000000000000000000000000000000000000000000000000000ae000000c421a4041c00000000000000000000000000000000000000a1026f00000000000000000001884348079000003206490132800000000000000000000000000e94000000000008de400002a084101490000061416201c1000000018a219c2000000005840c8c00000000000943000006054820150000000000001de20000000000031780000000000119680000631492018c
private def hintShift (i : Nat) : Nat :=
  if i < 32 then
    if i < 16 then
      if i < 8 then
        if i < 4 then
          if i < 2 then
            if i < 1 then
              0x60020c00820020120010032420c0000004
            else
              0x401830001010010c00c90810801c0082000041101000000
          else
            if i < 3 then
              0x8000008300c0410c30020000450000072420800031421c4
            else
              0x1000002101047002040043600002043001080001040086
        else
          if i < 6 then
            if i < 5 then
              0x20000070030421011806c01010400c01c50400070011c0
            else
              0x410c3041200000040003042002002000040000100
          else
            if i < 7 then
              0x820010c00030000020810030040401c0002000246085106
            else
              0x6081041003000002044041040000042101080000
      else
        if i < 12 then
          if i < 10 then
            if i < 9 then
              0x50011011c10c10c10072c80001470020010c210008100b
            else
              0x6208041000001089082082003005044040004140001040
          else
            if i < 11 then
              0x420001020020000080820010020860030400400c50c2
            else
              0x3c00400140420c7106001000000040002042006080000081
        else
          if i < 14 then
            if i < 13 then
              0x1400050021811031890800460805000411010000411c0283
            else
              0x10308000018308000008000104e1850830011c4002041
          else
            if i < 15 then
              0x1c004400100000014104000000414300020020000b000042
            else
              0x40011c00010800020400812410030c6005000000080000
    else
      if i < 24 then
        if i < 20 then
          if i < 18 then
            if i < 17 then
              0x120104000000108004000100604034008000a140140002
            else
              0x4008008000408304210000008304b0c30c7100001045040
          else
            if i < 19 then
              0x1881430000820841c00080960000000020010d80460402c4
            else
              0x50420400000002c00491420014800c5000001101045104
        else
          if i < 22 then
            if i < 21 then
              0x490432c40810800060100000400002803c21c3340243040
            else
              0x800000400010040021400400100c20890433801800c01c2
          else
            if i < 23 then
              0x41470020072c114204204508a0021c234011a0800c10c3
            else
              0xc000200000304f00f0014020021410000c304108004d0c0
      else
        if i < 28 then
          if i < 26 then
            if i < 25 then
              0x860001c20000420060001401c100d0860040d818c000080
            else
              0xc200200400000000518e0000430000400000043002c1080
          else
            if i < 27 then
              0x708a04e0840800400890030000402430051410c800000a
            else
              0x800012810010411c11032041c50020040870050c1040001
        else
          if i < 30 then
            if i < 29 then
              0x8b0020040060840412460001435410040000002012c0
            else
              0x830051c0080240001100083009003004000004001000040
          else
            if i < 31 then
              0x1000002451400000070001000800c3000001000003040204
            else
              0x411070002800821c30000c10c000010e300001080006003
  else
    if i < 48 then
      if i < 40 then
        if i < 36 then
          if i < 34 then
            if i < 33 then
              0x1304304010005004008100005008d1c0044282000000000
            else
              0x800130413401001c0540105183049080007000080000082
          else
            if i < 35 then
              0x860c400414000100308028104008204000c0840020c4002
            else
              0x1000100002088040003000081000081002082182084000
        else
          if i < 38 then
            if i < 37 then
              0x880c00c0040000200000040000000081041042043001
            else
              0x8000504000a0056031c5240018600240285006300101
          else
            if i < 39 then
              0x21415430020401010e30003431001800410000c20c1200
            else
              0x1840050ce1000aa0010c00800000803400c70400040c1144
      else
        if i < 44 then
          if i < 42 then
            if i < 41 then
              0x4a0810490051091421c0040209000080006503148005
            else
              0x430011810040002c52c4080000000340040000348001008
          else
            if i < 43 then
              0x10400028018d00300201200300d000200003087080081040
            else
              0x2c70830001000041011462421450c2080043581083009000
        else
          if i < 46 then
            if i < 45 then
              0x20500530008104000000f0022420000000022800150c9044
            else
              0x300000d0010010000475050400441c0604000000000180
          else
            if i < 47 then
              0x810410800d00400000c0380101002080500004000040103
            else
              0x2c00c308004c14004e1400420800c074e04704b008
    else
      if i < 56 then
        if i < 52 then
          if i < 50 then
            if i < 49 then
              0xe00e2432810800400c0b401c01c31061401462c0003
            else
              0xc00050ce00c0002c30020c40472440c5000201047301041
          else
            if i < 51 then
              0x13040420c000200400930000210000d540041106001083
            else
              0x14309018110200308000001414404414530e2c2001080005
        else
          if i < 54 then
            if i < 53 then
              0x400010010800440810120851c00460c3102040080080
            else
              0x40000400c00041400000400801410481c000c101001009
          else
            if i < 55 then
              0x160010e30b643140300382083002040005241048282
            else
              0x40510030440010000c11100c200488a10304404d3c104b
      else
        if i < 60 then
          if i < 58 then
            if i < 57 then
              0x821410062401c22c404b0020c10400c500300c001100048
            else
              0x800a18408068800505c04028a2c10401001000c0002240
          else
            if i < 59 then
              0x1cf15404024414b406000147040000341013089003001
            else
              0x1010003037c00020c50000000001450060030c1202080341
        else
          if i < 62 then
            if i < 61 then
              0x832800c25420400010400086810403830400031011800c1
            else
              0x49210014008008601400024354754000148c00b141107200
          else
            if i < 63 then
              0x6801400471405801c534015300004a0c90c60011402d9042
            else
              0x10a0543811480402001810030440010400410013420c2040

private def packedLookup (bank : Nat → Nat) (width i : Nat) : Nat :=
  fld (bank (i / 32)) width (i % 32)

private def salt (s : Nat) (ws : List Nat) : Nat :=
  (hz 3 ws + s * 2654435761) &&& 4294967295

private def hintFor (s : Nat) (ws : List Nat) : Nat :=
  let h := salt s ws
  let delta := packedLookup hintShift 6 (h &&& 2047)
  let slot := ((h >>> 11) + delta) &&& 8191
  let word := packedLookup hintData 59 slot
  if word != 0 && (word &&& 255) == (h >>> 24) then (word >>> 8) - 1 else 255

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

private def recipeData : Array Nat := #[0x81388a4a2296b9824230684a0a39c0e9b0a26c6cc00049023a8e41a3015503aa36254a0629964a44a0101d5206400ea8c0d000410a06,
  0x285b8396ea90ea8c89014099a0600050000c291168d096060e0da12929c04d9282393652416850405a34d68c4a60288f0f30e23a2223,
  0x32284000040058dcdf00000a555a3288a4a100000045d000005805819193606220e859a1280e902066363e708e210ea8c0601128a672,
  0x6e28a8e0d000025cdd016863e3f8113a8d4d4d919ac8e900ea8d01405b8053501288760632685b9bb29374000081778000000002b6b7,
  0x676868cbd000018587a35b68d558e8ec047627818c8a54d5b8a405a3374a41600000000029908a641013a4c5a1412956d6f832868ca5,
  0x295168db12805a8cf16c9c80000017c68c59ae0165c95000020c3d2901a8cd9000225da1000028c8e000027273000028c3d6b6bca646,
  0xa33a65253ad0e8a51e0006005ad0e258a5f10e91a04160123a8ca100000000001b165c05a329a42434747e8da14d4dc5ac5a3a3c04a1,
  0x28c5d4040c71a1000028d369728400000125545a128918c859]

private def recipeShift : Array Nat := #[0x1804110b0018bf080e0003010803050304b800060006b301,
  0x62cd70d040104090015030100021604c4110c08c10b0b0c,
  0x4eb00e4de]

private def heads4 : Array Nat := #[0x373368]

private def codes4 : Array Nat := #[0x2b6cda59d]

private def heads5 : Array Nat := #[0x270ad5]

private def codes5 : Array Nat := #[0x985e2f1bdcd5deec29301908080981b83bda528f2ca8001909bf8c301dec7babc0695f134988e0c8e95]

private def heads6 : Array Nat := #[0x24538332800000007f]

private def codes6 : Array Nat := #[0x6cdffda19f9a621d7ae2f8c2fe3bdf11c93831f8410b813ffd0a51a988e149ef202ee9db5ff168015ddff08b4eb0887930686824001cbc02e8503d0980dfff02eb08001f5f403d9fd02b09f01cce416800bed800a8b9c04b3ce05f1930fe78232fe05b68330800492ea01cf961afd18831688800fe38001fb800480800e8417f28a12978007f209f8bc0bffc3069005fabb28d8b520a30cb801d02bd101810180188311ff05fe26fe, 0x2a08080809806e69fadf9860f9fc4934880981880802692e40fc4afd307bdd00e80802692e42f8c]

private def heads7 : Array Nat := #[0x4f92034b381306ca00f4d9f401048fd8000007f]

private def codes7 : Array Nat := #[0x1d3f6149e10e801dafa04abfb069001cef510fc08800e8001e48208a010e806f806801001f205e09c0691e017ff8701f487200cd2200e8046d7de038008800780048801fa06fe01800280078407fc0182058601fa7e158201fe078104ff2005e802f803820cfe20600d82058204fe02fe0280018502fb0780048101ff058202fe, 0x5dbff06c98809b39711802b800d80048807a820039f920dee10922016e20c8001c9fe05810dff2a802005e00880038807b805d007aff001f9ff04c98801dd9712800290e903bcf908802016e218fe0c80078006827e03f1be0803daba01e2ff078227fe16800bec812003e2df01f38106bb8703d7fd179c05e00b8806f806900be1f6200ce005f39a0880e2, 0x21ffe83bf1f8d20d880e8086018dc1a9c945a70283e103c4f901a8886e800ea4ff0d8803bdf703dbfa028b803b800482802001e2e21da010e00803c4f6268013ff07b3ef28a2258601edc801c9a1248903cbf91e8027fe168001c281168003ccc008ff0d8107c04009800bbf40028308fe13c04008800e80018bbf0c891df8080af8048b800bf7a6359809fbf005fcd907b6f805f081, 0x6edc4ed11fa1d8013f5ffe50b9ddadb149e10e801dac247fff81880805294a01df027f3960d8821ffe80a83ceb169fff909800b9e10e835fc9f09dede149e10e807ef9610e80d8827ec9007860d8821ffe802d5cdb20e80802cc609cab9489d812017f03395f99e5c97daea2cae2051ffa22fb7cb8f08e21c809f1a9c8610b811efaa10b813edd4c332fe11e0a01290e816809e0d8821ffe837afcded3488a1a640918c23e5f2f20d8821ffe8, 0x10e805dc8cea]

private def heads8 : Array Nat := #[0x9d6dfedac3fc904ef80007f]

private def codes8 : Array Nat := #[0x6d82005e01010100df2d80c86f806801007f9f00805807808080824d3e804800802f9048007810182068c01f0078001800680088103ff098104ff2002e204fe038020617f0803b808c27e0581028105fe0802fa07fe018402fd028310fc01810580018f04f2088001fe0380098203fe, 0x4e11aff0982149e10e00801f801800490068001cdf202b28e13a9f106ff14802008e211fe02a007e009800807b805d009c4f1098207fe01820b9e10e0080d8813e1ef2007ebe21893fe2001ebe201820afc08a00d8803e006f806801001f211e0802010e806f8069009e1ee200ce0048807c801f8b81bf198088206de0818, 0x5811b8708fa06fe0d802010e87a0c8e09a5d028a225860581b94024800c8020800982149e10e0080d8804f5af18800c800c8005811aff058403be4013be2020200ca04003c838080d880198b00580078005810681158608fa0813f62010e8078806800398f00c8002db901399a059d00809ef9823bce00680, 0x148082038bd201e28c018ee103bf4823f8]

private def heads9 : Array Nat := #[0x7f]

private def codes9 : Array Nat := #[0x580038102ff40400d8017800c80058109ff10800180098204fe0f80200ce004800806f806801005f0]

private def heads10 : Array Nat := #[0x7f]

private def codes10 : Array Nat := #[0x0]

private def stateCount : Nat → Nat
  | 4 => 2
  | 5 => 11
  | 6 => 76
  | 7 => 259
  | 8 => 200
  | 9 => 24
  | 10 => 1
  | _ => 0

private def headWidth : Nat → Nat
  | 4 => 30
  | 5 => 39
  | 6 => 39
  | 7 => 31
  | 8 => 23
  | 9 => 15
  | 10 => 7
  | _ => 0

private def headArray : Nat → Array Nat
  | 4 => heads4
  | 5 => heads5
  | 6 => heads6
  | 7 => heads7
  | 8 => heads8
  | 9 => heads9
  | 10 => heads10
  | _ => #[]

private def codeArray : Nat → Array Nat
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
  let step := packedAt recipeShift 8 24 (h % 53)
  if step ≥ 179 then step - 179 else
    (recipeHash 5 w + step * (1 + h % (179 - 1))) % 179

private def wireValue : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, slot =>
    let recipe := packedAt recipeData 18 24 slot
    let a := fld (recipe >>> 2) 8 0
    let b := fld (recipe >>> 2) 8 1
    match recipe &&& 3 with
    | 0 => roots.getD a 0
    | 1 => andD domain (wireValue fuel a) (wireValue fuel b)
    | 2 => orD domain (wireValue fuel a) (wireValue fuel b)
    | _ => negD domain (wireValue fuel a)

private def codeWires : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, code =>
    if code = 0 then [] else
      let i := (code &&& 255) - 1
      wireValue 10 i :: codeWires fuel (code >>> 8)

private def keyOf (ws : List Nat) : Nat :=
  let selected := (List.range 7).foldl (fun acc i =>
    if ws.contains (roots.getD i 0) then acc ||| (1 <<< i) else acc) 0
  let gen := (ws.filter fun w => !roots.contains w).map wireSlot
  let ordered := gen.insertionSort (· ≤ ·)
  selected ||| (ordered.foldr (fun i acc => (i + 1) ||| (acc <<< 8)) 0 <<< 7)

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
theorem c4_0 : layerBlock 4 1 0 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c4_1 : layerBlock 4 1 1 = true := by decide +kernel

private theorem layer4 : ∀ i, 0 ≤ i → i < stateCount 4 → caseClosed 4 i = true :=
  (range_split (span_ok c4_0) (span_ok c4_1))

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c5_0 : layerBlock 5 1 0 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c5_1 : layerBlock 5 1 1 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c5_2 : layerBlock 5 1 2 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c5_3 : layerBlock 5 1 3 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c5_4 : layerBlock 5 1 4 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c5_5 : layerBlock 5 1 5 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c5_6 : layerBlock 5 1 6 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c5_7 : layerBlock 5 1 7 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c5_8 : layerBlock 5 1 8 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c5_9 : layerBlock 5 1 9 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c5_10 : layerBlock 5 1 10 = true := by decide +kernel

private theorem layer5 : ∀ i, 0 ≤ i → i < stateCount 5 → caseClosed 5 i = true :=
  (range_split (range_split (range_split (span_ok c5_0) (span_ok c5_1)) (range_split (span_ok c5_2) (range_split (span_ok c5_3) (span_ok c5_4)))) (range_split (range_split (span_ok c5_5) (range_split (span_ok c5_6) (span_ok c5_7))) (range_split (span_ok c5_8) (range_split (span_ok c5_9) (span_ok c5_10)))))

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_0 : layerBlock 6 1 0 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_1 : layerBlock 6 1 1 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_2 : layerBlock 6 1 2 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_3 : layerBlock 6 1 3 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_4 : layerBlock 6 1 4 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_5 : layerBlock 6 1 5 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_6 : layerBlock 6 1 6 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_7 : layerBlock 6 1 7 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_8 : layerBlock 6 1 8 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_9 : layerBlock 6 1 9 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_10 : layerBlock 6 1 10 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_11 : layerBlock 6 1 11 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_12 : layerBlock 6 1 12 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_13 : layerBlock 6 1 13 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_14 : layerBlock 6 1 14 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_15 : layerBlock 6 1 15 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_16 : layerBlock 6 1 16 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_17 : layerBlock 6 1 17 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_18 : layerBlock 6 1 18 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_19 : layerBlock 6 1 19 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_20 : layerBlock 6 1 20 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_21 : layerBlock 6 1 21 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_22 : layerBlock 6 1 22 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_23 : layerBlock 6 1 23 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_24 : layerBlock 6 1 24 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_25 : layerBlock 6 1 25 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_26 : layerBlock 6 1 26 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_27 : layerBlock 6 1 27 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_28 : layerBlock 6 1 28 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_29 : layerBlock 6 1 29 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_30 : layerBlock 6 1 30 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_31 : layerBlock 6 1 31 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_32 : layerBlock 6 1 32 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_33 : layerBlock 6 1 33 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_34 : layerBlock 6 1 34 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_35 : layerBlock 6 1 35 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_36 : layerBlock 6 1 36 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_37 : layerBlock 6 1 37 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_38 : layerBlock 6 1 38 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_39 : layerBlock 6 1 39 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_40 : layerBlock 6 1 40 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_41 : layerBlock 6 1 41 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_42 : layerBlock 6 1 42 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_43 : layerBlock 6 1 43 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_44 : layerBlock 6 1 44 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_45 : layerBlock 6 1 45 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_46 : layerBlock 6 1 46 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_47 : layerBlock 6 1 47 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_48 : layerBlock 6 1 48 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_49 : layerBlock 6 1 49 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_50 : layerBlock 6 1 50 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_51 : layerBlock 6 1 51 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_52 : layerBlock 6 1 52 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_53 : layerBlock 6 1 53 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_54 : layerBlock 6 1 54 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_55 : layerBlock 6 1 55 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_56 : layerBlock 6 1 56 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_57 : layerBlock 6 1 57 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_58 : layerBlock 6 1 58 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_59 : layerBlock 6 1 59 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_60 : layerBlock 6 1 60 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_61 : layerBlock 6 1 61 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_62 : layerBlock 6 1 62 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_63 : layerBlock 6 1 63 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_64 : layerBlock 6 1 64 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_65 : layerBlock 6 1 65 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_66 : layerBlock 6 1 66 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_67 : layerBlock 6 1 67 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_68 : layerBlock 6 1 68 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_69 : layerBlock 6 1 69 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_70 : layerBlock 6 1 70 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_71 : layerBlock 6 1 71 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_72 : layerBlock 6 1 72 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_73 : layerBlock 6 1 73 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_74 : layerBlock 6 1 74 = true := by decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c6_75 : layerBlock 6 1 75 = true := by decide +kernel

private theorem layer6 : ∀ i, 0 ≤ i → i < stateCount 6 → caseClosed 6 i = true :=
  (range_split (range_split (range_split (range_split (range_split (range_split (span_ok c6_0) (span_ok c6_1)) (range_split (span_ok c6_2) (span_ok c6_3))) (range_split (range_split (span_ok c6_4) (span_ok c6_5)) (range_split (span_ok c6_6) (range_split (span_ok c6_7) (span_ok c6_8))))) (range_split (range_split (range_split (span_ok c6_9) (span_ok c6_10)) (range_split (span_ok c6_11) (range_split (span_ok c6_12) (span_ok c6_13)))) (range_split (range_split (span_ok c6_14) (span_ok c6_15)) (range_split (span_ok c6_16) (range_split (span_ok c6_17) (span_ok c6_18)))))) (range_split (range_split (range_split (range_split (span_ok c6_19) (span_ok c6_20)) (range_split (span_ok c6_21) (span_ok c6_22))) (range_split (range_split (span_ok c6_23) (span_ok c6_24)) (range_split (span_ok c6_25) (range_split (span_ok c6_26) (span_ok c6_27))))) (range_split (range_split (range_split (span_ok c6_28) (span_ok c6_29)) (range_split (span_ok c6_30) (range_split (span_ok c6_31) (span_ok c6_32)))) (range_split (range_split (span_ok c6_33) (span_ok c6_34)) (range_split (span_ok c6_35) (range_split (span_ok c6_36) (span_ok c6_37))))))) (range_split (range_split (range_split (range_split (range_split (span_ok c6_38) (span_ok c6_39)) (range_split (span_ok c6_40) (span_ok c6_41))) (range_split (range_split (span_ok c6_42) (span_ok c6_43)) (range_split (span_ok c6_44) (range_split (span_ok c6_45) (span_ok c6_46))))) (range_split (range_split (range_split (span_ok c6_47) (span_ok c6_48)) (range_split (span_ok c6_49) (range_split (span_ok c6_50) (span_ok c6_51)))) (range_split (range_split (span_ok c6_52) (span_ok c6_53)) (range_split (span_ok c6_54) (range_split (span_ok c6_55) (span_ok c6_56)))))) (range_split (range_split (range_split (range_split (span_ok c6_57) (span_ok c6_58)) (range_split (span_ok c6_59) (span_ok c6_60))) (range_split (range_split (span_ok c6_61) (span_ok c6_62)) (range_split (span_ok c6_63) (range_split (span_ok c6_64) (span_ok c6_65))))) (range_split (range_split (range_split (span_ok c6_66) (span_ok c6_67)) (range_split (span_ok c6_68) (range_split (span_ok c6_69) (span_ok c6_70)))) (range_split (range_split (span_ok c6_71) (span_ok c6_72)) (range_split (span_ok c6_73) (range_split (span_ok c6_74) (span_ok c6_75))))))))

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

private theorem layer7 : ∀ i, 0 ≤ i → i < stateCount 7 → caseClosed 7 i = true :=
  (range_split (range_split (range_split (range_split (range_split (range_split (range_split (range_split (span_ok c7_0) (span_ok c7_1)) (range_split (span_ok c7_2) (span_ok c7_3))) (range_split (range_split (span_ok c7_4) (span_ok c7_5)) (range_split (span_ok c7_6) (span_ok c7_7)))) (range_split (range_split (range_split (span_ok c7_8) (span_ok c7_9)) (range_split (span_ok c7_10) (span_ok c7_11))) (range_split (range_split (span_ok c7_12) (span_ok c7_13)) (range_split (span_ok c7_14) (span_ok c7_15))))) (range_split (range_split (range_split (range_split (span_ok c7_16) (span_ok c7_17)) (range_split (span_ok c7_18) (span_ok c7_19))) (range_split (range_split (span_ok c7_20) (span_ok c7_21)) (range_split (span_ok c7_22) (span_ok c7_23)))) (range_split (range_split (range_split (span_ok c7_24) (span_ok c7_25)) (range_split (span_ok c7_26) (span_ok c7_27))) (range_split (range_split (span_ok c7_28) (span_ok c7_29)) (range_split (span_ok c7_30) (span_ok c7_31)))))) (range_split (range_split (range_split (range_split (range_split (span_ok c7_32) (span_ok c7_33)) (range_split (span_ok c7_34) (span_ok c7_35))) (range_split (range_split (span_ok c7_36) (span_ok c7_37)) (range_split (span_ok c7_38) (span_ok c7_39)))) (range_split (range_split (range_split (span_ok c7_40) (span_ok c7_41)) (range_split (span_ok c7_42) (span_ok c7_43))) (range_split (range_split (span_ok c7_44) (span_ok c7_45)) (range_split (span_ok c7_46) (span_ok c7_47))))) (range_split (range_split (range_split (range_split (span_ok c7_48) (span_ok c7_49)) (range_split (span_ok c7_50) (span_ok c7_51))) (range_split (range_split (span_ok c7_52) (span_ok c7_53)) (range_split (span_ok c7_54) (span_ok c7_55)))) (range_split (range_split (range_split (span_ok c7_56) (span_ok c7_57)) (range_split (span_ok c7_58) (span_ok c7_59))) (range_split (range_split (span_ok c7_60) (span_ok c7_61)) (range_split (span_ok c7_62) (span_ok c7_63))))))) (range_split (range_split (range_split (range_split (range_split (range_split (span_ok c7_64) (span_ok c7_65)) (range_split (span_ok c7_66) (span_ok c7_67))) (range_split (range_split (span_ok c7_68) (span_ok c7_69)) (range_split (span_ok c7_70) (span_ok c7_71)))) (range_split (range_split (range_split (span_ok c7_72) (span_ok c7_73)) (range_split (span_ok c7_74) (span_ok c7_75))) (range_split (range_split (span_ok c7_76) (span_ok c7_77)) (range_split (span_ok c7_78) (span_ok c7_79))))) (range_split (range_split (range_split (range_split (span_ok c7_80) (span_ok c7_81)) (range_split (span_ok c7_82) (span_ok c7_83))) (range_split (range_split (span_ok c7_84) (span_ok c7_85)) (range_split (span_ok c7_86) (span_ok c7_87)))) (range_split (range_split (range_split (span_ok c7_88) (span_ok c7_89)) (range_split (span_ok c7_90) (span_ok c7_91))) (range_split (range_split (span_ok c7_92) (span_ok c7_93)) (range_split (span_ok c7_94) (span_ok c7_95)))))) (range_split (range_split (range_split (range_split (range_split (span_ok c7_96) (span_ok c7_97)) (range_split (span_ok c7_98) (span_ok c7_99))) (range_split (range_split (span_ok c7_100) (span_ok c7_101)) (range_split (span_ok c7_102) (span_ok c7_103)))) (range_split (range_split (range_split (span_ok c7_104) (span_ok c7_105)) (range_split (span_ok c7_106) (span_ok c7_107))) (range_split (range_split (span_ok c7_108) (span_ok c7_109)) (range_split (span_ok c7_110) (span_ok c7_111))))) (range_split (range_split (range_split (range_split (span_ok c7_112) (span_ok c7_113)) (range_split (span_ok c7_114) (span_ok c7_115))) (range_split (range_split (span_ok c7_116) (span_ok c7_117)) (range_split (span_ok c7_118) (span_ok c7_119)))) (range_split (range_split (range_split (span_ok c7_120) (span_ok c7_121)) (range_split (span_ok c7_122) (span_ok c7_123))) (range_split (range_split (span_ok c7_124) (span_ok c7_125)) (range_split (span_ok c7_126) (range_split (span_ok c7_127) (span_ok c7_128))))))))) (range_split (range_split (range_split (range_split (range_split (range_split (range_split (span_ok c7_129) (span_ok c7_130)) (range_split (span_ok c7_131) (span_ok c7_132))) (range_split (range_split (span_ok c7_133) (span_ok c7_134)) (range_split (span_ok c7_135) (span_ok c7_136)))) (range_split (range_split (range_split (span_ok c7_137) (span_ok c7_138)) (range_split (span_ok c7_139) (span_ok c7_140))) (range_split (range_split (span_ok c7_141) (span_ok c7_142)) (range_split (span_ok c7_143) (span_ok c7_144))))) (range_split (range_split (range_split (range_split (span_ok c7_145) (span_ok c7_146)) (range_split (span_ok c7_147) (span_ok c7_148))) (range_split (range_split (span_ok c7_149) (span_ok c7_150)) (range_split (span_ok c7_151) (span_ok c7_152)))) (range_split (range_split (range_split (span_ok c7_153) (span_ok c7_154)) (range_split (span_ok c7_155) (span_ok c7_156))) (range_split (range_split (span_ok c7_157) (span_ok c7_158)) (range_split (span_ok c7_159) (span_ok c7_160)))))) (range_split (range_split (range_split (range_split (range_split (span_ok c7_161) (span_ok c7_162)) (range_split (span_ok c7_163) (span_ok c7_164))) (range_split (range_split (span_ok c7_165) (span_ok c7_166)) (range_split (span_ok c7_167) (span_ok c7_168)))) (range_split (range_split (range_split (span_ok c7_169) (span_ok c7_170)) (range_split (span_ok c7_171) (span_ok c7_172))) (range_split (range_split (span_ok c7_173) (span_ok c7_174)) (range_split (span_ok c7_175) (span_ok c7_176))))) (range_split (range_split (range_split (range_split (span_ok c7_177) (span_ok c7_178)) (range_split (span_ok c7_179) (span_ok c7_180))) (range_split (range_split (span_ok c7_181) (span_ok c7_182)) (range_split (span_ok c7_183) (span_ok c7_184)))) (range_split (range_split (range_split (span_ok c7_185) (span_ok c7_186)) (range_split (span_ok c7_187) (span_ok c7_188))) (range_split (range_split (span_ok c7_189) (span_ok c7_190)) (range_split (span_ok c7_191) (range_split (span_ok c7_192) (span_ok c7_193)))))))) (range_split (range_split (range_split (range_split (range_split (range_split (span_ok c7_194) (span_ok c7_195)) (range_split (span_ok c7_196) (span_ok c7_197))) (range_split (range_split (span_ok c7_198) (span_ok c7_199)) (range_split (span_ok c7_200) (span_ok c7_201)))) (range_split (range_split (range_split (span_ok c7_202) (span_ok c7_203)) (range_split (span_ok c7_204) (span_ok c7_205))) (range_split (range_split (span_ok c7_206) (span_ok c7_207)) (range_split (span_ok c7_208) (span_ok c7_209))))) (range_split (range_split (range_split (range_split (span_ok c7_210) (span_ok c7_211)) (range_split (span_ok c7_212) (span_ok c7_213))) (range_split (range_split (span_ok c7_214) (span_ok c7_215)) (range_split (span_ok c7_216) (span_ok c7_217)))) (range_split (range_split (range_split (span_ok c7_218) (span_ok c7_219)) (range_split (span_ok c7_220) (span_ok c7_221))) (range_split (range_split (span_ok c7_222) (span_ok c7_223)) (range_split (span_ok c7_224) (span_ok c7_225)))))) (range_split (range_split (range_split (range_split (range_split (span_ok c7_226) (span_ok c7_227)) (range_split (span_ok c7_228) (span_ok c7_229))) (range_split (range_split (span_ok c7_230) (span_ok c7_231)) (range_split (span_ok c7_232) (span_ok c7_233)))) (range_split (range_split (range_split (span_ok c7_234) (span_ok c7_235)) (range_split (span_ok c7_236) (span_ok c7_237))) (range_split (range_split (span_ok c7_238) (span_ok c7_239)) (range_split (span_ok c7_240) (span_ok c7_241))))) (range_split (range_split (range_split (range_split (span_ok c7_242) (span_ok c7_243)) (range_split (span_ok c7_244) (span_ok c7_245))) (range_split (range_split (span_ok c7_246) (span_ok c7_247)) (range_split (span_ok c7_248) (span_ok c7_249)))) (range_split (range_split (range_split (span_ok c7_250) (span_ok c7_251)) (range_split (span_ok c7_252) (span_ok c7_253))) (range_split (range_split (span_ok c7_254) (span_ok c7_255)) (range_split (span_ok c7_256) (range_split (span_ok c7_257) (span_ok c7_258))))))))))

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

private theorem layer8 : ∀ i, 0 ≤ i → i < stateCount 8 → caseClosed 8 i = true :=
  (range_split (range_split (range_split (range_split (range_split (range_split (range_split (span_ok c8_0) (range_split (span_ok c8_1) (span_ok c8_2))) (range_split (span_ok c8_3) (range_split (span_ok c8_4) (span_ok c8_5)))) (range_split (range_split (span_ok c8_6) (range_split (span_ok c8_7) (span_ok c8_8))) (range_split (span_ok c8_9) (range_split (span_ok c8_10) (span_ok c8_11))))) (range_split (range_split (range_split (span_ok c8_12) (range_split (span_ok c8_13) (span_ok c8_14))) (range_split (span_ok c8_15) (range_split (span_ok c8_16) (span_ok c8_17)))) (range_split (range_split (span_ok c8_18) (range_split (span_ok c8_19) (span_ok c8_20))) (range_split (range_split (span_ok c8_21) (span_ok c8_22)) (range_split (span_ok c8_23) (span_ok c8_24)))))) (range_split (range_split (range_split (range_split (span_ok c8_25) (range_split (span_ok c8_26) (span_ok c8_27))) (range_split (span_ok c8_28) (range_split (span_ok c8_29) (span_ok c8_30)))) (range_split (range_split (span_ok c8_31) (range_split (span_ok c8_32) (span_ok c8_33))) (range_split (span_ok c8_34) (range_split (span_ok c8_35) (span_ok c8_36))))) (range_split (range_split (range_split (span_ok c8_37) (range_split (span_ok c8_38) (span_ok c8_39))) (range_split (span_ok c8_40) (range_split (span_ok c8_41) (span_ok c8_42)))) (range_split (range_split (span_ok c8_43) (range_split (span_ok c8_44) (span_ok c8_45))) (range_split (range_split (span_ok c8_46) (span_ok c8_47)) (range_split (span_ok c8_48) (span_ok c8_49))))))) (range_split (range_split (range_split (range_split (range_split (span_ok c8_50) (range_split (span_ok c8_51) (span_ok c8_52))) (range_split (span_ok c8_53) (range_split (span_ok c8_54) (span_ok c8_55)))) (range_split (range_split (span_ok c8_56) (range_split (span_ok c8_57) (span_ok c8_58))) (range_split (span_ok c8_59) (range_split (span_ok c8_60) (span_ok c8_61))))) (range_split (range_split (range_split (span_ok c8_62) (range_split (span_ok c8_63) (span_ok c8_64))) (range_split (span_ok c8_65) (range_split (span_ok c8_66) (span_ok c8_67)))) (range_split (range_split (span_ok c8_68) (range_split (span_ok c8_69) (span_ok c8_70))) (range_split (range_split (span_ok c8_71) (span_ok c8_72)) (range_split (span_ok c8_73) (span_ok c8_74)))))) (range_split (range_split (range_split (range_split (span_ok c8_75) (range_split (span_ok c8_76) (span_ok c8_77))) (range_split (span_ok c8_78) (range_split (span_ok c8_79) (span_ok c8_80)))) (range_split (range_split (span_ok c8_81) (range_split (span_ok c8_82) (span_ok c8_83))) (range_split (span_ok c8_84) (range_split (span_ok c8_85) (span_ok c8_86))))) (range_split (range_split (range_split (span_ok c8_87) (range_split (span_ok c8_88) (span_ok c8_89))) (range_split (span_ok c8_90) (range_split (span_ok c8_91) (span_ok c8_92)))) (range_split (range_split (span_ok c8_93) (range_split (span_ok c8_94) (span_ok c8_95))) (range_split (range_split (span_ok c8_96) (span_ok c8_97)) (range_split (span_ok c8_98) (span_ok c8_99)))))))) (range_split (range_split (range_split (range_split (range_split (range_split (span_ok c8_100) (range_split (span_ok c8_101) (span_ok c8_102))) (range_split (span_ok c8_103) (range_split (span_ok c8_104) (span_ok c8_105)))) (range_split (range_split (span_ok c8_106) (range_split (span_ok c8_107) (span_ok c8_108))) (range_split (span_ok c8_109) (range_split (span_ok c8_110) (span_ok c8_111))))) (range_split (range_split (range_split (span_ok c8_112) (range_split (span_ok c8_113) (span_ok c8_114))) (range_split (span_ok c8_115) (range_split (span_ok c8_116) (span_ok c8_117)))) (range_split (range_split (span_ok c8_118) (range_split (span_ok c8_119) (span_ok c8_120))) (range_split (range_split (span_ok c8_121) (span_ok c8_122)) (range_split (span_ok c8_123) (span_ok c8_124)))))) (range_split (range_split (range_split (range_split (span_ok c8_125) (range_split (span_ok c8_126) (span_ok c8_127))) (range_split (span_ok c8_128) (range_split (span_ok c8_129) (span_ok c8_130)))) (range_split (range_split (span_ok c8_131) (range_split (span_ok c8_132) (span_ok c8_133))) (range_split (span_ok c8_134) (range_split (span_ok c8_135) (span_ok c8_136))))) (range_split (range_split (range_split (span_ok c8_137) (range_split (span_ok c8_138) (span_ok c8_139))) (range_split (span_ok c8_140) (range_split (span_ok c8_141) (span_ok c8_142)))) (range_split (range_split (span_ok c8_143) (range_split (span_ok c8_144) (span_ok c8_145))) (range_split (range_split (span_ok c8_146) (span_ok c8_147)) (range_split (span_ok c8_148) (span_ok c8_149))))))) (range_split (range_split (range_split (range_split (range_split (span_ok c8_150) (range_split (span_ok c8_151) (span_ok c8_152))) (range_split (span_ok c8_153) (range_split (span_ok c8_154) (span_ok c8_155)))) (range_split (range_split (span_ok c8_156) (range_split (span_ok c8_157) (span_ok c8_158))) (range_split (span_ok c8_159) (range_split (span_ok c8_160) (span_ok c8_161))))) (range_split (range_split (range_split (span_ok c8_162) (range_split (span_ok c8_163) (span_ok c8_164))) (range_split (span_ok c8_165) (range_split (span_ok c8_166) (span_ok c8_167)))) (range_split (range_split (span_ok c8_168) (range_split (span_ok c8_169) (span_ok c8_170))) (range_split (range_split (span_ok c8_171) (span_ok c8_172)) (range_split (span_ok c8_173) (span_ok c8_174)))))) (range_split (range_split (range_split (range_split (span_ok c8_175) (range_split (span_ok c8_176) (span_ok c8_177))) (range_split (span_ok c8_178) (range_split (span_ok c8_179) (span_ok c8_180)))) (range_split (range_split (span_ok c8_181) (range_split (span_ok c8_182) (span_ok c8_183))) (range_split (span_ok c8_184) (range_split (span_ok c8_185) (span_ok c8_186))))) (range_split (range_split (range_split (span_ok c8_187) (range_split (span_ok c8_188) (span_ok c8_189))) (range_split (span_ok c8_190) (range_split (span_ok c8_191) (span_ok c8_192)))) (range_split (range_split (span_ok c8_193) (range_split (span_ok c8_194) (span_ok c8_195))) (range_split (range_split (span_ok c8_196) (span_ok c8_197)) (range_split (span_ok c8_198) (span_ok c8_199)))))))))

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

private theorem layer9 : ∀ i, 0 ≤ i → i < stateCount 9 → caseClosed 9 i = true :=
  (range_split (range_split (range_split (range_split (span_ok c9_0) (range_split (span_ok c9_1) (span_ok c9_2))) (range_split (span_ok c9_3) (range_split (span_ok c9_4) (span_ok c9_5)))) (range_split (range_split (span_ok c9_6) (range_split (span_ok c9_7) (span_ok c9_8))) (range_split (span_ok c9_9) (range_split (span_ok c9_10) (span_ok c9_11))))) (range_split (range_split (range_split (span_ok c9_12) (range_split (span_ok c9_13) (span_ok c9_14))) (range_split (span_ok c9_15) (range_split (span_ok c9_16) (span_ok c9_17)))) (range_split (range_split (span_ok c9_18) (range_split (span_ok c9_19) (span_ok c9_20))) (range_split (span_ok c9_21) (range_split (span_ok c9_22) (span_ok c9_23))))))

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem c10_0 : layerBlock 10 1 0 = true := by decide +kernel

private theorem layer10 : ∀ i, 0 ≤ i → i < stateCount 10 → caseClosed 10 i = true :=
  (span_ok c10_0)

set_option maxHeartbeats 2000000 in
private theorem allCases (s : Nat) (hs : s ≤ 10) :
    ∀ i < stateCount s, caseClosed s i = true := by
  intro i hi
  interval_cases s <;> first | exact layer4 i (Nat.zero_le _) hi | exact layer5 i (Nat.zero_le _) hi | exact layer6 i (Nat.zero_le _) hi | exact layer7 i (Nat.zero_le _) hi | exact layer8 i (Nat.zero_le _) hi | exact layer9 i (Nat.zero_le _) hi | exact layer10 i (Nat.zero_le _) hi | simp [stateCount] at hi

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
    (fun x : Fin 7 → Bool => (340277170581876872564418986733949943808 : Nat).testBit (tableIndex x)) t →
    11 ≤ t := by
  intro t h
  have h8 : HasCircuitSize 8 lifted t := FirstGateRelabel.relabel_size liftInput posted t h
  exact lower_to_circuit lifted target8 11 liftedTable liftedLower t h8

end FirstGate109485

open PEqualNP.MetaComplexity in
theorem numLower : ∀ t : Nat, HasCircuitSize 7
    (fun x : Fin 7 → Bool => (340277170581876872564418986733949943808 : Nat).testBit (tableIndex x)) t →
    11 ≤ t := FirstGate109485.numLower

end Lower

namespace Upper

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def upperCircuit : Circuit :=
  ⟨[⟨.and, [3, 4]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [0, 9]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.and, [4, 11]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [5, 13]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.and, [6, 15]⟩,
    ⟨.or, [8, 16]⟩], 17⟩

private def upperTable : ℕ :=
  0xFFFEFFCCFAF00000 * 2 ^ 64 + 0xFF00000000000000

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

end PEqualNP.Outside.V_meta_109485__k11

theorem PEqualNP.Outside.V_meta_109485__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277170581876872564418986733949943808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277170581876872564418986733949943808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_109485__k11.Upper.numUpper, PEqualNP.Outside.V_meta_109485__k11.Lower.numLower⟩
