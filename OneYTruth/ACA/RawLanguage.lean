import OneYTruth.ACA.Raw
import OneYTruth.ACA.Models

/-!
# Recursive first-order presentation of the number sort

The schema is indexed by two program texts. A universally valid tag
records both program indices, so the parser can recover the parameters
without searching for an instance. All auxiliary number variables in
the laws are bound. No semantic property of a program is tested when
forming the schema, including totality. The totality clause is issued
only for the syntactic fragment without search.
-/
namespace OneY.PairPTO.ACA.Second.RawSyntax
open Nat.Partrec (Code)
open Calibration Raw Fml Transfer

def plain : Code → Code
  | .zero => .zero
  | .succ => .succ
  | .left => .left
  | .right => .right
  | .pair a b => .pair (plain a) (plain b)
  | .comp a b => .comp (plain a) (plain b)
  | .prec a b => .prec (plain a) (plain b)
  | .rfind' _ => .zero

theorem noSearch (c : Code) : NoSearch (plain c) := by
  induction c <;> simp_all [plain,NoSearch]

theorem plain_eq (c : Code) (e : NoSearch c) : plain c = c := by
  induction c <;> simp_all [plain,NoSearch]

def run (c : Code) (x y : Nat) := rel (runIndex c) x y
def lt (x y : Nat) := rel lessIndex x y
def pair (x y z : Nat) := (run .left z x).and (run .right z y)
def call (c : Code) (x y z : Nat) := Fml.ex 10 ((pair x y 10).and (run c 10 z))
def call₃ (c : Code) (x y z v : Nat) := Fml.ex 9 ((pair y z 9).and (call c x 9 v))
def basic (c : Code) : Fml :=
  (all' 0 (all' 1 (all' 2 (arr (run c 0 1) (arr (run c 0 2) (.eq 1 2)))))).and
  ((all' 0 (.ex 1 (run (plain c) 0 1))).and
  ((all' 0 (all' 1 (all' 2 (all' 3 (arr (run .zero 0 1) (arr (run .zero 2 3) (.eq 1 3))))))).and
  ((all' 0 (all' 1 (.ex 2 (pair 0 1 2)))).and
    (all' 0 (all' 1 (all' 2 (all' 3 (arr (pair 0 1 2) (arr (pair 0 1 3) (.eq 2 3))))))))))

def order : Fml :=
  (all' 0 (lt 0 0).neg).and
  ((all' 0 (all' 1 (all' 2 (arr (lt 0 1) (arr (lt 1 2) (lt 0 2)))))).and
  ((all' 0 (all' 1 (alt (lt 0 1) (alt (.eq 0 1) (lt 1 0))))).and
  ((all' 0 (.ex 1 ((run .zero 0 1).and (lt 0 1).neg))).and
  ((all' 0 (all' 1 (.ex 2 ((run .succ 0 2).and (iff' (lt 1 2).neg (lt 0 1)))))).and
    (all' 0 (alt (run .zero 0 0) (.ex 1 (run .succ 1 0))))))))

def coding : Fml :=
  (all' 0 (all' 1 (.ex 2 ((pair 0 1 2).and ((lt 2 0).neg.and (lt 2 1).neg))))).and
  (all' 0 (all' 1 (all' 2 (.ex 3 ((call lookupCode 3 1 2).and
    (all' 4 (arr (lt 4 1) (.ex 5 ((call lookupCode 3 4 5).and (call lookupCode 0 4 5))))))))))

def test (c : Code) : Fml :=
  all' 0 (all' 1 (iff' (rel (indexOf c) 0 1)
    (.ex 2 ((run .zero 0 2).and (.ex 3 ((run .succ 2 3).and (call c 0 1 3)))))))

def eval (c d : Code) : Fml :=
  (all' 0 (all' 1 (iff' (run (.pair c d) 0 1)
    (.ex 2 (.ex 3 ((run c 0 2).and ((run d 0 3).and (pair 2 3 1)))))))).and
  (all' 0 (all' 1 (iff' (run (.comp c d) 0 1)
    (.ex 2 ((run d 0 2).and (run c 2 1))))))

def recurse (c d : Code) : Fml :=
  (all' 0 (all' 1 (.ex 2 ((run .zero 0 2).and
    (iff' (call (.prec c d) 0 2 1) (run c 0 1)))))).and
  (all' 0 (all' 1 (all' 2 (.ex 3 ((run .succ 1 3).and
    (iff' (call (.prec c d) 0 3 2)
      (.ex 4 ((call (.prec c d) 0 1 4).and (call₃ d 0 1 4 2)))))))))

def search (c : Code) : Fml :=
  all' 0 (all' 1 (all' 2 (.ex 3 ((run .zero 0 3).and
    (iff' (call (.rfind' c) 0 1 2)
      ((lt 2 1).neg.and ((call c 0 2 3).and (all' 4
        (arr (lt 4 1).neg (arr (lt 4 2) (.ex 5 ((call c 0 4 5).and (Fml.eq 5 3).neg))))))))))))

def laws (c d : Code) : Fml :=
  (basic c).and (order.and (coding.and ((test c).and
    ((eval c d).and ((recurse c d).and (search c))))))

theorem pure (c d : Code) : (laws c d).Pure := by
  simp [laws,basic,order,coding,test,eval,recurse,search,run,lt,call,call₃,pair,
    all',arr,alt,iff',Fml.Pure]

variable {N : Type} {W : Nat → N → N → Prop} {P : N → Prop}

structure Core (W : Nat → N → N → Prop) where
  zero : N
  S : N → N
  G : PairGraph W fstIndex sndIndex
  lookup : N → N
  z : W zeroIndex = fun _ v => zero = v
  s : W succIndex = fun i v => S i = v
  u : W lookupIndex = fun i v => lookup i = v
  single : ∀ c x y z, W (runIndex c) x y → W (runIndex c) x z → y = z
  total : ∀ c, NoSearch c → ∀ x, ∃ y, W (runIndex c) x y

def Functional (W : Nat → N → N → Prop) (c : Code) :=
  ∀ x y z, W (runIndex c) x y → W (runIndex c) x z → y = z

def Proj (W : Nat → N → N → Prop) (x y z : N) := W fstIndex z x ∧ W sndIndex z y

theorem basic_real (c : Code) (ρ : Nat → N) :
    (basic c).Real W P ρ ↔ Functional W c ∧
    (∀ x, ∃ y, W (runIndex (plain c)) x y) ∧
    (∀ x y a b, W zeroIndex x y → W zeroIndex a b → y = b) ∧
    (∀ x y, ∃ z, Proj W x y z) ∧
    (∀ x y a b, Proj W x y a → Proj W x y b → a = b) := by
  simp only [basic,real_all,real_arr,run,pair,Real]
  simp [Functional,Proj,fstIndex,sndIndex,zeroIndex]

variable [Nonempty N]
theorem core (facts : ∀ c : Code, ∀ ρ, (basic c).Real W (fun _ => False) ρ) :
    Nonempty (Core W) := by
  let a := Classical.arbitrary N
  have t (c) := (basic_real c _).mp (facts c (fun _ => a))
  have single := fun c => (t c).1
  have total (c) (e : NoSearch c) : ∀ x, ∃ y, W (runIndex c) x y := by
    simpa only [plain_eq c e] using (t c).2.1
  have graph (c) (e : NoSearch c) : ∃ f : N → N, W (runIndex c) = fun x y => f x = y := by
    choose f h using total c e
    exact ⟨f,funext fun x => funext fun y => propext ⟨fun g => single c _ _ _ (h x) g,
      fun z => z ▸ h x⟩⟩
  obtain ⟨_,_,const,onto,inj⟩ := t .zero
  obtain ⟨z,hz⟩ := total .zero trivial a
  have eqz : W zeroIndex = fun _ y => z = y := by
    funext x y
    apply propext
    exact ⟨const a z x y hz,fun e => by
      obtain ⟨v,hv⟩ := total .zero trivial x
      rwa [← e,const a z x v hz hv]⟩
  obtain ⟨s,hs⟩ := graph .succ trivial
  obtain ⟨l,hl⟩ := graph .left trivial
  obtain ⟨r,hr⟩ := graph .right trivial
  obtain ⟨u,hu⟩ := graph lookupCode lookupCode_pr
  change W fstIndex = _ at hl
  change W sndIndex = _ at hr
  simp only [Proj,hl,hr] at onto inj
  choose p hp using onto
  exact ⟨z,s,⟨p,l,r,fun x y => (hp x y).1,fun x y => (hp x y).2,
    fun x => inj _ _ _ _ (hp _ _) ⟨rfl,rfl⟩,hl,hr⟩,u,eqz,hs,hu,single,total⟩

end OneY.PairPTO.ACA.Second.RawSyntax

