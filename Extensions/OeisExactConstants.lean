import Mathlib

namespace Extensions.OeisExactConstants

def Q (x : ℝ) := 1-2*x-10*x^2+12*x^3-5*x^4-2*x^5-5*x^6-8*x^7-3*x^8
def Qd (x : ℝ) := -2-20*x+36*x^2-20*x^3-10*x^4-30*x^5-56*x^6-24*x^7
def B (x : ℝ) := 1+x-x^2-x^3-2*x^4
def H (x : ℝ) := -53215+156201*x+244495*x^2-710022*x^3+2291552*x^4-713591*x^5-120576*x^6+610566*x^7
def R (x : ℝ) := -106430-113318*x-70712*x^2-326190*x^3+4734*x^4+2670622*x^5+1255192*x^6+3711736*x^7

theorem staircase_certificate (x : ℝ) :
    2*(B x)^2*H x+667489*x^6*(1+x^2)*Qd x = Q x*R x := by
  unfold B H Qd Q R
  ring

def P (x : ℝ) := 4-27*x-18*x^2-11*x^3+14*x^5+10*x^6-3*x^9
def Pd (x : ℝ) := -27-36*x-33*x^2+70*x^4+60*x^5-27*x^8
def H2 (x : ℝ) := 15821028-44879319*x-447020667*x^2-596661405*x^3-422978325*x^4-93725181*x^5+125291698*x^6+194395245*x^7+68124564*x^8
def R2 (x : ℝ) := 71194626+278606790*x+189378648*x^2-52080840*x^3-367299630*x^4-181665504*x^5+135978921*x^7

theorem second_certificate (x : ℝ) :
    2*(3-2*x^3)^2*H2 x+15108769*x^8*Pd x = P x*R2 x := by
  unfold H2 Pd P R2
  ring

theorem staircase_at_root (x : ℝ) (hx : Q x = 0) :
    2*(B x)^2*H x = -(667489*x^6*(1+x^2)*Qd x) := by
  have h := staircase_certificate x
  rw [hx, zero_mul] at h
  linarith

theorem second_at_root (x : ℝ) (hx : P x = 0) :
    2*(3-2*x^3)^2*H2 x = -(15108769*x^8*Pd x) := by
  have h := second_certificate x
  rw [hx, zero_mul] at h
  linarith

def discriminant (a b c d : ℝ) :=
  b^2*c^2-4*a*c^3-4*b^3*d-27*a^2*d^2+18*a*b*c*d

theorem staircase_discriminant (x : ℝ) :
    discriminant (x^3) (x-x^2-x^3) (x^2+x^3-1) 1 =
      x^2*(1+x^2)*Q x := by
  unfold discriminant Q
  ring

theorem second_discriminant (x : ℝ) :
    discriminant x (x^2) (x^3-1) 1 = x*P x := by
  unfold discriminant P
  ring

end Extensions.OeisExactConstants
