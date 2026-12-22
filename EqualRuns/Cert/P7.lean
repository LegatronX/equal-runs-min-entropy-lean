module
public import EqualRuns.Finite
@[expose] public section
namespace C22

/-- Certificate for the order 7: 3 inequalities. -/
def cert7 : List Step := [
  { row := [-13, 0, 5]
    rays := [[0, 1, 0], [0, 0, 1], [5, 0, 13]]
    certs := [(1, [0, 0, 1])]
    A := 13, G := 0x5000a000f00140019001e0023, w := 5
    W := 0x58d0069542829e7a31295ae0c9c5ce75a73841753196d74a734ced88d61823a38662b83de586de58 },
  { row := [0, 1, 0]
    rays := [[0, 1, 0], [0, 0, 1], [5, 0, 13]]
    certs := []
    A := 0, G := 0x1000200030004, w := 0
    W := 0x0 },
  { row := [-3, 2, 1]
    rays := [[0, 1, 0], [0, 0, 1], [5, 1, 13], [1, 0, 3]]
    certs := [(1, [0, 0, 2, 0]), (1, [0, 0, 0, 5])]
    A := 3, G := 0x10002000300060009000c000f, w := 3
    W := 0x65065089988b6626e451d51e40951d2f67a609e9ae3667b6 }]

theorem check7 : allOK 7 5 cert7 = true := by decide +kernel
end C22
