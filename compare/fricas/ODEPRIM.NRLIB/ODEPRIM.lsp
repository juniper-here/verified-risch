
(SDEFUN |ODEPRIM;UP2UP2| ((|p| (UP)) (% (|SparseUnivariatePolynomial| UP)))
        (SPADCALL (ELT % 12) |p| (DOM_SLOT % 16))) 

(SDEFUN |ODEPRIM;indicialEquations;LL;2|
        ((|op| (L))
         (% (|List| (|Record| (|:| |center| UP) (|:| |equation| UP)))))
        (SPADCALL |op| (SPADCALL |op| (DOM_SLOT % 17)) (DOM_SLOT % 20))) 

(SDEFUN |ODEPRIM;indicialEquation;LFUP;3| ((|op| (L)) (|a| (F)) (% (UP)))
        (|ODEPRIM;indeq|
         (SPADCALL (SPADCALL (|spadConstant| % 22) 1 (DOM_SLOT % 25))
                   (SPADCALL |a| (DOM_SLOT % 12)) (DOM_SLOT % 26))
         |op| %)) 

(SDEFUN |ODEPRIM;splitDenominator;LQLR;4|
        ((|op| (LQ)) (|lg| (|List| (|Fraction| UP)))
         (% (|Record| (|:| |eq| L) (|:| |rh| (|List| (|Fraction| UP))))))
        (SPROG
         ((|cd| (|Record| (|:| |num| (|List| UP)) (|:| |den| UP)))
          (|f| (|Fraction| UP)) (|l| (L)) (#1=#:G20 NIL) (|g| NIL)
          (#2=#:G21 NIL))
         (SEQ
          (LETT |cd|
                (SPADCALL (SPADCALL |op| (DOM_SLOT % 29)) (DOM_SLOT % 32)))
          (LETT |f|
                (SPADCALL (QCDR |cd|) (SPADCALL (QCAR |cd|) (DOM_SLOT % 34))
                          (DOM_SLOT % 36)))
          (LETT |l| (|spadConstant| % 37))
          (SEQ G190
               (COND
                ((NULL (SPADCALL |op| (|spadConstant| % 40) (DOM_SLOT % 42)))
                 (GO G191)))
               (SEQ
                (LETT |l|
                      (SPADCALL |l|
                                (SPADCALL
                                 (SPADCALL
                                  (SPADCALL |f| (SPADCALL |op| (DOM_SLOT % 43))
                                            (DOM_SLOT % 44))
                                  (DOM_SLOT % 45))
                                 (SPADCALL |op| (DOM_SLOT % 46))
                                 (DOM_SLOT % 47))
                                (DOM_SLOT % 48)))
                (EXIT (LETT |op| (SPADCALL |op| (DOM_SLOT % 49)))))
               NIL (GO G190) G191 (EXIT NIL))
          (EXIT
           (CONS |l|
                 (PROGN
                  (LETT #1# NIL)
                  (SEQ (LETT |g| NIL) (LETT #2# |lg|) G190
                       (COND
                        ((OR (ATOM #2#) (PROGN (LETT |g| (CAR #2#)) NIL))
                         (GO G191)))
                       (SEQ
                        (EXIT
                         (LETT #1#
                               (CONS (SPADCALL |f| |g| (DOM_SLOT % 44)) #1#))))
                       (LETT #2# (CDR #2#)) (GO G190) G191
                       (EXIT (NREVERSE #1#))))))))) 

(SDEFUN |ODEPRIM;tau|
        ((|p| (UP)) (|pp| (UP)) (|q| (UP)) (|n| (|NonNegativeInteger|))
         (% (UP)))
        (SPROG ((#1=#:G23 NIL))
               (SPADCALL
                (SPADCALL (SPADCALL |pp| |n| (DOM_SLOT % 52))
                          (PROG2
                              (LETT #1#
                                    (SPADCALL |q|
                                              (SPADCALL |p|
                                                        (SPADCALL |q| |p|
                                                                  (DOM_SLOT %
                                                                            53))
                                                        (DOM_SLOT % 52))
                                              (DOM_SLOT % 55)))
                              (QCDR #1#)
                            (|check_union2| (QEQCAR #1# 0) (DOM_SLOT % 7)
                                            (|Union| (DOM_SLOT % 7) "failed")
                                            #1#))
                          (DOM_SLOT % 56))
                |p| (DOM_SLOT % 57)))) 

(SDEFUN |ODEPRIM;indicialEquations;LQL;6|
        ((|op| (LQ))
         (% (|List| (|Record| (|:| |center| UP) (|:| |equation| UP)))))
        (SPADCALL (QCAR (SPADCALL |op| NIL (DOM_SLOT % 51))) (DOM_SLOT % 21))) 

(SDEFUN |ODEPRIM;indicialEquations;LQUPL;7|
        ((|op| (LQ)) (|p| (UP))
         (% (|List| (|Record| (|:| |center| UP) (|:| |equation| UP)))))
        (SPADCALL (QCAR (SPADCALL |op| NIL (DOM_SLOT % 51))) |p|
                  (DOM_SLOT % 20))) 

(SDEFUN |ODEPRIM;indicialEquation;LQFUP;8| ((|op| (LQ)) (|a| (F)) (% (UP)))
        (|ODEPRIM;indeq|
         (SPADCALL (SPADCALL (|spadConstant| % 22) 1 (DOM_SLOT % 25))
                   (SPADCALL |a| (DOM_SLOT % 12)) (DOM_SLOT % 26))
         (QCAR (SPADCALL |op| NIL (DOM_SLOT % 51))) %)) 

(SDEFUN |ODEPRIM;UPfact| ((|n| (|NonNegativeInteger|)) (% (UP)))
        (SPROG
         ((|z| (UP)) (|i| NIL) (#1=#:G35 NIL) (#2=#:G42 NIL) (#3=#:G38 (UP))
          (#4=#:G36 (UP)) (#5=#:G37 NIL))
         (SEQ
          (COND ((ZEROP |n|) (|spadConstant| % 23))
                (#6='T
                 (SEQ
                  (LETT |z| (SPADCALL (|spadConstant| % 22) 1 (DOM_SLOT % 25)))
                  (EXIT
                   (PROGN
                    (LETT #5# NIL)
                    (SEQ (LETT |i| 0)
                         (LETT #2#
                               (PROG1 (LETT #1# (- |n| 1))
                                 (|check_subtype2| (>= #1# 0)
                                                   '(|NonNegativeInteger|)
                                                   '(|Integer|) #1#)))
                         G190 (COND ((|greater_SI| |i| #2#) (GO G191)))
                         (SEQ
                          (EXIT
                           (PROGN
                            (LETT #3#
                                  (SPADCALL |z|
                                            (SPADCALL
                                             (SPADCALL |i| (DOM_SLOT % 62))
                                             (DOM_SLOT % 12))
                                            (DOM_SLOT % 26)))
                            (COND
                             (#5#
                              (LETT #4# (SPADCALL #4# #3# (DOM_SLOT % 56))))
                             ('T (PROGN (LETT #4# #3#) (LETT #5# 'T)))))))
                         (LETT |i| (|inc_SI| |i|)) (GO G190) G191 (EXIT NIL))
                    (COND (#5# #4#) (#6# (|spadConstant| % 23))))))))))) 

(SDEFUN |ODEPRIM;indicialEq|
        ((|c| (UP)) (|lamb| (|List| (|NonNegativeInteger|))) (|lf| (|List| UP))
         (% (UP)))
        (SPROG
         ((|cp| (UP)) (|cc| (|SparseUnivariatePolynomial| UP)) (|f| NIL)
          (#1=#:G48 NIL) (|i| NIL) (#2=#:G47 NIL)
          (|s| (|SparseUnivariatePolynomial| UP)))
         (SEQ (LETT |cp| (SPADCALL (DOM_SLOT % 11) |c| (DOM_SLOT % 63)))
              (LETT |cc| (|ODEPRIM;UP2UP2| |c| %))
              (LETT |s| (|spadConstant| % 64))
              (SEQ (LETT |f| NIL) (LETT #1# |lf|) (LETT |i| NIL)
                   (LETT #2# |lamb|) G190
                   (COND
                    ((OR (ATOM #2#) (PROGN (LETT |i| (CAR #2#)) NIL) (ATOM #1#)
                         (PROGN (LETT |f| (CAR #1#)) NIL))
                     (GO G191)))
                   (SEQ
                    (EXIT
                     (LETT |s|
                           (SPADCALL |s|
                                     (SPADCALL (|ODEPRIM;UPfact| |i| %)
                                               (|ODEPRIM;UP2UP2|
                                                (|ODEPRIM;tau| |c| |cp| |f| |i|
                                                 %)
                                                %)
                                               (DOM_SLOT % 65))
                                     (DOM_SLOT % 66)))))
                   (LETT #2# (PROG1 (CDR #2#) (LETT #1# (CDR #1#)))) (GO G190)
                   G191 (EXIT NIL))
              (EXIT
               (SPADCALL (SPADCALL |cc| |s| (DOM_SLOT % 67))
                         (DOM_SLOT % 68)))))) 

(SDEFUN |ODEPRIM;NPmulambda|
        ((|c| (UP)) (|l| (L))
         (%
          (|Record| (|:| |mu| (|Integer|))
                    (|:| |lambda| (|List| (|NonNegativeInteger|)))
                    (|:| |func| (|List| UP)))))
        (SPROG
         ((|a| (UP)) (|d| #1=(|NonNegativeInteger|)) (|m| #2=(|Integer|))
          (|mup| #2#) (|lamb| (|List| #1#)) (|lf| (|List| UP)))
         (SEQ (LETT |lamb| (LIST (LETT |d| (SPADCALL |l| (DOM_SLOT % 69)))))
              (LETT |lf| (LIST (LETT |a| (SPADCALL |l| (DOM_SLOT % 17)))))
              (LETT |mup| (- |d| (SPADCALL |a| |c| (DOM_SLOT % 53))))
              (SEQ G190
                   (COND
                    ((NULL
                      (SPADCALL (LETT |l| (SPADCALL |l| (DOM_SLOT % 70)))
                                (|spadConstant| % 37) (DOM_SLOT % 71)))
                     (GO G191)))
                   (SEQ (LETT |a| (SPADCALL |l| (DOM_SLOT % 17)))
                        (LETT |m|
                              (- (LETT |d| (SPADCALL |l| (DOM_SLOT % 69)))
                                 (SPADCALL |a| |c| (DOM_SLOT % 53))))
                        (EXIT
                         (COND
                          ((> |m| |mup|)
                           (SEQ (LETT |mup| |m|) (LETT |lamb| (LIST |d|))
                                (EXIT (LETT |lf| (LIST |a|)))))
                          ((EQL |m| |mup|)
                           (SEQ (LETT |lamb| (CONS |d| |lamb|))
                                (EXIT (LETT |lf| (CONS |a| |lf|))))))))
                   NIL (GO G190) G191 (EXIT NIL))
              (EXIT (VECTOR |mup| |lamb| |lf|))))) 

(SDEFUN |ODEPRIM;NPbound|
        ((|c| (UP)) (|l| (L)) (|e| (UP)) (% (|NonNegativeInteger|)))
        (SPROG
         ((|rec|
           (|Record| (|:| |mu| (|Integer|))
                     (|:| |lambda| (|List| (|NonNegativeInteger|)))
                     (|:| |func| (|List| UP))))
          (|n| (|Integer|)) (#1=#:G58 NIL) (#2=#:G61 NIL))
         (SEQ (LETT |rec| (|ODEPRIM;NPmulambda| |c| |l| %))
              (LETT |n|
                    (MAX 0
                         (-
                          (SPADCALL
                           (|ODEPRIM;indicialEq| |c| (QVELT |rec| 1)
                            (QVELT |rec| 2) %)
                           (DOM_SLOT % 73)))))
              (EXIT
               (COND
                ((SPADCALL |e| (DOM_SLOT % 74))
                 (PROG1 (LETT #1# |n|)
                   (|check_subtype2| (>= #1# 0) '(|NonNegativeInteger|)
                                     '(|Integer|) #1#)))
                ('T
                 (PROG1
                     (LETT #2#
                           (MAX |n|
                                (- (SPADCALL |e| |c| (DOM_SLOT % 53))
                                   (QVELT |rec| 0))))
                   (|check_subtype2| (>= #2# 0) '(|NonNegativeInteger|)
                                     '(|Integer|) #2#)))))))) 

(SDEFUN |ODEPRIM;hdenom| ((|l| (L)) (|d| (UP)) (|e| (UP)) (% (UP)))
        (SPROG
         ((|lc| (|List| UP)) (|dd| NIL) (#1=#:G71 NIL) (#2=#:G68 (UP))
          (#3=#:G66 (UP)) (#4=#:G67 NIL))
         (SEQ
          (LETT |lc|
                (COND
                 ((SPADCALL |e| (DOM_SLOT % 74))
                  (SPADCALL |l| (DOM_SLOT % 76)))
                 (#5='T (CONS |e| (SPADCALL |l| (DOM_SLOT % 76))))))
          (EXIT
           (PROGN
            (LETT #4# NIL)
            (SEQ (LETT |dd| NIL)
                 (LETT #1#
                       (SPADCALL (SPADCALL |d| |lc| (DOM_SLOT % 79))
                                 (DOM_SLOT % 83)))
                 G190
                 (COND
                  ((OR (ATOM #1#) (PROGN (LETT |dd| (CAR #1#)) NIL))
                   (GO G191)))
                 (SEQ
                  (EXIT
                   (PROGN
                    (LETT #2#
                          (SPADCALL (QVELT |dd| 1)
                                    (|ODEPRIM;NPbound| (QVELT |dd| 1) |l| |e|
                                     %)
                                    (DOM_SLOT % 52)))
                    (COND (#4# (LETT #3# (SPADCALL #3# #2# (DOM_SLOT % 56))))
                          ('T (PROGN (LETT #3# #2#) (LETT #4# 'T)))))))
                 (LETT #1# (CDR #1#)) (GO G190) G191 (EXIT NIL))
            (COND (#4# #3#) (#5# (|spadConstant| % 23)))))))) 

(SDEFUN |ODEPRIM;denom0|
        ((|n| (|Integer|)) (|l| (L)) (|d| (UP)) (|e| (UP)) (|h| (UP)) (% (UP)))
        (SPROG
         ((|hh| NIL) (#1=#:G79 NIL) (#2=#:G77 NIL) (#3=#:G75 (UP))
          (#4=#:G73 (UP)) (#5=#:G74 NIL))
         (SEQ
          (SPADCALL (|ODEPRIM;hdenom| |l| |d| |e| %)
                    (PROGN
                     (LETT #5# NIL)
                     (SEQ (LETT |hh| NIL)
                          (LETT #1#
                                (SPADCALL (SPADCALL |h| |e| (DOM_SLOT % 84))
                                          (DOM_SLOT % 83)))
                          G190
                          (COND
                           ((OR (ATOM #1#) (PROGN (LETT |hh| (CAR #1#)) NIL))
                            (GO G191)))
                          (SEQ
                           (EXIT
                            (PROGN
                             (LETT #3#
                                   (SPADCALL (QVELT |hh| 1)
                                             (PROG1
                                                 (LETT #2#
                                                       (MAX 0
                                                            (-
                                                             (SPADCALL |e|
                                                                       (QVELT
                                                                        |hh| 1)
                                                                       (DOM_SLOT
                                                                        % 53))
                                                             |n|)))
                                               (|check_subtype2| (>= #2# 0)
                                                                 '(|NonNegativeInteger|)
                                                                 '(|Integer|)
                                                                 #2#))
                                             (DOM_SLOT % 52)))
                             (COND
                              (#5#
                               (LETT #4# (SPADCALL #4# #3# (DOM_SLOT % 56))))
                              ('T (PROGN (LETT #4# #3#) (LETT #5# 'T)))))))
                          (LETT #1# (CDR #1#)) (GO G190) G191 (EXIT NIL))
                     (COND (#5# #4#) ('T (|spadConstant| % 23))))
                    (DOM_SLOT % 56))))) 

(SDEFUN |ODEPRIM;separateZeros| ((|d| (UP)) (|e| (UP)) (% (UP)))
        (SPROG ((|g| (UP)) (#1=#:G81 NIL))
               (PROG2
                   (LETT #1#
                         (SPADCALL (LETT |g| (SPADCALL |e| (DOM_SLOT % 85)))
                                   (SPADCALL |g| (SPADCALL |d| (DOM_SLOT % 85))
                                             (DOM_SLOT % 86))
                                   (DOM_SLOT % 55)))
                   (QCDR #1#)
                 (|check_union2| (QEQCAR #1# 0) (DOM_SLOT % 7)
                                 (|Union| (DOM_SLOT % 7) "failed") #1#)))) 

(SDEFUN |ODEPRIM;indeq| ((|c| (UP)) (|l| (L)) (% (UP)))
        (SPROG
         ((|rec|
           (|Record| (|:| |mu| (|Integer|))
                     (|:| |lambda| (|List| (|NonNegativeInteger|)))
                     (|:| |func| (|List| UP)))))
         (SEQ (LETT |rec| (|ODEPRIM;NPmulambda| |c| |l| %))
              (EXIT
               (|ODEPRIM;indicialEq| |c| (QVELT |rec| 1) (QVELT |rec| 2) %))))) 

(SDEFUN |ODEPRIM;indicialEquations;LUPL;17|
        ((|op| (L)) (|p| (UP))
         (% (|List| (|Record| (|:| |center| UP) (|:| |equation| UP)))))
        (SPROG ((#1=#:G92 NIL) (|dd| NIL) (#2=#:G93 NIL))
               (SEQ
                (PROGN
                 (LETT #1# NIL)
                 (SEQ (LETT |dd| NIL)
                      (LETT #2#
                            (SPADCALL
                             (SPADCALL |p| (SPADCALL |op| (DOM_SLOT % 76))
                                       (DOM_SLOT % 79))
                             (DOM_SLOT % 83)))
                      G190
                      (COND
                       ((OR (ATOM #2#) (PROGN (LETT |dd| (CAR #2#)) NIL))
                        (GO G191)))
                      (SEQ
                       (EXIT
                        (LETT #1#
                              (CONS
                               (CONS (QVELT |dd| 1)
                                     (|ODEPRIM;indeq| (QVELT |dd| 1) |op| %))
                               #1#))))
                      (LETT #2# (CDR #2#)) (GO G190) G191
                      (EXIT (NREVERSE #1#))))))) 

(SDEFUN |ODEPRIM;denomLODE;LFU;18|
        ((|l| (L)) (|g| (|Fraction| UP)) (% (|Union| UP "failed")))
        (SPROG ((|d| (UP)) (|e| (UP)) (|h| (UP)) (|n| (|NonNegativeInteger|)))
               (SEQ (LETT |d| (SPADCALL |l| (DOM_SLOT % 17)))
                    (EXIT
                     (COND
                      ((SPADCALL |g| (DOM_SLOT % 87))
                       (CONS 0
                             (|ODEPRIM;hdenom| |l| |d| (|spadConstant| % 39)
                              %)))
                      (#1='T
                       (SEQ
                        (LETT |h|
                              (|ODEPRIM;separateZeros| |d|
                               (LETT |e| (SPADCALL |g| (DOM_SLOT % 88))) %))
                        (LETT |n| (SPADCALL |l| (DOM_SLOT % 69)))
                        (EXIT
                         (COND
                          ((QEQCAR
                            (SPADCALL |e|
                                      (SPADCALL |h| (+ |n| 1) (DOM_SLOT % 52))
                                      (DOM_SLOT % 55))
                            1)
                           (CONS 1 "failed"))
                          (#1#
                           (CONS 0
                                 (|ODEPRIM;denom0| |n| |l| |d| |e| |h|
                                  %)))))))))))) 

(SDEFUN |ODEPRIM;denomLODE;LLUP;19|
        ((|l| (L)) (|lg| (|List| (|Fraction| UP))) (% (UP)))
        (SPROG
         ((#1=#:G104 NIL) (|d| (UP)) (|g| NIL) (#2=#:G112 NIL) (#3=#:G108 (UP))
          (#4=#:G106 (UP)) (#5=#:G107 NIL) (|e| (UP)) (|h| (UP)))
         (SEQ
          (COND
           ((NULL |lg|)
            (PROG2
                (LETT #1# (SPADCALL |l| (|spadConstant| % 91) (DOM_SLOT % 90)))
                (QCDR #1#)
              (|check_union2| (QEQCAR #1# 0) (DOM_SLOT % 7)
                              (|Union| (DOM_SLOT % 7) "failed") #1#)))
           (#6='T
            (SEQ (LETT |d| (SPADCALL |l| (DOM_SLOT % 17)))
                 (LETT |h|
                       (|ODEPRIM;separateZeros| |d|
                        (LETT |e|
                              (PROGN
                               (LETT #5# NIL)
                               (SEQ (LETT |g| NIL) (LETT #2# |lg|) G190
                                    (COND
                                     ((OR (ATOM #2#)
                                          (PROGN (LETT |g| (CAR #2#)) NIL))
                                      (GO G191)))
                                    (SEQ
                                     (EXIT
                                      (PROGN
                                       (LETT #3#
                                             (SPADCALL |g| (DOM_SLOT % 88)))
                                       (COND
                                        (#5#
                                         (LETT #4#
                                               (SPADCALL #4# #3#
                                                         (DOM_SLOT % 92))))
                                        ('T
                                         (PROGN
                                          (LETT #4# #3#)
                                          (LETT #5# 'T)))))))
                                    (LETT #2# (CDR #2#)) (GO G190) G191
                                    (EXIT NIL))
                               (COND (#5# #4#) (#6# (|spadConstant| % 23)))))
                        %))
                 (EXIT
                  (|ODEPRIM;denom0| (SPADCALL |l| (DOM_SLOT % 69)) |l| |d| |e|
                   |h| %)))))))) 

(DECLAIM (NOTINLINE |PrimitiveRatDE;|)) 

(DEFUN |PrimitiveRatDE;| (|#1| |#2| |#3| |#4|)
  (SPROG
   ((DV$1 NIL) (DV$2 NIL) (DV$3 NIL) (DV$4 NIL) (|dv$| NIL) (% NIL)
    (|pv$| NIL))
   (PROGN
    (LETT DV$1 (|devaluate| |#1|))
    (LETT DV$2 (|devaluate| |#2|))
    (LETT DV$3 (|devaluate| |#3|))
    (LETT DV$4 (|devaluate| |#4|))
    (LETT |dv$| (LIST '|PrimitiveRatDE| DV$1 DV$2 DV$3 DV$4))
    (LETT % (GETREFV 94))
    (QSETREFV % 0 |dv$|)
    (QSETREFV % 3 (LETT |pv$| (|buildPredVector| 0 0 NIL)))
    (|haddProp| |$ConstructorCache| '|PrimitiveRatDE|
                (LIST DV$1 DV$2 DV$3 DV$4) (CONS 1 %))
    (|stuffDomainSlots| %)
    (QSETREFV % 6 |#1|)
    (QSETREFV % 7 |#2|)
    (QSETREFV % 8 |#3|)
    (QSETREFV % 9 |#4|)
    (SETF |pv$| (DOM_SLOT % 3))
    (QSETREFV % 11 (SPADCALL (DOM_SLOT % 10)))
    %))) 

(DEFUN |PrimitiveRatDE| (&REST #1=#:G113)
  (SPROG NIL
         (PROG (#2=#:G114)
           (RETURN
            (COND
             ((LETT #2#
                    (|lassocShiftWithFunction| (|devaluateList| #1#)
                                               (HGET |$ConstructorCache|
                                                     '|PrimitiveRatDE|)
                                               '|domainEqualList|))
              (|CDRwithIncrement| #2#))
             ('T
              (UNWIND-PROTECT
                  (PROG1 (APPLY (|function| |PrimitiveRatDE;|) #1#)
                    (LETT #2# T))
                (COND
                 ((NOT #2#)
                  (HREM |$ConstructorCache| '|PrimitiveRatDE|)))))))))) 

(MAKEPROP '|PrimitiveRatDE| '|infovec|
          (LIST
           '#(NIL NIL NIL NIL NIL NIL (|local| |#1|) (|local| |#2|)
              (|local| |#3|) (|local| |#4|) (0 . D) '|diff| (4 . |coerce|)
              (|SparseUnivariatePolynomial| 7) (|Mapping| 7 6)
              (|UnivariatePolynomialCategoryFunctions2| 6 7 7 13) (9 . |map|)
              (15 . |leadingCoefficient|)
              (|Record| (|:| |center| 7) (|:| |equation| 7)) (|List| 18)
              |ODEPRIM;indicialEquations;LUPL;17|
              |ODEPRIM;indicialEquations;LL;2| (20 . |1|) (24 . |1|)
              (|NonNegativeInteger|) (28 . |monomial|) (34 . -)
              |ODEPRIM;indicialEquation;LFUP;3| (|List| 35)
              (40 . |coefficients|) (|Record| (|:| |num| 75) (|:| |den| 7))
              (|InnerCommonDenominator| 7 35 75 28) (45 . |splitDenominator|)
              (|List| %) (50 . |gcd|) (|Fraction| 7) (55 . /) (61 . |0|)
              (65 . |0|) (69 . |0|) (73 . |0|) (|Boolean|) (77 . ~=)
              (83 . |leadingCoefficient|) (88 . *) (94 . |retract|)
              (99 . |degree|) (104 . |monomial|) (110 . +) (116 . |reductum|)
              (|Record| (|:| |eq| 8) (|:| |rh| 28))
              |ODEPRIM;splitDenominator;LQLR;4| (121 . ^) (127 . |order|)
              (|Union| % '"failed") (133 . |exquo|) (139 . *) (145 . |rem|)
              |ODEPRIM;indicialEquations;LQL;6|
              |ODEPRIM;indicialEquations;LQUPL;7|
              |ODEPRIM;indicialEquation;LQFUP;8| (|Integer|) (151 . |coerce|)
              (156 . |elt|) (162 . |0|) (166 . *) (172 . +) (178 . |resultant|)
              (184 . |primitivePart|) (189 . |degree|) (194 . |reductum|)
              (199 . ~=) (|BoundIntegerRoots| 6 7) (205 . |integerBound|)
              (210 . |zero?|) (|List| 7) (215 . |coefficients|) (|Factored| 7)
              (|BalancedFactorisation| 6 7) (220 . |balancedFactorisation|)
              (|Union| '"nil" '"sqfr" '"irred" '"prime")
              (|Record| (|:| |flag| 80) (|:| |factor| 7) (|:| |exponent| 24))
              (|List| 81) (226 . |factorList|) (231 . |balancedFactorisation|)
              (237 . |squareFreePart|) (242 . |gcd|) (248 . |zero?|)
              (253 . |denom|) (|Union| 7 '#1="failed")
              |ODEPRIM;denomLODE;LFU;18| (258 . |0|) (262 . |lcm|)
              |ODEPRIM;denomLODE;LLUP;19|)
           '#(|splitDenominator| 268 |indicialEquations| 274 |indicialEquation|
              296 |denomLODE| 308)
           'NIL
           (CONS (|makeByteWordVec2| 1 '(0))
                 (CONS '#(NIL)
                       (CONS
                        '#((|Join|
                            (|mkCategory|
                             (LIST
                              '((|denomLODE|
                                 ((|Union| |#2| #1#) |#3| (|Fraction| |#2|)))
                                T)
                              '((|denomLODE|
                                 (|#2| |#3| (|List| (|Fraction| |#2|))))
                                T)
                              '((|indicialEquations|
                                 ((|List|
                                   (|Record| (|:| |center| |#2|)
                                             (|:| |equation| |#2|)))
                                  |#3|))
                                T)
                              '((|indicialEquations|
                                 ((|List|
                                   (|Record| (|:| |center| |#2|)
                                             (|:| |equation| |#2|)))
                                  |#3| |#2|))
                                T)
                              '((|indicialEquation| (|#2| |#3| |#1|)) T)
                              '((|indicialEquations|
                                 ((|List|
                                   (|Record| (|:| |center| |#2|)
                                             (|:| |equation| |#2|)))
                                  |#4|))
                                T)
                              '((|indicialEquations|
                                 ((|List|
                                   (|Record| (|:| |center| |#2|)
                                             (|:| |equation| |#2|)))
                                  |#4| |#2|))
                                T)
                              '((|indicialEquation| (|#2| |#4| |#1|)) T)
                              '((|splitDenominator|
                                 ((|Record| (|:| |eq| |#3|)
                                            (|:| |rh|
                                                 (|List| (|Fraction| |#2|))))
                                  |#4| (|List| (|Fraction| |#2|))))
                                T))
                             (LIST) NIL NIL)))
                        (|makeByteWordVec2| 93
                                            '(0 8 0 10 1 7 0 6 12 2 15 13 14 7
                                              16 1 8 7 0 17 0 6 0 22 0 7 0 23 2
                                              7 0 6 24 25 2 7 0 0 0 26 1 9 28 0
                                              29 1 31 30 28 32 1 7 0 33 34 2 35
                                              0 7 7 36 0 8 0 37 0 6 0 38 0 7 0
                                              39 0 9 0 40 2 9 41 0 0 42 1 9 35
                                              0 43 2 35 0 0 0 44 1 35 7 0 45 1
                                              9 24 0 46 2 8 0 7 24 47 2 8 0 0 0
                                              48 1 9 0 0 49 2 7 0 0 24 52 2 7
                                              24 0 0 53 2 7 54 0 0 55 2 7 0 0 0
                                              56 2 7 0 0 0 57 1 6 0 61 62 2 8 7
                                              0 7 63 0 13 0 64 2 13 0 7 0 65 2
                                              13 0 0 0 66 2 13 7 0 0 67 1 7 0 0
                                              68 1 8 24 0 69 1 8 0 0 70 2 8 41
                                              0 0 71 1 72 61 7 73 1 7 41 0 74 1
                                              8 75 0 76 2 78 77 7 75 79 1 77 82
                                              0 83 2 78 77 7 7 84 1 7 0 0 85 2
                                              7 0 0 0 86 1 35 41 0 87 1 35 7 0
                                              88 0 35 0 91 2 7 0 0 0 92 2 0 50
                                              9 28 51 2 0 19 9 7 59 1 0 19 9 58
                                              1 0 19 8 21 2 0 19 8 7 20 2 0 7 9
                                              6 60 2 0 7 8 6 27 2 0 89 8 35 90
                                              2 0 7 8 28 93)))))
           '|lookupComplete|)) 
